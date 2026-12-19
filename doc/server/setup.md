# Setup

How to run Lean Games on a server: pm2 keeps the Node server running on `127.0.0.1:8000`,
nginx serves the built client and forwards the API to the Node server.

These instructions assume a Linux server with the `apt` package manager; the steps are
analogous for other distributions.

## Install the dependencies

Install Node with `nvm`, see the version in the [README](../../README.md):

```bash
curl -o- https://raw.githubusercontent.com/nvm-sh/nvm/v0.39.2/install.sh | bash
source ~/.bashrc
nvm install 26
```

Install `pm2`, which keeps the Node server running:

```bash
npm install pm2 -g
```

Install `elan`, which manages the Lean versions. Install the pinned toolchains before starting the server.

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
source $HOME/.elan/env
```

## Install bubblewrap (bwrap)

```bash
sudo apt-get install bubblewrap
```

### AppArmor (Ubuntu 24.04 and newer)

bubblewrap creates a user namespace (`--unshare-user`) to build the sandbox without root.
Since 24.04, Ubuntu only allows this to programs whose AppArmor profile permits it, and the
`bubblewrap` package doesn't come with one. Without a profile, starting a game fails with an
error like `bwrap: setting up uid map: Permission denied`.

Add a profile that allows `/usr/bin/bwrap`, and only it, to create user namespaces:

```bash
sudo tee /etc/apparmor.d/bwrap > /dev/null << 'EOF'
abi <abi/4.0>,
include <tunables/global>

profile bwrap /usr/bin/bwrap flags=(unconfined) {
  userns,

  # Site-specific additions and overrides. See local/README for details.
  include if exists <local/bwrap>
}
EOF
sudo systemctl reload apparmor
```

`flags=(unconfined)` adds no further restrictions; `userns,` is the permission that matters.
Check that the sandbox works:

```bash
bwrap --unshare-user --ro-bind / / true && echo ok
```

The CI tests in production mode on Linux set up the same profile.

## nginx

nginx handles HTTPS and anonymized logging and forwards every request to the Node server. The
Node server answers the API and, in production, also serves the built client: `npm run build`
writes it to `client/dist` (see `server/src/client.ts`). Vite is only used to build the client
and doesn't run in production. As nginx doesn't know about individual paths, its configuration
doesn't need to change when endpoints are added or removed.

Install nginx:

```bash
sudo apt update
sudo apt install nginx
```

The configuration is in [`deploy/nginx/leangame.conf`](../../deploy/nginx/leangame.conf). Adjust
`server_name` and the certificate paths, then enable it:

```bash
sudo unlink /etc/nginx/sites-enabled/default
sudo ln -s /path/to/leangame/deploy/nginx/leangame.conf /etc/nginx/sites-enabled/leangame.conf
sudo nginx -t
sudo nginx -s reload
```

Linking the file from the repository keeps the server's configuration up to date with
`git pull`; reload nginx after it changed. Copy the file to `/etc/nginx/sites-available/`
instead if you need local changes.

Notes on the configuration:

- **Privacy**: the access log anonymizes IP addresses, the error log is disabled because it
  would contain them, and the client's IP address isn't forwarded to the Node server.
- **Timeouts**: nginx waits up to 3 minutes for the Node server, longer than a proof check may
  take (`LEAN_CHECK_TIMEOUT_MS`, 2 minutes by default).
- **Other sites**: the file contains the HTTP→HTTPS redirect as `default_server` and the `map`
  for anonymized IPs. If the server hosts further sites in other files, keep these only once.

The Node server should only be reachable through nginx, so `ecosystem.config.cjs` sets
`HOST=127.0.0.1`.

The Node server serves the client with suitable caching: the files in `client/dist/assets/`
have a hash in their name and are cached for a year; `index.html` is never cached, so a new
build is picked up immediately. Unknown paths outside `/api` and `/stats` get
`index.html`, so that reloading a page of the client works.

## Install leangame

Clone the repository with the HTTPS URL:

```bash
git clone https://github.com/leanprover-community/lean4game.git leangame
cd leangame
npm ci
npm run build
```

Fill in the environment variables in `ecosystem.config.cjs`, see [server.md](server.md#environment-variables)
and [installing prebuilt games](#installing-prebuilt-games).

Moreover, adjust the configuration `server/config.json` to insert your server-specific details, see [server.md](server.md#configuration).

Start the server with pm2:

```bash
pm2 start ecosystem.config.cjs
```

Then the instance is available under the domain configured in nginx.

## Installing prebuilt games

Games are prepared outside the running server. Use a trusted Linux build for the
runtime architecture, toolchain and GameServer version. Supply the complete game
under `GAMES_DIR/<owner>/<repo>/` (lowercase), including Lean sources, the pinned
`lean-toolchain`, Lake dependencies, compiled modules, `.lake/gamedata/game.json`,
level data and translations. A metadata-only export is not playable. Use the
bundled ARM64 catalog or mount an already populated named volume read-only at
`/app/server/games`. Do not mount your development checkout.

Set `listImportedGames` to list all installed games or use `featuredGames` to
select and order them. Bundled IDs take precedence. Verify `/api/games`, open
`/g/<owner>/<repo>` and check a level after deployment. For read-only images set
`LEAN4GAME_OFFLINE_TOOLCHAIN=true` and include each exact release ahead of time.

### Upgrading from a management-enabled release

Retire clients of `/import`, `/api/import/*`, `/api/load`, `/api/lean/instances/count`
and the metrics listener. Remove importer credentials and monitoring jobs. The
server no longer opens the analytics database. Browser progress is independent.
Keep existing volumes intact: to roll back, redeploy the previous image with its
original configuration and volume mounts. Do not prune volumes during migration.

## Deploying an update

```bash
git pull
npm ci
npm run build
pm2 restart leangame
```

nginx doesn't need a reload.
