# Development

## Docker development

Use Docker with the Compose plugin. Edit source in your checkout, but run builds
and tests in containers; do not install Node.js or Lean dependencies on the host.

```sh
docker compose up --build
```

Open <http://localhost:8000>. To rebuild and restart automatically after source
changes, use `docker compose up --build --watch`. This serves the production build,
including Bubblewrap and the bundled Compfiles Olympiad pilot, rather than a Vite hot-reload server.
See [Hosting with Docker](../README.md#hosting-with-docker) for Bubblewrap host requirements.
If port 8000 is already in use, run `LEAN4GAME_PORT=8001 docker compose up --build`
and open <http://localhost:8001>.

Build caches stay in Docker. The `games` and `data` named volumes store imported
games and SQLite data; `docker compose down` keeps them. Do not add `--volumes`
unless you intend to delete that data.

### ARM64 community catalog

The `app` target includes Compfiles and the twelve IDs in
`server/bundled-games/catalog/community.json` on ARM64. The build downloads
only two pinned data layers from `veryshyjelly/lean4game` on Docker Hub (about
2.65 GB compressed), verifies both SHA-256 digests before extraction and keeps
the game licenses and offline Lake dependencies. It never executes the old
image or copies its server, test fixture or database. The source image must
remain available. To update it, review both data layers and update their pins
and the source manifest reference in `catalog/install.sh` together. Update the
ID list and tests if the set changes. Do not substitute a mutable tag.

Catalog games live beside Compfiles, not in the writable `games` volume.
Bundled IDs win over existing imports without overwriting them. Other architectures
and the focused `compfiles-runtime-checks` target retain the pilot-only build.
To exercise the production catalog use the standalone test below with
`--catalog` after `"$smoke"` on a fresh ARM64 container. CI runs this with
networking disabled and verifies all thirteen IDs, a level and proof request
for every game, the Natural Number Game tutorial solution and Compfiles proofs.

### Compfiles Olympiad

Play the bundled pilot at `/g/local-content/compfiles-olympiad`. Edit its
levels, mapping, and attribution under `server/bundled-games/local-content/compfiles-olympiad/`;
Compose watch rebuilds the image. The compiled pilot lives outside the `games`
volume and takes precedence over any stale import at the same address.

```sh
# Cross-check pinned upstream declarations against the manifest and MakeGame output.
docker compose run --rm --build compfiles-audit
# Strict coverage; expected to fail until all questions are mapped.
docker compose run --rm compfiles-audit --strict
# Regression: reject invalid formulation records and unusable levels.
docker compose run --rm --build --entrypoint node compfiles-audit \
  tests/coverage.test.mjs /app/compfiles-audit
# Run the trusted game's proof fixtures and pilot inventory/progression tests.
docker compose run --rm --build compfiles-smoke
```

At the pinned revision, the extractor and source agree on 552 questions in 522
modules. The 259 `determine` declarations are not additional questions. Run the
audit for current mapping counts; the two pilot warm-ups are always excluded.
`formulations.json` records source reviews by declaration: ordinary questions,
confirmed custom formulations with a reason, and implicitly unreviewed IDs.
The upstream checkout and extraction output are only in the audit image; the
first audit build compiles upstream Compfiles and can take significantly longer
than the runtime build.

The standalone runtime test checks the catalog and submits strict proofs for
both pilot warm-ups and all registered challenge fixtures through Bubblewrap.
It uses loopback only, with no network access or host mounts:

```sh
smoke=server/bundled-games/local-content/compfiles-olympiad/tests/runtime.mjs
docker build -t lean4game:local .
docker run --rm --init --network none --cap-drop=ALL \
  --security-opt no-new-privileges=true --security-opt seccomp=unconfined \
  lean4game:local node "$smoke"
```

Use a **new, disposable Compose project name** for the collision, import, and
SQLite persistence test. Each `run --rm` creates a new container while retaining
that project's named volumes. Remove volumes only for the disposable project.

```sh
smoke=server/bundled-games/local-content/compfiles-olympiad/tests/runtime.mjs
project=compfiles-smoke-$(date +%s)
docker compose -p "$project" run --rm --build app node "$smoke" --seed-fixtures
docker compose -p "$project" run --rm app node "$smoke" --populated
docker compose -p "$project" run --rm app node "$smoke" --populated
docker compose -p "$project" down --volumes
```

## Architecture

The server consists of two parts:

- `server/src`: the Node/Express server. It answers the [API](server/api.md), serves the built client in
  production, imports games from GitHub, and starts a Lean server (`lake serve`)
  in the game's folder to check the proofs (inside a bubblewrap sandbox).
- `server/lean`: the Lean part, a lake package which games depend on. This is also released
  (via `git subtree`) as https://github.com/hhu-adam/gameserver
  - `GameApi` provides the commands to create a game, see the
    [documentation for game creators](game/create_game.md). In particular, `MakeGame`
    compiles the entire game and stores some static information (e.g. Json, images) to `.lake/gamedata`.
    The Node server serves these files under `/api/data`, see [API](server/api.md). The other informations
    are stored in Lean environment extensions, which the Lean process, started with `lake serve`, has access to.
  - `GameServer` is the part of the Lean server which checks the proofs. Most notably, a `check` request writes
    a `Runner` command with all relevant request data into a virtual Lean file to be evaluated
    in the context of the right level of the game.

### Database

The server starts a SQLite database located `server/data/leangame.db` to collect some anonymised and aggregated information
about the usage. This can best be introspected with the "SQLite Viewer" VSCode extension which is preinstalled in
the devcontainer.

It is important that the data stored to the database is anonymised and does not contain any personal data.

### Lean interaction

Each player starts a Lean instance which they then repeatedly ask through the `check` request. Navigating away will close
the instance.

Currently, for simplicity, each `check` request opens a new RPC-connection for this request, which is afterwards not kept alive
and will be discarded by the Lean server's cleanup. All information, including all possible hover tooltips are precomputed
and included in the response's answer.

There are two future directions one could investigate:

- keeping the RPC alive together with the session and reusing it. This might be neater, but currently the extra bookeeping
  wasn't worth it.
- using one Lean instance for multiple players: This could save a lot of RAM, but one would have to do more bookeeping and
  deal with the potential inference players could have among each other. For example a crash would crash the
  game for all players sharing an instance.

## Running checks

```sh
docker compose run --rm --build checks                    # Lean and Cypress
docker compose run --rm --build checks npm run test:lean   # Lean only
docker compose run --rm --build checks npm run lint        # Lint
```

The checks container starts its own development server for Cypress. It does not
use the running `app` service or its volumes. Dependencies and test outputs are
written inside Docker, not into your checkout.

## Updating Lean version

1. make sure `lean-i18n` has been updated
2. edit `server/lean/lean-toolchain` to contain the desired version: `leanprover/lean4:v4.X.0`
3. edit `cypress/fixtures/testgame/lean-toolchain` to contain the same version: `leanprover/lean4:v4.X.0`
4. regenerate the Lean manifest inside Docker with
   `docker compose run --rm --build checks sh -c 'cd server/lean && lake update -R --keep-toolchain && cat lake-manifest.json'`,
   then apply the manifest changes to the tracked file.
5. run `docker compose run --rm --build checks` to validate the update.
6. on github, create a PR and merge it.
7. create a tag on the merged commit, e.g. `v4.X.0`
8. deploy `GameServer` and push the tag to there (see below)

## Deploying GameServer

_(only relevant for repo maintainers)_

initial setup; add the desired remote once:

```bash
git remote add gameserver git@github.com:hhu-adam/GameServer.git
git fetch gameserver
```

Then, the content of `server/lean` can be pushed to this repo with

```bash
git subtree push --prefix=server/lean gameserver main
```

## Pushing Tags

The important tag for the users is the one on `gameserver`.

```
git tag v4.35.0
git push origin v4.35.0
git push gameserver "$(git subtree split --prefix=server/lean v4.35.0)":refs/tags/v4.35.0
```

### ARM64 CI base and verification

CI consumes `ghcr.io/veryshyjelly/lean-base@sha256:…` built independently by
`veryshyjelly/lean-base`. The full Cslib variant provides `/opt/lean` and `/judge/.lake/packages`;
the game adds i18n, GameServer and its sources. Local Docker builds still
bootstrap without the CI seed. Only the dependency image lives on GHCR.

Grant this repository **Read** under the package’s **Manage Actions access**.
The ARM64 job uses `packages: read` and its temporary token. For upgrades,
review the base build, pin its new digest in `LEAN_BASE` in `test.yml`, and
update the workflow and Dockerfile approvals in infrastructure. No personal
access token, mirrored assets or connection to Cantor is needed in CI.

CI validates the shared Mathlib dependency lock, then verifies both compiled
library roots. During assembly `catalog/share.mjs` moves the pinned libraries
into `/app/server/shared-lean/packages` in the same layer as the game build.
The catalog installer checks every game's toolchain and resolved Git package
identity before removing redundant copies in the extraction layer. A version
mismatch fails the build; review the affected game instead of bypassing it.
Unseeded local builds and imported games keep their own dependencies.

Only bundled games have a build-generated binding list outside the game tree.
Bubblewrap mounts those packages read-only at `/game/.lake/packages/<name>`.
All 13 use the same Mathlib tree and its eight dependencies. Only Introduction
to Program Verification gets Cslib. GameServer, i18n and game files stay local.
Run the seeded runtime fixture with `--catalog --shared` inside the offline
container to verify the mounts, Cslib imports and real Lean RPC checks.

New Mathlib imports do not require a module inventory update. The runtime
inherits the toolchain and compiled game layers directly from `pilot`. Keep
Node development dependencies in `build` and the test stages: copying the full
pilot tree into a fresh stage duplicates Mathlib during export. BuildKit exports a
compressed OCI **directory**, not a streamed tar. The job removes the compiler
builder before a second builder adds the catalog to the digest-pinned runtime.
It discards the second builder and intermediate layout, loads the final layout and verifies rootfs layers, runs all 13 offline games, then
packages the verified blobs using host tar with progress and a size bound.
Only main publishes the app archive. Cantor requires a successful complete run.
