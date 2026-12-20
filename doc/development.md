# Development

## Docker development

Edit the checkout on the host. Build and test in Docker only; do not mount the
checkout writable. Run from the project root:

```sh
docker compose run --rm --build cli-checks    # CLI types, workspace, LSP, terminal
docker compose run --rm --build quick-checks  # server build, API, shared gameplay
docker compose run --rm --build checks        # Lean tests and headless proof
docker compose run --rm --build checks npm run test:lean  # Lean only
docker build -f cli/package/Dockerfile --target tested .  # installed Bun CLI and PTY
```

The three suites use disposable containers. They do not require a running
catalog or use the normal games and trust volumes. To try the trusted fixture
without downloading the community games, run this in a separate terminal:

```sh
docker compose -p lean4game-fixture run --rm --build -p 127.0.0.1:8000:8000 \
  -e LEAN4GAME_TEST_GAME=true -e NODE_ENV=development checks npm start
```

Development mode disables Bubblewrap. Only use it for this trusted game in
an isolated environment. [Try the proof](../cli/README.md#try-the-development-fixture).

For the full sandboxed API, use `docker compose up --build` (add `--watch`
for automatic rebuilds). Test with `lean4game ls --server http://localhost:8000`.
The optional Compose `cli` service uses the normal `companion-trust` volume;
do not seed or delete it or the `games` volume. Use a separate `-p` project
for smoke fixtures. See [server setup](server/setup.md).

## Architecture

The terminal and editor share a private workspace coordinator. They use the
[shared client](../shared/README.md) to submit grouped proof steps to the
[API](server/api.md). The server opens the level in a sandboxed Lean worker,
waits for diagnostics, then requests `Game.checkProof`. It does not build games.
The independent [Lean package](../lean/) contains `GameApi` (the DSL) and
`GameServer` (the proof checker). The pinned games have their own builds;
editing `lean/` affects TestGame but does not rebuild the published catalog.

### Local game sources

The optional, Git-ignored `games/<shortname>/` trees are local sources with
`../../lean` as the GameServer dependency. They are not prebuilt Linux games
and do not enter the Docker context. The container's `/app/games` is a
separate read-only volume for built games, also one directory per short name.
For a legacy installation, copy each complete game from its old two-level
path to a new volume under the short name. Check for duplicate names before
copying and keep the original volume for rollback. Upgrade CLI and server
together: the API now uses single names rather than pairs.

### ARM64 community catalog

The `app` target includes only the twelve IDs in
`catalog/community.json` on ARM64. The build downloads
only two pinned data layers from `veryshyjelly/lean4game` on Docker Hub (about
2.65 GB compressed), verifies both SHA-256 digests before extraction and keeps
the game licenses and offline Lake dependencies. It never executes the old
image or copies its server, test fixture or database. The source image must
remain available. To update it, review both data layers and update their pins
and the source manifest reference in `catalog/install.sh` together. Update the
ID list and tests if the set changes. Do not substitute a mutable tag.

Catalog games live outside the read-only `games` volume. Bundled IDs win over
existing imports without overwriting them. Other architectures have no bundled
games. CI runs `node catalog/runtime.mjs` in the offline
seeded image to verify all twelve IDs, a level and proof request for each,
the Natural Number Game tutorial solution and the retired game's absence.

## Updating Lean version

1. make sure `lean-i18n` has been updated
2. edit `lean/lean-toolchain` to contain the desired version: `leanprover/lean4:v4.X.0`
3. edit `tests/fixtures/testgame/lean-toolchain` to contain the same version: `leanprover/lean4:v4.X.0`
4. regenerate the Lean manifest inside Docker with
   `docker compose run --rm --build checks sh -c 'cd lean && lake update -R --keep-toolchain && cat lake-manifest.json'`,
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

Then, the content of `lean` can be pushed to this repo with

```bash
git subtree push --prefix=lean gameserver main
```

## Pushing Tags

The important tag for the users is the one on `gameserver`.

```
git tag v4.36.0
git push origin v4.36.0
git push gameserver "$(git subtree split --prefix=lean v4.36.0)":refs/tags/v4.36.0
```

### ARM64 CI base and verification

CI consumes `ghcr.io/veryshyjelly/lean-base@sha256:…` built independently by
`veryshyjelly/lean-base`. The full Cslib variant provides `/opt/lean` and `/judge/.lake/packages`;
the game adds i18n, GameServer and its sources. Local Docker builds still
bootstrap without the CI seed by default. To reuse a compatible base locally,
set `LEAN_BASE` to the pinned image reference before building the `app` service. Only the dependency image lives on GHCR.

Grant this repository **Read** under the package’s **Manage Actions access**.
The ARM64 job uses `packages: read` and its temporary token. For upgrades,
review the base build, pin its new digest in `LEAN_BASE` in `test.yml`, and
update the workflow and Dockerfile approvals in infrastructure. No personal
access token, mirrored assets or connection to Cantor is needed in CI.

CI validates the shared Mathlib dependency lock, then verifies both compiled
library roots. During assembly `catalog/share.mjs` copies the pinned libraries
directly from the seed into `/app/server/shared-lean/packages`.
The catalog installer checks every game's toolchain and resolved Git package
identity before removing redundant copies in the extraction layer. A version
mismatch fails the build; review the affected game instead of bypassing it.
Unseeded local builds and imported games keep their own dependencies.

Only bundled games have a build-generated binding list outside the game tree.
Bubblewrap mounts those packages read-only at `/game/.lake/packages/<name>`.
All 12 use the same Mathlib tree and its eight dependencies. Only Introduction
to Program Verification gets Cslib. GameServer, i18n and game files stay local.
Run the seeded runtime fixture with `node catalog/runtime.mjs` inside the offline
container to verify the mounts, Cslib imports and real Lean RPC checks.

Keep Node development
dependencies in `build` and the test stages. BuildKit exports a
compressed OCI **directory**, not a streamed tar. The job removes the compiler
builder before a second builder adds the catalog to the digest-pinned runtime.
It discards the second builder and intermediate layout, loads the final layout and verifies rootfs layers, runs all 12 offline games, then
packages the verified blobs using host tar with progress and a size bound.
Only main publishes the app archive. Cantor requires a successful complete run.

### Native migration checks

`docker compose run --rm --build native-checks` builds the locked Rust workspace,
runs its unit tests and exercises the binaries against the bundled Lean TestGame
in an offline container. The one-session limit is deliberate: a second session or
a slot not released by `stop` fails the test. To exercise the Rust client against
the reference HTTP service, append `bash tests/native.sh` to the same command.
