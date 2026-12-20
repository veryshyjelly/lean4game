# Development

## Docker development

Edit the checkout on the host. Build and test in Docker only; do not mount the
checkout writable. Run from the project root:

```sh
docker compose run --rm --build quick-checks  # locked Cargo tests + both binaries
# The full check uses the same Rust build, then runs Lake and real proof checks offline.
docker compose run --rm --build checks
docker compose run --rm --build checks sh -c 'cd lean && lake test'
docker build --target package-linux .          # test the installed native CLI
```

BuildKit caches compilation and unit tests. Neither test service mounts a checkout,
games, proofs or trust records. The full check runs the terminal, editor and
Axum server with one session slot. It exercises live Lean checks, progress,
previews, navigation and terminal restoration. Node is a build/test tool only;
the runtime images contain no Node or npm dependencies.

To try the trusted fixture without a catalog:

```sh
docker build --target checks -t lean4game-fixture .
docker run --rm --init -p 127.0.0.1:8000:8000 -e LEAN4GAME_TEST_GAME=true \
  -e NODE_ENV=development lean4game-fixture lean4game-server
```

Only the exact bundled TestGame fixture can run without Bubblewrap under these
settings. Keep this preview private. [Try the proof](../cli/README.md#try-the-development-fixture).

For the full sandboxed API, use `docker compose up --build` (add `--watch`
for automatic rebuilds). Test with `lean4game ls --server http://localhost:8000`.
The optional Compose `cli` service uses the normal `companion-trust` volume;
do not seed or delete it or the `games` volume. Use a separate `-p` project
for smoke fixtures. See [server setup](server/setup.md).

## Architecture

The terminal and editor share a private workspace coordinator. They use the native client and
[shared Rust contracts](../shared/README.md) to submit grouped proof steps to the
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
games. CI mounts Node and `catalog/runtime.mjs` into the offline
seeded image to verify all twelve IDs, a level and proof request for each,
the Natural Number Game tutorial solution and the retired game's absence.

## Updating Lean version

1. make sure `lean-i18n` has been updated
2. edit `lean/lean-toolchain` to contain the desired version: `leanprover/lean4:v4.X.0`
3. edit `tests/fixtures/testgame/lean-toolchain` to contain the same version: `leanprover/lean4:v4.X.0`
4. regenerate the Lean manifest inside Docker with
   `docker run --rm lean4game-fixture sh -c 'cd lean && lake update -R --keep-toolchain && cat lake-manifest.json'`,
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
Run the seeded runtime fixture using the CI read-only mounts to verify the mounts, Cslib imports and real Lean RPC checks.

BuildKit exports a
compressed OCI **directory**, not a streamed tar. The job removes the compiler
builder before a second builder adds the catalog to the digest-pinned runtime.
It discards the second builder and intermediate layout, loads the final layout and verifies rootfs layers, runs all 12 offline games, then
packages the verified blobs using host tar with progress and a size bound.
Only main publishes the app archive. Cantor requires a successful complete run.

### Verify the self-contained ARM64 catalog locally

With Docker Desktop on Apple Silicon, the unseeded build can check the same
12 games without access to the private seed. This downloads the two catalog
layers if uncached. No normal development volumes are attached.

```sh
docker build --target app -t lean4game-local .
catalog/check.sh lean4game-local
```

This verifies the alphabetical list, metadata, sandboxed Lean checks and
metrics with networking disabled. CI separately requires the private base
and checks the shared dependency mounts and Cslib imports.
