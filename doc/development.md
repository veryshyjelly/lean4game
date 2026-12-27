# Development

## Docker development

Edit the checkout on the host. Build and test in Docker only; do not mount the
checkout writable. Run from the project root:

```sh
docker compose run --rm --build quick-checks  # locked Cargo tests + both binaries
# The full check uses the same Rust build, then runs Lake and real proof checks offline.
docker compose run --rm --build checks
docker compose run --rm --build checks sh -c 'cd lean && lake test'
docker compose run --rm --build nvim-checks  # also test optional Neovim plugins
docker build --target package-linux .          # test the installed native CLI
```

BuildKit caches compilation and unit tests. No test service mounts a checkout,
games, proofs or trust records. The full check runs the terminal, editor and
Axum server with one session slot. It exercises live Lean checks, progress,
previews, navigation and terminal restoration. It also launches headless Neovim
at two widths and checks the real dock PTY, cursor replay, unsaved buffer
switches and keyboard controls. It tests both the embedded launcher and the
[Neovim plugin](../cli/README.md#neovim) from the runtime path, including game
selection, direct proof opens, inline replay, hints, statusline, native
completion and the level picker. `nvim-checks` adds pinned integration fixtures
for blink.cmp, nvim-cmp with cmp-nvim-lsp, Telescope with plenary.nvim, and
Snacks at build time. Neovim and the test plugins exist only in test images;
the suite runs with the network disabled.
The runtime images contain no Node or npm dependencies.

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
`GameServer` (the proof checker). Changing `lean/` rebuilds both TestGame
and the bundled catalog.

### Measuring first-proof latency

Bundled games and TestGame start `lean --server` directly. Lean still calls
`lake setup-file` for the opened document's imports, plugins and options.
The proof API doesn't use workspace-wide reference search, so don't populate
the watchdog's search path with every dependency via `lake serve`. External
games keep the Lake launcher for custom global server arguments. If adding a
bundled game, use per-file options rather than `moreGlobalServerArgs`.

Run `bash catalog/check.sh IMAGE` against each native image on the same machine.
The two `proof Congruence/9` times are a fresh Number Theory session's first
check and an identical repeat. This exercises nested tactics and compares the
full responses; the repeat is **not** the cost of checking an edit. Alternate
images, use multiple samples, and distinguish fresh processes from cold disk
caches. The catalog suite runs two games concurrently, so treat timing as a
signal, not a CI threshold. Import only the Mathlib modules required by the game, not
`Mathlib` or `Mathlib.Tactic`. Keep world-specific imports in that world’s
entry levels. When narrowing imports, compare generated `.lake/gamedata`
against the previous build as well as checking proofs: pretty-printers can
change how goals and inventory statements appear (for example, `∉` in Geometry).

### Profiling edits in a single Lean worker

Run the optional TestGame profile in an isolated checks container:

```sh
docker compose run --rm --build checks node tests/native-profile.mjs 500
docker compose run --rm --build checks node tests/native-profile.mjs 100 192
```

After 50 warm-up checks, this alternates successful and failed final rewrites
with replay enabled. The first argument is the number of measured edits (default
500). The second adds 0–510 `rw [Nat.add_comm]` steps to the unchanged prefix
(default 0). Each swaps `x + x`, keeping the goal fixed while increasing the
number of snapshots and replay frames. Each swap also matches the starting
hint, so this workload measures repeated hint formatting as well as goal
rendering. After timing the response, the script checks the hint text at each
prefix step, the verdict and the step and frame counts. It also verifies that
the worker PID stays the same. CSV rows
show end-to-end p50/p95 latency for each batch of 50 edits and Linux memory
samples for the Lean **file worker**, not the watchdog or the HTTP server.
RSS includes memory-mapped libraries. PSS apportions shared pages; anonymous
memory is useful for tracking heap growth but is not a live-object count.
Compare runs with the same toolchain and background load, not a fixed CI limit.

### Linux community catalog

`games/<shortname>/` contains the sources and licenses. The sorted IDs in
[`catalog/games.json`](../catalog/games.json) must match these directories.
It drives the [game index](../catalog/README.md), Docker stages, short-ID
list, package profiles and proof fixtures. The server always includes installed
bundles; `featuredGames` is for optional additional installations. `../../lean` resolves
to the checked-in GameServer. Do not commit `.lake` or vendor Verbose.

Local builds use `docker.io/veryshyjelly/lean-base:latest`. Use
`docker compose build --pull app` to refresh the tag, or set `LEAN_BASE` to
the digest from `.github/workflows/test.yml` for the same input as CI.
ARM64 uses those layers directly. AMD64 copies only the package locks, Lake
metadata and Verbose sources from that ARM image and builds the same packages
with the checksum-pinned x86 Lean toolchain. No ARM binaries run on x86.
Allow extra disk for both sets of layers on a cold build. CI extracts the
portable inputs in a disposable builder first. Neither TestGame nor the CLI
needs the base.

The base supplies `/opt/lean` and `/judge/.lake/packages`. Finish compiling
ImportGraph for NNG offline, then compile GameServer once. `catalog/build.mjs`
compares every game lock against the base before compiling the games without
network access. It leaves empty package mount points and writes allowlists
outside the game trees. At runtime Bubblewrap mounts the engine at `/lean`
and only the permitted packages under `/game/.lake/packages` read-only.
Only `verify` receives Cslib; only `proofs-verbose` receives Verbose.
`quantum` needs only GameServer's dependencies, without Mathlib.
The old compiled-game image is not used.

Bundled games live outside the installed games volume and take priority
over duplicate installed IDs. For legacy installations, copy complete games
to a separate volume under the short names; check for collisions and keep
the originals for rollback. Upgrade CLI and server together.

To verify the full local catalog on either architecture without attaching any volumes
from development:

```sh
docker build --target app -t lean4game-local .
catalog/check.sh lean4game-local
```

This checks the read-only mounts, Cslib imports, every game's first-level
proof request, the manifest's opening proofs and metrics with networking off.
Both native jobs run the same checks before publishing. No login is needed to
fetch the base. On upgrades, review the base digest, locks, Dockerfile and
workflow; refresh infrastructure approvals separately before deployment.

### Adding a game

1. Pin a public upstream commit, verify redistribution terms and review the
   required Lean sources before building. Keep `Game.lean`, its transitive
   imports, required data, `LICENSE` and notices in `games/<id>/`. Use a short,
   lowercase ID, not an owner or repository path. Do not copy upstream CI,
   scripts, `.git`, dependencies, generated files or unreferenced samples.
2. Use a sibling's `lean-toolchain`, `lakefile.lean` and `lake-manifest.json`
   for the same dependencies. Review the game's options and imports. The
   local `GameServer` is `../../lean`. Never run an upstream build hook to
   repair a lock. New dependencies require separate base and policy review.
3. Insert one entry in `catalog/games.json` in ID order. For example:

   ```json
   {
     "id": "example",
     "source": "owner/repository",
     "revision": "0123456789abcdef0123456789abcdef01234567",
     "license": "MIT",
     "dependencies": "mathlib",
     "smoke": { "world": "Tutorial", "tactics": ["rfl"] }
   }
   ```

   `revision` is the full upstream Git commit. `snapshot` is reserved for
   legacy ports with no verified upstream commit; it links to our exact
   import instead. `license` summarizes the checked-in terms. Use `engine`
   for GameServer only, `mathlib` for the standard set, `verbose` or `cslib`
   for Mathlib with that extra package. `smoke` checks a real solution for
   level 1 of the specified world. Without one, the test requests an empty
   proof at the first level in sorted filename order and checks the response.

   Optionally add `["from-id", "to-id"]` pairs to `catalog/paths.json` to
   suggest a route on the game map. These links are bundled with the CLI and
   never lock games. Both IDs must exist and the graph must be acyclic.
   Games without links still appear on the map.
4. Run `catalog/sync.sh` and review the generated `Dockerfile` block and
   `catalog/README.md`. Commit both with the entry and sources. Run
   `catalog/sync.sh --check` to check for drift without editing anything.
5. Run the ARM64 build and offline check above. Verify the actual first
   level in a disposable CLI workspace. Update the reviewed deployment
   hashes and expected IDs separately; do not derive production approval
   from an image's own catalog.

### Public player image and GitHub Releases

`public.yml` checks the installer on relevant pull requests. On upstream `main`
pushes, `test.yml` adds one `/opt/lean4game` layer to each locally loaded native
runtime, verifies the layer ancestry and tests all bundled games offline on that
final image. Each runner pushes its native `:<commit>-arm64` or
`:<commit>-amd64` manifest to Docker Hub and verifies the digest anonymously.
There is no server image archive or second runtime download in GitHub Actions.

After both runtimes pass, promotion publishes an OCI image index at `:<commit>`.
It verifies that the index contains exactly the two tested Linux manifests under
the correct architectures, then checks current `main` and copies that index by
digest to `:latest`. Docker selects the platform. `:latest-amd64` remains an
alias for the x86-64 manifest for older install commands. The packaged setup
script checks the local image revision before extracting client files.

The successful `Docker Hub sha256:…` job still records the **ARM64 manifest**
digest, not the index digest, in the Actions jobs API. Private hosts
should consume `docker.io/veryshyjelly/lean4game@sha256:<digest>` after review,
not a GitHub Actions artifact or the mutable cache. Publishing a public image
does not deploy it or change private access controls. Only the CLI and editor
downloads pass through short-lived GitHub Actions artifact storage.

`public.yml` builds the x86-64 Linux archive on an x86 runner. The ARM runner
adds the ARM64 Linux and macOS archives, Zed extension and combined kit. Both
Linux architectures test the same kit offline. The release builds embed the
`build-<12-character-commit-prefix>` tag in `lean4game --version`. A separate trusted
job with `contents: write` verifies their `SHA256SUMS` again and creates a
`build-<12-character-commit-prefix>` GitHub Release for the full revision.
It checks that main still points at that commit before updating Latest. No
write permissions are granted to PRs. Release notes include the full Docker
tag; clients and server should be upgraded together.

The public image includes `deploy/public/setup.sh`. Docker prints the script;
the host shell runs it, so the server never needs the Docker socket or access
to the player’s home. `deploy/public/check-kit.sh` tests the piped script in
an isolated Linux home with a Docker stub and a loopback catalog. It also
checks the source installer (`./install.sh` and `./install.sh --zed`) using the
real client and extension builds as Docker export fixtures.

`deploy/public/kit.sh` uses `git archive` to package the matching source, licenses
and build files as `/opt/lean4game/source.tar.gz`. **Everything in that
allowlist becomes public**, as do the original image layers. Review both before merging. The cross-build
uses only the three iconv API declarations in `cli/package/iconv.tbd`. Linux
CI checks the Mach-O header; test the macOS binary and Zed UI on a Mac before
advertising those as tested. To check the installer on ARM64 Docker with
Linux x86-64 emulation (or pass the x86 runner’s archive as a second argument
to `kit.sh`):

```sh
out=$(mktemp -d)
bash deploy/public/kit.sh "$out/kit"
docker run --rm --network none --read-only --tmpfs /tmp:exec \
  -v "$out/kit:/opt/lean4game:ro" -v "$PWD/deploy/public/test.sh:/test.sh:ro" \
  debian:bookworm-slim sh /test.sh
docker run --rm --network none --read-only --tmpfs /tmp:exec \
  -e EXPECTED_REVISION="$(git rev-parse HEAD)" \
  -v "$out/kit:/opt/lean4game:ro" -v "$PWD/deploy/public/test-setup.sh:/test.sh:ro" \
  node:26-trixie-slim sh /test.sh
```

`DOCKERHUB_TOKEN` must allow pushes and metadata edits on the public
`veryshyjelly/lean4game` repository. If creation is not allowed, create it
as public manually. An existing private repository will not be converted.
The publisher checks anonymous access to the multi-platform index before
promoting `latest`, then mirrors the README section above “Hosting with Docker”.
If promotion fails, rerun failed jobs on current main. If the one-day client
downloads expired, rerun the complete workflow on current main.

### PR checks and the public build cache

PR checks use the **whole merge diff**, not the last commit. Documentation
alone skips the builds. CLI code runs the native and TestGame checks; game
sources run both runtime jobs. Shared code, workflow edits, dependency inputs
and unrecognized paths run all three. Every main push runs all jobs. Both
architectures always test all bundled games, including on a cache hit.

`Dockerfile` gives each game a stage based on the same engine. Two locked
BuildKit mounts limit compilation to two games at a time; they contain no
outputs. Each game copies only its own binding file from preflight and
gets a stable build slot based on its ID. Adding another ID does not change
those inputs. The generated `COPY --link` layers remain independent. Engine
or toolchain changes can still invalidate all games.

`docker.io/veryshyjelly/lean4game:cache` contains public ARM64 BuildKit
records. The x86-64 cache is `:cache-amd64`. Neither is a playable image. All PRs, including forks,
can read it anonymously. A missing cache causes a cold build. Only a push to
this repository's main branch can upload a newly generated `mode=max` cache
after the runtime checks. The public cache contains intermediate layers;
keep credentials and local-only files out of the allowlisted build context.
The former private cache is neither imported nor republished. `DOCKERHUB_READ_TOKEN`
is no longer used. To reuse the public cache on ARM64:

```sh
docker buildx build --platform linux/arm64 --target app --load \
  --cache-from type=registry,ref=docker.io/veryshyjelly/lean4game:cache \
  -t lean4game-local .
```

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
