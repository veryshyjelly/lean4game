# Lean4Game

**Learn Lean 4 by writing proofs in your editor.** Try a tactic, see what
changed in the terminal, and unlock the next level when Lean checks your proof.

[![Resonance: two clocks, one proof of the Chinese Remainder Theorem in Lean (60 seconds)](doc/media/intro.webp)](doc/media/intro.mp4)

[Quick start](#play-locally) · [Intro transcript](doc/media/README.md) · [Downloads](https://github.com/veryshyjelly/lean4game/releases/latest) · [Docker Hub](https://hub.docker.com/r/veryshyjelly/lean4game) · [Build a game](#creating-a-game)

## Play locally

Start **Docker** and quit Zed if it’s running. On **Apple Silicon** (macOS 13+,
native terminal) or **ARM64 Linux** with glibc, run:

```sh
docker run --rm --pull=always veryshyjelly/lean4game cat /opt/lean4game/setup.sh | sh
```

On **x86-64 Linux** (Intel or AMD, glibc), use the native x86 image instead:

```sh
docker run --rm --pull=always veryshyjelly/lean4game:latest-amd64 cat /opt/lean4game/setup.sh | sh
```

This pulls the [public image](https://hub.docker.com/r/veryshyjelly/lean4game)
(several GB) and runs its [setup script](https://github.com/veryshyjelly/lean4game/blob/main/deploy/public/setup.sh)
on your computer. It starts a local proof checker on `127.0.0.1:8000`, checks
Lean’s sandbox and game catalog, and installs the matching CLI, language server
and Zed extension. No account, source checkout or separate Lean install needed.

- **Open a new terminal** after installation. If needed, setup adds `~/.local/bin`
  to your Bash or Zsh startup file. For another shell, add that directory to PATH.
- **Zed is optional.** To skip the extension, replace `| sh` with `| sh -s -- --no-zed`.
  Add `--no-path` to skip shell profile changes. Existing extensions, server
  settings and proof files are left alone.
- **Other platforms:** No Intel Mac or Windows build yet. The Mac
  binary is ad-hoc signed, not notarized.

Prefer to run the [manual steps](#manual-installation) or use a
[standalone download](#standalone-downloads)?

### Solve your first level

**Neovim:** add the [bundled plugin](cli/README.md#neovim) to `init.lua`:

```lua
vim.opt.runtimepath:prepend(vim.fn.expand('~/.local/share/lean4game/nvim'))
```

Run `:LeanGameOpen nng4` to play with the CLI dock inside Neovim. To try it
without changing your config, run `lean4game open nng4 --editor nvim`.

If you use [Zed](https://zed.dev/download) on macOS, run **zed: install cli**
in its command palette so the following command can launch it:

```sh
lean4game open nng4
```

This opens the Natural Number Game in Zed. If the `zed` command isn't on PATH,
open the printed **Workspace** folder and **Proof** file manually. Zed should
show **LeanGame** for `.leangame` files. Open a terminal inside that folder
(Zed’s right dock works well) and run:

```sh
lean4game
```

On **Tutorial, level 1**, type `rfl` below the commented question and save.
Watch the terminal confirm completion, then press **n** for the next level.
Use **1** Goals, **2** Inventory, **3** Map and **4** Guide. Move the cursor
in Zed to inspect a tactic, even inside a completed `have … := by` proof.
Press `[` / `]` to browse tactics manually, `P` to pin the current goals,
`o` for the outline, `h` for a hint, `?` for help and `q` to quit.
See the [dock controls](cli/README.md#interactive-dock).
Live checks send unsaved edits in registered proofs to your selected server;
saving records progress. By default that server is `http://127.0.0.1:8000`.

### Stop, resume and upgrade

```sh
docker stop lean4game        # when finished
docker start lean4game       # next time, no reinstall or pull
lean4game open nng4          # resume, then run lean4game in the game terminal
```

Proofs and progress live on the host under `~/Lean4GameProofs` by default.
Keep that folder and `~/.lean4game` (workspace trust records). Replacing the
container does not remove either. Repeating the one-liner reuses a server it
created from the same image. It never replaces an older or manually created container.

For a **client-only upgrade**, check the latest GitHub Release, then save your
proofs, quit the editor and dock, and install it:

```sh
lean4game upgrade --check    # show the available build; change nothing
lean4game upgrade            # CLI, language server and bundled Neovim plugin
lean4game doctor             # check the installation and game catalog
```

The updater verifies the package against `SHA256SUMS` and prints a backup
path. It does not replace the server, Zed extension or editor settings. If your
client predates `upgrade`, use the [standalone installer](#standalone-downloads)
once to get the command.

For a **matching server and client**, close the editor and terminal player.
If `lean4game` is your local game container, run `docker stop lean4game && docker rm lean4game`. Move the old
extension outside `installed/` if you want to upgrade it, then rerun the
[one-liner](#play-locally). The extension lives at:

- macOS: `~/Library/Application Support/Zed/extensions/installed/lean4game`
- Linux: `${XDG_DATA_HOME:-$HOME/.local/share}/zed/extensions/installed/lean4game`

### Manual installation

Start the server (replace `:latest` with `:latest-amd64` in **both** commands on x86-64 Linux):

```sh
docker pull veryshyjelly/lean4game:latest
docker run -d --name lean4game --init --read-only --tmpfs /tmp \
  -p 127.0.0.1:8000:8000 --cap-drop=ALL \
  --security-opt no-new-privileges=true --security-opt seccomp=unconfined \
  veryshyjelly/lean4game:latest
```

The first download is several GB. This is an API, not a website. The port is
bound to **this computer only**. Don't expose it to your network. Docker’s outer
seccomp filter is relaxed for Bubblewrap's user namespaces; the proof checker
still runs sandboxed as a non-root user. See troubleshooting below for Linux
hosts with AppArmor.

The running container already has the matching installers. Run this in a
**host terminal** with Zed closed. For CLI only, omit `--zed`.

```sh
kit=$(mktemp -d)
docker cp lean4game:/opt/lean4game/. "$kit/"
sh "$kit/install.sh" --zed
export PATH="$HOME/.local/bin:$PATH"
lean4game ls
```

`ls` should list the bundled IDs, including `nng4`. Keep the `export PATH` line in
your shell profile so Zed can find the language server after restarting. You
don't need to build an extension or install one from the marketplace.

[Solve your first level](#solve-your-first-level).

### Standalone downloads

If you already have a trusted server or want to install independently of
Docker, get the [latest release](https://github.com/veryshyjelly/lean4game/releases/latest).
The kit selects a client for your platform. This installs the CLI and Zed
extension together; quit Zed first.

```sh
(
  set -eu
  cd "$(mktemp -d)"
  release=https://github.com/veryshyjelly/lean4game/releases/latest/download
  curl -fLO "$release/lean4game-kit.tar.gz"
  curl -fLO "$release/SHA256SUMS"
  grep '  lean4game-kit\.tar\.gz$' SHA256SUMS > kit.sha256
  if command -v sha256sum >/dev/null; then sha256sum -c kit.sha256; else shasum -a 256 -c kit.sha256; fi
  tar -xzf lean4game-kit.tar.gz
  sh install.sh --zed
)
export PATH="$HOME/.local/bin:$PATH"
lean4game --version
```

For a smaller download, get a single archive from the
[latest release](https://github.com/veryshyjelly/lean4game/releases/latest).
Check it against `SHA256SUMS`, extract it into a fresh folder and run the
listed command there. Each release names the matching Docker tag.

| Download | Contents | Command |
| --- | --- | --- |
| `lean4game-darwin-arm64.tar.gz` | Apple Silicon CLI, terminal and LSP | `sh install.sh` |
| `lean4game-linux-arm64.tar.gz` | Linux ARM64 CLI, terminal and LSP | `sh install.sh` |
| `lean4game-linux-amd64.tar.gz` | Linux x86-64 CLI, terminal and LSP | `sh install.sh` |
| `lean4game-zed.tar.gz` | Zed extension and grammar; requires the CLI | `sh install-zed.sh` |
| `lean4game-kit.tar.gz` | All three clients and the Zed extension | `sh install.sh --zed` |

To switch servers, reopen the same game. Your proof files, progress and unlocks
stay in the same folder. Only use a server you trust: live checks send the active
proof, including unsaved edits.

```sh
lean4game open nng4 --server https://your-server  # use this server for NNG
lean4game config --server http://127.0.0.1:8000  # set the default for ls and open
lean4game open nng4                              # switch NNG back to the default
```

### Troubleshooting

Run `lean4game doctor` first. Inside a game it checks that workspace’s trust,
server and editor connection. Use `lean4game doctor --offline` for local checks
only. It never submits proofs or changes settings.

- **Connection refused or unexpected catalog:** check `docker logs lean4game`,
  `curl -fsS http://127.0.0.1:8000/api/games` and `lean4game config`. Upgrades
  retain saved settings. To use a different port, change only the first `8000`
  in the port mapping and configure that port on the CLI.
- **No editor diagnostics:** check `command -v lean4game` inside Zed, restart
  Zed and open the generated game folder, not a single file or its parent.
- **`ls` works but checks fail:** look for Bubblewrap errors in `docker logs lean4game`.
  The Docker host needs unprivileged user namespaces and a policy allowing
  mounts inside them. Some Linux distributions block these with AppArmor.
  Use a compatible Docker VM or a dedicated AppArmor profile. Do not run
  privileged or disable the proof sandbox.

The image also includes `source.tar.gz` with the corresponding application
sources and licenses. The GitHub release links to the same source revision. The image works offline once
pulled. Only pull images you trust: the installer runs native code on your host.

## Hosting with Docker

For the normal installation, use the published image above. For a source
build, run `docker build -t lean4game:local .` and substitute that tag in the
run command. The `app` build is server-only; it does not include `/opt/lean4game`.
For the player packages see the [CLI guide](cli/README.md#developer-builds)
and [Zed guide](zed/README.md). The [development guide](doc/development.md)
describes the catalog and offline checks. For remote hosting, put the API behind
TLS and access control and restrict the outer seccomp profile to the operations
Bubblewrap needs. There is no built-in authentication.

To supply [additional prebuilt games](doc/server/setup.md#installing-prebuilt-games),
mount a prepared named volume with `-v lean4game-games:/app/games:ro`.
To customize the game list, mount a read-only configuration
file at `/app/server/config.json`; see [server setup](doc/server/setup.md).

## Creating a Game

Please follow the tutorial [Creating a Game](doc/game/create_game.md). In particular, the following steps may be of interest:

- Step 6: [How to Run Games Locally](doc/game/running_locally.md)
- Step 8: [How to Update an existing Game](doc/game/update_game.md)
- Step 10: [How to Publish a Game](doc/game/publish_game.md)

## Development

[Docker workflow](doc/development.md) · [HTTP API](doc/server/api.md) · [Server settings](doc/server/server.md) · [Security](SECURITY.md)

| Directory | Responsibility |
| --- | --- |
| `cli/` | Native terminal UI, gameplay, persistence, HTTP client, coordinator, LSP and installer |
| `zed/` | Editor integration and grammar |
| `shared/` | Shared Rust wire types, ID rules, source mapping and LSP framing |
| `server/` | HTTP handlers, Lean process management and sandbox |
| `lean/` | Independent GameServer Lake package and authoring DSL |
| `games/` | Versioned game sources and licenses, one directory per short name |
| `catalog/` | Game IDs, dependency checks, offline compilation and verification |
| `tests/fixtures/` | Small integration game and expected proof |

## Licensing

The overall project is licensed under GPLv3 as set out in the file `LICENSE`.

The original Robo images are licensed under CC BY 4.0, as set out in `licenses/LICENSE_ROBO_IMAGES_CC_BY`.
See the source repository https://github.com/hhu-adam/Robo-Images for more details about the images.

Further, some Lean snippets have been copied and modified from `lean4`, `batteries`, or `mathlib4` under Apache 2.0 licenses
of these projects, which are included under `licenses/`. The files with reused code are marked and contain the relevant
copyright information.

## Contact

Report problems with this fork on [GitHub Issues](https://github.com/veryshyjelly/lean4game/issues). For questions about a specific game, contact its maintainers below.

| Game                                                                              | Maintainer                                              |
| --------------------------------------------------------------------------------- | ------------------------------------------------------- |
| [Knights and Knaves](https://github.com/jadabouhawili/knightsandknaves-lean4game) | [Jad Abou Hawili](https://github.com/JadAbouHawili)     |
| [Linear Algebra Game](https://github.com/zrtmrh/linearalgebragame)                | [ZRTMRH](https://github.com/ZRTMRH)                     |
| [Logic Game](https://github.com/trequetrum/lean4game-logic)                       | [Trequetrum](https://github.com/Trequetrum)             |
| [Natural Number Game (NNG)](https://github.com/leanprover-community/nng4)         | [Kevin Buzzard](https://github.com/kbuzzard)            |
| [Real Analysis Game](https://github.com/alexkontorovich/realanalysisgame)         | [Alex Kontorovich](https://github.com/AlexKontorovich)  |
| [Reintroduction to Proofs](https://github.com/emilyriehl/reintroductiontoproofs)  | [Emily Riehl](https://github.com/emilyriehl)            |
| [Robo / Scribble](https://github.com/hhu-adam/robo)                               | [Marcus Zibrowius](https://github.com/TentativeConvert) |
| [Set Theory Game](https://github.com/djvelleman/stg4)                             | [Dan Velleman](https://github.com/djvelleman)           |
| [Number Theory Game](https://github.com/k88-b/numbertheorygame)                   | [Konstantin Belyanin](https://github.com/k88-b)         |

## Credits

[Ayush Biswas](https://github.com/veryshyjelly) independently maintains this fork of the [Lean Game Server](https://github.com/leanprover-community/lean4game).

Developed by: Alexander Bentkamp, Jon Eugster, Marcus Zibrowius

Special thanks to several student assistants at [HHU](https://www.math.hhu.de) for contributing to this project

- It is based on ideas from the [Lean Game Maker](https://github.com/mpedramfar/Lean-game-maker) and the [Natural Number Game
  (NNG)](https://www.ma.imperial.ac.uk/~buzzard/xena/natural_number_game/) by Kevin Buzzard and Mohammad Pedramfar
- An early prototype by Patrick Massot inspired the first draft of this project
- Parts of the unicode abbreviation feature were inspired by [@leanprover/unicode-input-component](https://www.npmjs.com/package/@leanprover/unicode-input-component).

### Translations

We are greatful for the work of many translators helping us to bring this learning
ressource to different languages:

- Andrii Kurdiumov: ukrainian
- Arnaud Bodin: french
- Bulhwi Cha: korean
- Federico Dal Pio Luogo: italian
- Konstantin Belyanin: russian
- Luís Felipe Marques: portugese
- Violeta Hernández Palacios: spanish
- WangZhihong (Rex): chinese
- `JiechengZhao`: chinese
- `miguelmarco`: spanish

This list is likely incomplete.
If you contributed and your name is not on this list yet, please open a PR!
