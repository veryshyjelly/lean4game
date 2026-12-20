[![Lean](https://img.shields.io/badge/Lean-v4.36.0-blue)](https://github.com/veryshyjelly/lean4game/blob/main/lean/lean-toolchain)
[![Rust](https://img.shields.io/badge/Rust-1.92-orange)](https://rust-lang.org/)
[![GitHub license](https://img.shields.io/badge/License-GPL_3.0-blue.svg)](https://github.com/veryshyjelly/lean4game/blob/main/LICENSE)
[![ci status](https://github.com/veryshyjelly/lean4game/actions/workflows/test.yml/badge.svg)](https://github.com/veryshyjelly/lean4game/actions/workflows/test.yml)

# Lean4Game

Solve Lean proofs in your terminal and editor. [Ayush Biswas](https://github.com/veryshyjelly) independently maintains this fork of the [Lean Game Server](https://github.com/leanprover-community/lean4game).

## Play

[Install the CLI](cli/README.md#install) and optionally the [Zed extension](zed/README.md).
One executable runs the terminal and language server. No local Lean or JavaScript runtime is required. The server checks your proof;
your proof files and progress stay in the workspace. The editor sends unsaved
changes in registered files to the selected server, so only use a trusted one.

```sh
lean4game ls
lean4game open nng4
# In the opened proof folder:
lean4game
```

Use the short name printed by `ls`. In the terminal
press **1** for Chat, **2** for Inventory, **3** for Map, or **?** for help.
See the [CLI guide](cli/README.md) for `check`, workspace settings and shortcuts.

## Hosting with Docker

Build the image from this repository, then run it on a Docker host:

```sh
docker build -t lean4game:local .
docker run --rm --init -p 127.0.0.1:8000:8000 \
  --cap-drop=ALL --security-opt no-new-privileges=true \
  --security-opt seccomp=unconfined lean4game:local
```

List games with `lean4game ls --server http://localhost:8000`. This is an API
server, not a website. ARM64 builds compile twelve bundled games offline from `games/` using the public
`veryshyjelly/lean-base:latest` image (CI pins its digest).
Other architectures have no preinstalled catalog. The runtime host does not need
a checkout, Node.js, Lean, or a build cache. Bundled games are separate from the
read-only installed games volume. See [Docker development](doc/development.md#arm64-community-catalog)
for the pinned catalog and offline proof checks.
The image is prepared at build time; playing installed games does not require GitHub access.

The container runs as a non-root user and keeps Bubblewrap enabled for Lean.
Docker's default seccomp profile blocks namespace operations that Bubblewrap
needs. The example relaxes that outer filter; for a public deployment, prefer a
custom seccomp profile that allows the required operations over `seccomp=unconfined`.
The Docker host must also support unprivileged user namespaces. Do not use
`--privileged` or disable Bubblewrap to work around host restrictions.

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

## Licencing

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
