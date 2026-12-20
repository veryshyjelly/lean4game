# Server

How to run the server on a machine is described in the [setup](setup.md), its architecture in
[development](../development.md#architecture).

## Environment variables

Supply these through your Docker deployment, not the player workspace.

### Server

| Name                           | Type                          | Description                                                                                                                                                                                                                    | Default                  |
| ------------------------------ | ----------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ | ------------------------ |
| `NODE_ENV`                     | `development` or `production` | `development` is set when started in development mode. It might activate some features only used for development. Most notably, **it disables bubblewrap**!                                                                    | `production`             |
| `NO_BWRAP`                     | boolean                       | starts the Lean server without bubblewrap container. You should provide your own sandbox instead to avoid arbitrary user code being run on your machine!                                                                       | `false`                  |
| `PORT`                         | number                        | port of the server                                                                                                                                                                                                             | `8000`                   |
| `HOST`                         | string                        | address where the server listens on, e.g. `127.0.0.1` to only accept connections from a reverse proxy on the same machine                                                                                                      | all addresses            |
| `GAMES_DIR`                    | string                        | the path to the folder containing the games, relative from the `server/` folder.                                                                                                                                               | `../games`               |
| `LEAN_MAX_OPEN_DOCS`           | number                        | how many level documents an instance keeps open between checks. Each open document is a separate Lean worker process with the game's imports loaded; the least recently checked document is closed when the limit is exceeded. | `1`                      |
| `LEAN_CHECK_TIMEOUT_MS`        | number                        | maximal duration of a proof check in milliseconds. A check taking longer is answered with `504` and its Lean worker is stopped.                                                                                                | `120000`                 |
| `LEAN_IDLE_MINUTES`            | number                        | an instance without a check or keepalive for this many minutes is stopped                                                                                                                                                      | `5`                      |
| `LEAN4GAME_OFFLINE_TOOLCHAIN` | boolean | Use only an already installed pinned Lean release, without invoking Elan. | `false` |
| `CONFIG_PATH`                  | string                        | path of the config file, relative from the `server/` folder                                                                                                                                                                    | `config.json`            |
| `LEAN4GAME_METRICS` | boolean | separate metrics listener on port 9091 | `false` |

## Configuration

The server rereads the game list settings from `CONFIG_PATH` on each listing.

| Field               | Type                                         | Description                                                                                           | Default |
| ------------------- | -------------------------------------------- | ----------------------------------------------------------------------------------------------------- | ------- |
| `featuredGames`     | `string[]`          | additional short names visible in `/api/games`. Featured games which are not installed are skipped. | `[]`    |
| `listImportedGames` | boolean                                      | whether `/api/games` also lists all other installed games (legacy setting name).                                             | `false` |
