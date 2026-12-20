# Server

How to run the server on a machine is described in the [setup](setup.md), its architecture in
[development](../development.md#architecture).

## Environment variables

Supply these through your Docker deployment, not the player workspace.

### Server

| Name | Default | Meaning |
| --- | --- | --- |
| `HOST`, `PORT` | `0.0.0.0`, `8000` | API bind address and port |
| `GAMES_DIR`, `CONFIG_PATH` | `../games`, `config.json` | Relative to `server/` unless absolute |
| `LEAN_MAX_SESSIONS` | `2` | Maximum simultaneous Lean sessions, including starting and stopping workers. Size for your games and container memory. |
| `LEAN_CHECK_TIMEOUT_MS` | `120000` | Check deadline including queue time; an overrun in Lean retires that worker. |
| `LEAN_IDLE_MINUTES` | `5` | Stop idle sessions unless kept alive. |
| `LEAN4GAME_METRICS` | `false` | Set `true` to bind `/metrics` on `0.0.0.0:9091`. Keep this listener private. |
| `LEAN4GAME_OFFLINE_TOOLCHAIN` | `true` in runtime image | Only an already installed pinned Lean release may be used. |

Each session opens one document at a time. Installed games always use
Bubblewrap. Development settings for TestGame are described in the
[Docker guide](../development.md#docker-development).

## Configuration

The server rereads the game list settings from `CONFIG_PATH` on each listing.

| Field               | Type                                         | Description                                                                                           | Default |
| ------------------- | -------------------------------------------- | ----------------------------------------------------------------------------------------------------- | ------- |
| `featuredGames`     | `string[]`          | additional short names visible in `/api/games`. Featured games which are not installed are skipped. | `[]`    |
| `listImportedGames` | boolean                                      | whether `/api/games` also lists all other installed games (legacy setting name).                                             | `false` |
