# API

This file lists all endpoints of the server's public API. See [the shared HTTP contracts](../../shared/api.ts) for request and response types.

| Endpoint                                     | Kind   | Description                                                                                                              |
| -------------------------------------------- | ------ | ------------------------------------------------------------------------------------------------------------------------ |
| `/api/lean/start/:owner/:game`               | POST   | start a new Lean instance for a game                                                                                     |
| `/api/lean/instances/:id`                    | GET    | get information about an existing instance (not used in leangame)                                                        |
| `/api/lean/instances/:id`                    | DELETE | delete the instance. Same as `/api/lean/instances/:id/stop` (not used in leangame)                                       |
| `/api/lean/instances/:id/check`              | POST   | submit a proof to the Lean instance to validate                                                                          |
| `/api/lean/instances/:id/keepalive`          | POST   | keep the instance running. Should be called about once per minute (see `LEAN_IDLE_MINUTES`) if no other request occurred |
| `/api/lean/instances/:id/stop`               | POST   | delete the instance. Same as `DELETE` on `/api/lean/instances/:id`                                                       |
| `/api/games`                                 | GET    | list of visible games                                                                                                    |
| `/api/config`                                | GET    | the public part of the server config: announcements, contact information and legal texts                                 |
| `/api/data/:owner/:game/game`                | GET    | game: game info                                                                                                          |
| `/api/data/:owner/:game/inventory`           | GET    | game: inventory                                                                                                          |
| `/api/data/:owner/:game/level/:world/:level` | GET    | game: level info                                                                                                         |
| `/api/data/:owner/:game/doc/:kind/:name`     | GET    | game: an inventory entry, `:kind` is one of `tactic`, `theorem`, or `definition`                                         |
| `/api/data/:owner/:game/images/*file`        | GET    | game: images, e.g. `images/cover.png`                                                                                    |
| `/api/i18n/:owner/:game/:lang`               | GET    | game: translations                                                                                                       |

Proof checks accept JSON up to 100 KiB (413 above that limit). Supply a nonempty
world identifier, a positive integer level, difficulty 0, 1 or 2, and string arrays
for inventory and tactics. `hovers` is an optional boolean. Malformed inputs return
400 before instance lookup or scheduling. A valid request for an expired instance
returns 404; superseded checks return 409 and timed-out checks return 504.
