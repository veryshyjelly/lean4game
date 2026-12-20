# API

This file lists all endpoints of the server's public API. See [the shared HTTP contracts](../../shared/src/lib.rs) for request and response types.

| Endpoint | Method | Purpose |
| --- | --- | --- |
| `/api/games` | GET | Alphabetical array of short names |
| `/api/data/:game/game` | GET | Game metadata and world graph |
| `/api/data/:game/level/:world/:level` | GET | Statement, hints configuration and inventory |
| `/api/data/:game/doc/:kind/:name` | GET | Tactic, theorem or definition documentation |
| `/api/lean/start/:game` | POST | Start a Lean instance |
| `/api/lean/instances/:id/check` | POST | Validate a proof |
| `/api/lean/instances/:id/keepalive` | POST | Keep an idle instance alive (normally once per minute) |
| `/api/lean/instances/:id/stop` | POST | Release the instance |

Proof checks accept JSON up to 100 KiB (413 above that limit). Supply a nonempty
world identifier, a positive integer level, difficulty 0, 1 or 2, and string arrays
for inventory and tactics. `hovers` is an optional boolean. Malformed inputs return
400 before instance lookup or scheduling. A valid request for an expired instance
returns 404; superseded checks return 409 and timed-out checks return 504.

Starting a session returns 201 with an `id`, or 503 when capacity is full. Stop waits for worker cleanup. Only the newest waiting request is kept per session. One deadline covers queueing and checking.
