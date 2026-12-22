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
for inventory and tactics. `hovers` and `trace` are optional booleans. Malformed inputs return
400 before instance lookup or scheduling. A valid request for an expired instance
returns 404; superseded checks return 409 and timed-out checks return 504.

Starting a session returns 201 with an `id`, or 503 when capacity is full. Stop waits for worker cleanup. Only the newest waiting request is kept per session. One deadline covers queueing and checking.

## Optional tactic trace

Set `trace: true` for interactive proof inspection. The `trace` response is
optional and nullable. `trace.frames` contains source tactic ranges with `start`
and `stop` pairs `[line, character]` (exclusive end) and `before` / `after`
arrays of zero-based indices into `trace.goals`. Positions use the diagnostic
coordinate system: zero-based lines in the submitted proof and UTF-16 columns
including the runner’s two spaces. The client maps them back to the original
buffer. Ranges may be nested. Goals have no trace-specific hints or hovers.

The checker omits the trace if rendering fails, or if it exceeds 512 frames,
64 goals per state, or 2 MiB of unique rendered goal JSON. Use `steps` for
hints, diagnostics and fallback, and `completed` for the proof verdict. An
empty `after` can mean just one nested subproof closed.
