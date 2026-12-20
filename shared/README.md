# Gameplay core

`@lean4game/shared` holds the HTTP contracts and pure gameplay rules for the
CLI and server. It does not own presentation, storage or filesystem access.

## Checking a proof

```ts
import { createGameClient } from '@lean4game/shared/client'
import { parseProof } from '@lean4game/shared/proof'

const client = createGameClient('http://localhost:8000')
const session = await client.openSession('testgame')
try {
  const proof = parseProof('rw [g]\nrw [h]')
  const result = await session.check({
    world: 'HelloWorld', level: 1, difficulty: 2,
    inventory: [], tactics: proof.steps,
  })
  for (const step of result.steps) {
    for (const d of step.diagnostics) {
      console.log(proof.sourcePosition(d.line, d.character), d.message)
    }
  }
} finally {
  await session.close()
}
```

TestGame is available in the checks image, not every deployment. Run this
scenario through `docker compose run --rm --build checks` or run just the
headless test with `docker compose run --rm --build checks node --test server/tests/testgame.mjs`.

## Resources and sessions

Pass the server root (without `/api`) to `createGameClient(baseUrl, transport)`.
Transport defaults to `fetch`. `listGames()`, `getGame(game)`, `getLevel(game, world, level)`
and `getDoc(game, kind, name)` return JSON. Game IDs are short names.

- Open one session per game. The caller schedules `keepAlive()` during idle
  editing and calls `close()` when done. Close is idempotent. `session.key` is
  stable; `session.id` tracks the live instance.
- A newer `check` supersedes older checks in the same session. Pass an abort
  signal to invalidate a request even if no new check starts. The server runs
  one check and keeps only the newest waiting check. Ignore HTTP 409 results.
- On HTTP 404 a check or keepalive shares a single restart with concurrent
  requests and retries once if still current. HTTP 504 is surfaced, not retried.
  HTTP errors expose `HttpError.status`; transport errors propagate separately.
- Keep the original editable text. `parseProof` maps diagnostics into zero-based
  UTF-16 source coordinates, returning `undefined` for unmapped lines.
- Use `earnsCompletion(result, current)` only for the active document revision.
  A warning-only result is not completion. `levelRewards` and `mergeInventory`
  apply permanent unlocks.
- `parseGameProgress` reads the workspace save including older `code` entries.
  Persistence is the caller's responsibility.
