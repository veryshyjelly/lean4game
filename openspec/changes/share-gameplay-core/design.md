## Context

`proofOfCode` drops blank lines and strips base indentation. Raw Transcript reconstructs line numbers separately. The server adds a Runner header and indentation. Diagnostics already use proof-relative lines; do not subtract the header twice.

## Goals / Non-Goals

Use one set of game rules for browser and headless callers. Keep React, query caching, browser lifecycle events and storage adapters outside shared code. Do not rewrite Lean parsing or invent a new protocol.

## Decisions

- Export shared API types and validation from one workspace. Replace both API copies and the `cmp` script. Validate level identity, allowed difficulty, arrays and bounded request sizes before building Lean input.
- Provide `listGames`, `getGame`, `getLevel`, `getInventory`, `getDoc`, `getTranslations`, `openSession` and session `check`, `keepAlive`, `close`. Inject base URL and transport. Keep server-specific modules out of browser bundles.
- Return steps and source positions from one parser. Keep raw text separate from normalized server input. Test actual diagnostic character units with Unicode and convert to editor positions once.
- Extract progress migration, unlock and completion decisions. Keep local persistence per client. Only fresh `completed` results award completion; warnings remain distinguishable. Lean Runner remains authoritative for the submitted difficulty and inventory.

## Risks / Trade-offs

A session supports one running and one replaceable queued check. Discard stale results by document and revision, treat 409 as superseded, restart an expired instance once on 404, and surface 504 without retry loops. Preserve Typewriter step boundaries rather than re-parsing them. Migrate one browser consumer at a time and compare against fixtures.
