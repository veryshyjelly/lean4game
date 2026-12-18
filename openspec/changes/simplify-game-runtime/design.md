## Context

`server/src/gameData.ts` uses `import/imported.ts` for read-only directory lookup. Removing the import directory wholesale would break installed games. `server/src/index.ts` also records activity during proof checks. Those writes are not player progress.

## Goals / Non-Goals

Keep one play-only runtime. Do not replace the manager with another admin tool, change game IDs, drop legal information, redesign the UI or delete installed data.

## Decisions

- Move safe directory lookup and enumeration out of the importer first. Preserve bundled precedence, configured visibility, translations and the opt-in test fixture. Missing games return a useful unavailable state, not an import prompt.
- Remove management consumers and endpoints together. Keep session start, per-instance status, check, keepalive and both stop forms. Preserve scheduling, idle cleanup, sandbox isolation and minimal error logging.
- Remove analytics-only migrations, writes and deployment wiring, not the existing data. Leave normal volumes untouched. A feature flag would retain two paths to maintain.

## Risks / Trade-offs

Deployments relying on web installation or metrics need migration notes. An empty install needs a documented way to provide a prepared catalog. Existing local deletions of the pilot and devcontainer are independent work: check Docker targets against the actual tree, never silently restore or stage those files.

## Migration Plan

Inventory consumers, agree on removals, prove catalog lookup, then remove management. Verify in a separate Compose project with fresh and populated fixtures. Roll back using the previous image and unchanged volumes.
