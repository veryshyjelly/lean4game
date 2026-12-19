## Why

Playing a prepared game should not require operating a GitHub build service, analytics database or monitoring dashboard. Remove that work before adding another client.

## What Changes

- **BREAKING**: remove runtime GitHub import triggers/status, import UI and build jobs. Operators supply prepared games outside the running application.
- **BREAKING**: remove public load and instance-count reporting, play/import statistics, their SQLite writes and the separate metrics listener. Keep request errors, timeouts and operational safeguards.
- Preserve discovery of existing installed games, static catalog configuration, browser gameplay, local player progress, sandboxing and the per-instance API. Document migration without deleting data.

## Capabilities

### New Capabilities
- `play-runtime`: serve installed games without hosting management services.

### Modified Capabilities
None previously tracked in OpenSpec.

## Impact

Browser landing/import pages, Express routes, server dependencies, deployment configuration, Docker, tests and operator docs. No game DSL changes or removal of authoring tools.
