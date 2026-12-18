## 1. Establish the preservation boundary
- [x] 1.1 Confirm endpoint removals and identify browser, proxy, deployment and external consumers. Document how to supply prebuilt games and roll back.
- [x] 1.2 Check Docker targets for missing pilot inputs separately from management removal. Establish a baseline with Docker checks and isolated catalog fixtures.
- [x] 1.3 Move safe installed-game lookup out of `server/src/import/`; cover bundled precedence, empty catalog, installed games and test-game isolation.

## 2. Remove management
- [x] 2.1 Remove import UI, routes, jobs and import-only dependencies; update missing-game states and translations.
- [x] 2.2 Remove load and aggregate count consumers, routes, metrics listener and analytics database code. Retain per-instance lifecycle and safeguards.
- [x] 2.3 Update deployment wiring, lockfile, API docs and tests; do not delete volumes or databases.

## 3. Verify
- [x] 3.1 Test removed endpoints, no analytics writes, offline sandboxed play and progress reload in isolated Docker fixtures.
- [x] 3.2 Run `docker compose run --rm --build checks` and verify fresh and populated catalog behavior before starting shared code.

## Verification notes

- Baseline: Docker checks passed (36 passing, three skipped statistics cases). The optional pilot inputs were already absent in this checkout; no pilot sources were restored or removed.
- Clean Compose rebuild: Lean and all 42 Cypress cases passed, including the headless proof and progress migration suites.
- Updated sources: Lean and all 36 Cypress tests passed in the cached Compose checks environment. The three obsolete skipped statistics cases were removed.
- `quick-checks` passed offline with a read-only root filesystem, temporary empty and populated catalogs, a legacy database sentinel, and removed-route assertions.
- An isolated production TestGame smoke passed without networking or writable application files: load metadata, start Lean through Bubblewrap, check the initial state and solve `HelloWorld/1` with `rw [g]`, `rw [h]`, keep alive and stop.
- The twelve-game ARM64 image smoke remains a separate CI check. No normal project volumes were seeded or removed.
