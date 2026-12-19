# Repository instructions

Develop, build, and test Lean4Game in Docker only. Edit source in the checkout, but do not run `npm`, `npx`, `elan`, `lean`, `lake`, or Cypress directly on the host. Do not bind-mount the checkout into a writable container or generate `node_modules`, `dist`, `.lake`, or test artifacts in it.

- Start the app with `docker compose up --build`; add `--watch` to rebuild on source changes. Open <http://localhost:8000>.
- Run the Lean and Cypress suites with `docker compose run --rm --build checks`. Override the command with `npm run test:lean` for just the Lean suite.
- Keep build caches in Docker and installed games and companion trust records in their named volumes. Use a separate Compose project for populated-volume smoke fixtures; do not seed or delete normal development volumes.

See [development setup](doc/development.md#docker-development) for details.
