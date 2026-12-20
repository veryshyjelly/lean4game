# Repository instructions

Develop, build, and test Lean4Game in Docker only. Edit source in the checkout, but do not run `npm`, `npx`, `elan`, `lean`, or `lake` directly on the host. Do not bind-mount the checkout into a writable container or generate `node_modules`, `dist`, `.lake`, or test artifacts in it.

- Start the app with `docker compose up --build`; add `--watch` to rebuild on source changes. The API listens at <http://localhost:8000>; query `/api/games` to check it.
- Run CLI and server tests with `docker compose run --rm --build cli-checks` and `docker compose run --rm --build quick-checks`. Run Lean and headless TestGame with `docker compose run --rm --build checks`. Override the command with `npm run test:lean` for just the Lean suite.
- Keep build caches in Docker and installed games and CLI trust records in their named volumes. Use a separate Compose project for populated-volume smoke fixtures; do not seed or delete normal development volumes.

See [development setup](doc/development.md#docker-development) for details.
