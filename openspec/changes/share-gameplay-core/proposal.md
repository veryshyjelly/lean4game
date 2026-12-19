## Why

After `simplify-game-runtime`, make gameplay reusable without a browser. Today API types are copied and proof parsing, progress and session behavior are mixed with UI state.

## What Changes

- Add one TypeScript `shared` workspace for contracts, gameplay methods and pure rules. Adopt it in the browser before adding another client.
- Validate proof requests at the server boundary and separate construction of generated Lean documents from RPC execution.
- Preserve existing play routes, proof steps, authored hints, inventory restrictions and saved progress formats.

## Capabilities

### New Capabilities
- `gameplay-core`: shared browser-independent gameplay methods and document mapping.

### Modified Capabilities
None.

## Impact

Root workspaces, Docker builds, API types, browser state, server request handling, proof checks and tests. No public SDK publishing, new accounts or remote LSP gateway.
