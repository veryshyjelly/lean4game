# lean4game-core

This crate contains the game ID and proof wire contracts, Lean source position
mapping, and bounded LSP framing. The client owns its HTTP calls, navigation,
progress and disk format. The server owns sessions and Lean process lifetime.

Game IDs use the short names in `catalog/community.json`. Both the catalog
installer and this crate read `catalog/aliases.json`; update them together.
Run `docker compose run --rm --build quick-checks` to test the workspace.
