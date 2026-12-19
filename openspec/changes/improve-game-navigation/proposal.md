## Why
A project tree is not a game map. It exposes unvisited levels, loses dependencies and forces players to manage files by hand.

## What Changes
Share progression rules with the browser, generate proofs only when visited, add an interactive world map, resume the active proof and request editor focus with standard LSP.

## Capabilities
### New Capabilities
- `game-navigation`: dependency-aware, resumable navigation in proof workspaces.

## Impact
Shared gameplay code, website world tree and companion. No new server or Zed-specific UI. Existing registered paths and progress remain usable.
