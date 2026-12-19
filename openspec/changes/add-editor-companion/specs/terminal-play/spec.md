## ADDED Requirements

### Requirement: Stable level identity
The companion SHALL resolve a proof by trusted workspace, game and manifest path rather than by tab order, comments or filename inference.

#### Scenario: Two levels open
- **WHEN** a player edits two registered files in separate panes
- **THEN** checks use each file's own world and level and results never cross between them

#### Scenario: Unregistered document
- **WHEN** a file is unrelated, renamed without a mapping or outside the workspace
- **THEN** the companion does not submit its contents and offers reassociation for unmapped game files

#### Scenario: Reopen workspace
- **WHEN** the player opens a game again
- **THEN** existing proofs and progress survive regeneration

### Requirement: Standalone terminal play
The terminal SHALL support proof checking on save, goals, authored chat, hint reveal, inventory and level navigation without an editor extension.

#### Scenario: Play on save
- **WHEN** a player saves a registered proof and receives a successful completion
- **THEN** the terminal shows completion and persists the shared progress and unlock decisions

#### Scenario: Explicit focus
- **WHEN** the player focuses a different registered file without editing it
- **THEN** the terminal shows that file's level and does not expose unrevealed hints
