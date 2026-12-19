## ADDED Requirements

### Requirement: Navigate worlds and levels
The companion SHALL use game dependencies and saved progress to determine which levels can be opened and SHALL display the current proof above the map.

#### Scenario: A completed world opens several paths
- **WHEN** the player finishes a world with several eligible successors
- **THEN** the player can choose a branch instead of jumping by file order

#### Scenario: Multiple prerequisites
- **WHEN** a strict player has not completed all prerequisites
- **THEN** the map identifies the missing worlds and does not unlock a new dependent world

### Requirement: Open and resume visited files
The companion SHALL retain existing solutions, generate new proofs only on first visit and request editor focus for explicit navigation when supported.

#### Scenario: Return to a game
- **WHEN** a player restarts the terminal
- **THEN** the last eligible proof, progress and hints are restored without opening every level

#### Scenario: Editor unavailable
- **WHEN** the editor cannot open the selected proof
- **THEN** the terminal still focuses it and exposes its registered path
