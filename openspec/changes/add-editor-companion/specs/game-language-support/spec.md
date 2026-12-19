## ADDED Requirements

### Requirement: Lightweight game-aware language support
The stdio adapter SHALL provide inventory-aware completion, documentation hover and source-mapped diagnostics for registered game documents without local Lean.

#### Scenario: Restricted inventory
- **WHEN** the player requests completion in a proof
- **THEN** suggestions exclude hidden, disabled and still-locked items and include relevant unlocked items and applicable local hypotheses

#### Scenario: Manually entered restricted tactic
- **WHEN** Lean reports a restriction warning or error for a manually typed tactic
- **THEN** the adapter preserves the severity and maps the diagnostic to the corresponding editor position

#### Scenario: Concurrent terminal and editor
- **WHEN** an LSP edit and a file save report the same revision while the terminal is running
- **THEN** a single coordinator submits at most one check for the same proof and game state and only publishes current results

### Requirement: Isolated Zed integration
The Zed extension SHALL associate game highlighting and adapter startup with `.leangame` without claiming ordinary Lean files.

#### Scenario: Mixed project
- **WHEN** the player opens a standalone game tactic block beside a `.lean` module
- **THEN** the game document gets syntax highlighting and game language services while the module keeps its usual language tooling
