## ADDED Requirements

### Requirement: Framework-independent gameplay
The shared library SHALL load game resources, manage sessions, and compute progress without DOM, React or browser storage dependencies.

#### Scenario: Headless parity
- **WHEN** browser and headless callers check the same level, proof, difficulty and inventory
- **THEN** they receive equivalent goals, hints, diagnostics, completion and unlock decisions

#### Scenario: Superseded result
- **WHEN** an earlier check completes after its document has changed
- **THEN** it cannot award completion or replace newer results

#### Scenario: Session recovery
- **WHEN** the instance expires during a check
- **THEN** the client starts at most one replacement and retries only the current revision once

### Requirement: Proof positions and validation
The implementation SHALL preserve editable text, map normalized proof positions back to the source, and reject malformed check requests before invoking Lean.

#### Scenario: Multiline input
- **WHEN** a diagnostic occurs after blank lines, common indentation and a nested tactic with Unicode
- **THEN** the mapped position identifies the corresponding original line and character

#### Scenario: Malformed proof request
- **WHEN** a check contains non-string tactics or an invalid difficulty
- **THEN** the server returns a client error without scheduling Lean work
