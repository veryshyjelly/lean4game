## ADDED Requirements

### Requirement: Installed games remain playable
The runtime SHALL resolve bundled and installed games by their existing owner and game identifiers without importing, building or modifying game installations during play.

#### Scenario: Existing installation
- **WHEN** a player opens an installed game and submits a proof without network access to GitHub
- **THEN** the catalog, level, inventory, documentation and sandboxed proof result remain available

#### Scenario: Missing installation
- **WHEN** the requested game is absent
- **THEN** the browser reports it unavailable without offering or starting an import

### Requirement: No runtime management services
The application SHALL omit runtime imports, analytics storage, metrics listeners and public load or aggregate instance reporting.

#### Scenario: Removed services
- **WHEN** a client requests the former import, load or instance-count APIs
- **THEN** the server returns not found without scheduling work or serving the HTML application as an API response

#### Scenario: Player progress survives
- **WHEN** a player completes a level with no writable analytics database
- **THEN** the browser persists completion and inventory locally and the server does not modify existing analytics data
