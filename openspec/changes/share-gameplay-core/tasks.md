## 1. Contracts and source mapping
- [x] 1.1 After runtime cleanup, add `shared` to workspaces, Docker build inputs and watch rules. Replace duplicate API definitions and `api:check`.
- [x] 1.2 Validate check payloads and extract server-side Runner construction; test rejection before scheduling.
- [x] 1.3 Extract proof parsing and source mapping from progress-schema and Raw Transcript. Test multiline steps, CRLF, indentation, blank lines and Unicode.

## 2. Gameplay methods
- [x] 2.1 Implement resource methods and session lifecycle with injectable transport; test expiry, supersession, timeout and cleanup.
- [ ] 2.2 Extract inventory, completion and progress migration rules; preserve existing save-file compatibility.
- [ ] 2.3 Adopt shared methods in web state without moving browser storage, pagehide or UI dependencies into shared code.

## 3. Verify parity
- [ ] 3.1 Add Docker-run headless tests against TestGame comparing progress, step results and hints with browser fixtures.
- [ ] 3.2 Verify both browser editors and old progress imports with Docker checks. Document shared methods and error semantics.
