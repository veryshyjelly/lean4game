## Decisions
Use world IDs and prerequisite edges from game metadata, not translated labels or file order. Keep level zero (world introduction) outside proof files. Show a compact dependency list for graphs with joins. Preserve existing paths; title slugs apply only to new paths. Coordinator owns lazy creation, focus and editor requests. Store last focus separately from portable progress. Only explicit navigation or resume may request editor focus; never echo edits or saves. Translate registered paths into the client's file URI under its workspace root. Without an attached editor, gameplay still works.

## Trade-offs
The editor extension starts on the first game document, so the first file may need to be opened manually. Switching focus does not close other tabs or discard edits. The project tree can be hidden by the user, not by modifying global editor settings.
