# Lean4Game implementation order

Apply and verify each change before starting the next. Each change has a proposal, design, acceptance scenarios and implementation checklist. These are plans, not shipped features.

1. [Simplify the runtime](changes/simplify-game-runtime/proposal.md). Remove web-based game management and telemetry. Keep the existing browser playable with prebuilt games. Confirm the removal list before deleting routes.
2. [Share gameplay methods](changes/share-gameplay-core/proposal.md). Prove the browser and a headless consumer can use the same methods, proof mapping and progress rules.
3. [Add the companion](changes/add-editor-companion/proposal.md). Build a file workspace and terminal client first, then add a lightweight LSP and thin Zed integration. Stop at the terminal milestone if it meets the need.

Check planning artifacts with `openspec validate --all --strict`. Run application checks as documented in AGENTS.md. Do not archive a change until implemented and verified.
