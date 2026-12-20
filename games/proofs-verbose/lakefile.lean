import Lake
open Lake DSL

require GameServer from "../../lean"
require "leanprover-community" / mathlib @ git "v4.36.0"
-- The shared Lean base supplies the Lean 4.36 port of emilyriehl/verbose-lean4 at e3a22562949290158f362df30852bf8e74f4f08a.
require verbose from ".lake/packages/verbose"

package Game where
  /- Used in all cases. -/
  leanOptions := #[
    /- linter warnings might block the player. (IMPORTANT) -/
    ⟨`linter.all, false⟩,
    /- to display the values of let declarations, like `:= 42` (IMPORTANT)  -/
    ⟨`pp.showLetValues, true⟩,
    /- make all assumptions always accessible. -/
    ⟨`tactic.hygienic, false⟩]
  /- Used when calling `lake build`. -/
  moreLeanArgs := #[
    -- TODO: replace with `lean4game.verbose`
    "-Dtrace.debug=false"]
  /- Used when opening a file in VSCode or when playing the game. -/
  moreServerOptions := #[
    -- TODO: replace with `lean4game.verbose`
    ⟨`trace.debug, true⟩]

@[default_target]
lean_lib Game where
  needs := #[`@GameServer/GameServer]
