import Lake
open Lake DSL

require GameServer from "../../lean"
require "leanprover-community" / mathlib @ git "v4.36.0"

package Game where
  /- Used in all cases. -/
  leanOptions := #[
    /- linter warnings might block the player. (IMPORTANT) -/
    ⟨`linter.all, false⟩,

-- THIS \/
    /- to display the values of let declarations, like `:= 42` (IMPORTANT)  -/
--    ⟨`pp.showLetValues, true⟩,
-- THIS /\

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
@[test_driver]
lean_lib Test where
  globs := #[.submodules `Test]
