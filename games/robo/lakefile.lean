import Lake
open Lake DSL

require "hhu-adam" / GameServer from "../../lean"
require "leanprover-community" / mathlib @ git "v4.36.0"

package Game where
  /- Used in all cases. -/
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`pp.unicode.fun, true⟩,
    ⟨`pp.funBinderTypes, true⟩,
    /- display the value of a variable, function, etc. defined with `let` in the info-view -/
    ⟨`pp.showLetValues, true⟩,
    /- linter warnings might block the player. (IMPORTANT) -/
    ⟨`linter.all, false⟩,
    /- make all assumptions always accessible. -/
    ⟨`tactic.hygienic, false⟩]
  /- Used when calling `lake build`. -/
  moreLeanArgs := #[
    -- TODO: replace with `lean4game.verbose`
    "-Dtrace.debug=false"]
  /- Used when opening a file in VSCode or when playing the game. -/
  moreServerOptions := #[
    ⟨`linter.unusedVariables.funArgs, true⟩,
    -- TODO: replace with `lean4game.verbose`
    ⟨`trace.debug, true⟩]

@[default_target]
lean_lib Game
