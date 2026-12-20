import Lake
open Lake DSL

require "hhu-adam" / GameServer from "../../lean"
require "leanprover-community" / mathlib @ git "v4.36.0"

package Game where
  /- Used in all cases. -/
  leanOptions := #[
    ⟨`linter.all, false⟩,
    ⟨`pp.showLetValues, true⟩,
    ⟨`tactic.hygienic, false⟩]
  /- Used when calling `lake build`. -/
  moreLeanArgs := #["-Dtrace.debug=false"]
  moreServerOptions := #[⟨`trace.debug, true⟩]

@[default_target]
lean_lib Game where
  needs := #[`@GameServer/GameServer]
