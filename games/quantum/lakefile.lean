import Lake
open Lake DSL

require "hhu-adam" / GameServer from "../../lean"

package Game where
  leanOptions := #[
    ⟨`linter.all, false⟩,
    ⟨`pp.showLetValues, true⟩,
    ⟨`tactic.hygienic, false⟩,
    ⟨`maxHeartbeats, 8000000⟩,
    ⟨`maxRecDepth, 4000⟩]
  moreLeanArgs := #["-Dtrace.debug=false"]
  moreServerOptions := #[⟨`trace.debug, true⟩]

@[default_target]
lean_lib Game where
  needs := #[`@GameServer/GameServer]
