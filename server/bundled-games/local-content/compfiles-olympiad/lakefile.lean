-- Adapted from GameSkeleton/lakefile.lean for the in-repo catalog.
import Lake
open Lake DSL

require "hhu-adam" / GameServer from "../../../lean"
require "leanprover-community" / mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

package Game where
  leanOptions := #[
    ⟨`linter.all, false⟩,
    ⟨`pp.showLetValues, true⟩,
    ⟨`tactic.hygienic, false⟩]
  moreLeanArgs := #["-Dtrace.debug=false"]
  moreServerOptions := #[⟨`trace.debug, true⟩]

target makeGameInputs pkg : Unit := do
  let imagesDir := pkg.dir / "images"
  let imagesJob ← if ← imagesDir.isDir then
      inputDir imagesDir (text := false) (fun _ => true)
    else
      pure (Job.pure #[])

  let i18nConfig := pkg.dir / ".i18n" / "config.json"
  let configJob ← if ← i18nConfig.pathExists then
      inputTextFile i18nConfig
    else
      pure (Job.pure i18nConfig)

  return imagesJob.mix configJob

@[default_target]
lean_lib Game where
  needs := #[`@GameServer/GameServer, `@/makeGameInputs]
