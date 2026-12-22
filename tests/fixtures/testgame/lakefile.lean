import Lake
open Lake DSL

require "hhu-adam" / GameServer from "../../../lean"

package Game where
  leanOptions := #[
    ⟨`linter.all, false⟩,
    ⟨`pp.showLetValues, true⟩,
    ⟨`tactic.hygienic, false⟩]
  moreLeanArgs := #["-Dtrace.debug=false"]
  moreServerOptions := #[⟨`trace.debug, true⟩]

target makeGameInputs pkg : Unit := do
  let i18nConfig := pkg.dir / ".i18n" / "config.json"
  let configJob ← if ← i18nConfig.pathExists then
      inputTextFile i18nConfig
    else
      pure (Job.pure i18nConfig)

  return configJob.map fun _ => ()

@[default_target]
lean_lib Game where
  needs := #[`@GameServer/GameServer, `@/makeGameInputs]