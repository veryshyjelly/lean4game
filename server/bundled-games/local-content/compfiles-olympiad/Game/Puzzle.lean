import GameApi
import I18n.EnvExtension

open Lean Elab Command GameServer

/-- Keep the checked statement and hints, but not the reference theorem.
The proof checker replays the level source before running the player's tactics.
Puzzle prerequisites are explicit: sharing tactics with another world does not
make that world a prerequisite. -/
elab "Puzzle" sig:declSig val:declVal : command => do
  let env ← getEnv
  elabCommand (← `(command| Statement $sig:declSig $val:declVal))
  let level ← getCurLevel
  let keysExt := I18n.untranslatedKeysExt.toEnvExtension
  setEnv (keysExt.setState env (keysExt.getState (← getEnv)))
  modifyCurLevel fun _ => pure { level with
    tactics := { level.tactics with used := #[] }
    theorems := { level.theorems with used := #[] }
    definitions := { level.definitions with used := #[] } }
