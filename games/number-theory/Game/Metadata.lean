import GameApi
import Mathlib.Tactic.Have
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Use
import Mathlib.Algebra.Order.Ring.Int

-- All levels import this module transitively. Keep the shared tactic set small:
-- each new proof document loads the full import closure before its first check.
macro (priority := high) "ring" : tactic => `(tactic| ring1)
