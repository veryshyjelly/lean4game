/-
Copyright (c) 2021 Sara Díaz Real. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sara Díaz Real
Adapted for Lean4Game: extracted the divisibility step into a guided level.
-/
import Game.Levels.Inequalities
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Use

set_option hygiene false in
macro "DvdProduct" name:(ppSpace ident)? : command => do
  let sig ← `(Lean.Parser.Command.declSig| (a b c d : ℤ)
    (h : a * c + b * d = (a + b - c + d) * (-a + b + c + d)) :
    a * c + b * d ∣ (a * b + c * d) * (a * d + b * c))
  let quotientHint ← `(tactic| Hint (hidden := true) (strict := true) "Supply the quotient with `use b ^ 2 + b * d + d ^ 2`.")
  let equalityHint ← `(tactic| Hint (hidden := true) "Subtracting the divisor times the quotient from the dividend gives `b * d` times the difference in `{h}`. Try `linear_combination b * d * {h}`.")
  let useQuotient ← `(tactic| use b ^ 2 + b * d + d ^ 2)
  let proveEquality ← `(tactic| linear_combination b * d * h)
  let tactics := if name.isSome then #[useQuotient, proveEquality]
    else #[quotientHint, useQuotient, equalityHint, proveEquality]
  let proof ← `(Lean.Parser.Command.declVal| := by $[$tactics]*)
  match name with
  | some name => `(command| theorem $name $sig:declSig $proof:declVal)
  | none => `(command| Puzzle $sig:declSig $proof:declVal)

World "NumberTheory"
Level 1

Title "Find the quotient"
Introduction "To prove divisibility, give an integer quotient and show that multiplying by it produces the dividend. The equation in your hypotheses will account for the difference between the two sides."

/-- `use q` supplies the quotient in a divisibility goal, leaving an equality to prove. -/
TacticDoc use

/-- `linear_combination k * h` proves a polynomial equality by normalizing the difference between the goal and `k` times the equality `h`. -/
TacticDoc linear_combination

DvdProduct

Conclusion "You now have the divisibility relation needed for the prime-divisor argument."

NewTactic use linear_combination
