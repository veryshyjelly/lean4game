import Game.Puzzle
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

set_option hygiene false in
macro "FactorGap" name:(ppSpace ident)? : command => do
  let sig ← `(Lean.Parser.Command.declSig| (a b c : ℝ) :
    3 * a * b * c - (a^2 * (b + c - a) + b^2 * (c + a - b) + c^2 * (a + b - c)) =
      (a - b)^2 * (a + b - c) + c * (a - c) * (b - c))
  let hint ← `(tactic| Hint (hidden := true) "Try `ring`: both sides are polynomials, so you do not need to expand them by hand.")
  let ring ← `(tactic| ring)
  let tactics := if name.isSome then #[ring] else #[hint, ring]
  let proof ← `(Lean.Parser.Command.declVal| := by $[$tactics]*)
  match name with
  | some name => `(command| theorem $name $sig:declSig $proof:declVal)
  | none => `(command| Puzzle $sig:declSig $proof:declVal)

World "Inequalities"
Level 1

Title "Factor the gap"
Introduction "To prove an inequality, it helps to write the difference between its two sides in a form whose sign you can read. Here, check the polynomial identity we will use in the next level. No inequalities are needed yet."

/-- `ring` proves polynomial identities by putting both sides into a common form. -/
TacticDoc ring

FactorGap

Conclusion "If `a ≥ b ≥ c ≥ 0`, each product on the right is nonnegative. The next level asks you to handle arbitrary nonnegative inputs."

NewTactic ring
