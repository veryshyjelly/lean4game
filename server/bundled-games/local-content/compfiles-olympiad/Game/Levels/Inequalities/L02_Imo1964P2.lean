/-
Copyright (c) 2024 David Renshaw. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Renshaw
Adapted for Lean4Game: generalized the hypotheses to nonnegative real numbers,
refactored the proof to use the warm-up identity, and added teaching material.
-/
import Game.Levels.Inequalities.L01_Factor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.WLOG

FactorGap olympiad_gap

World "Inequalities"
Level 2

Title "IMO 1964, Problem 2"
Introduction "The original problem asks for a bound in terms of the three side lengths of a triangle. We will prove the same bound for any three nonnegative real numbers. The expression is unchanged when you permute the variables, so you can choose an order that makes the warm-up factorization useful."

/-- `wlog h : P generalizing a b c with ih` lets you prove the goal under `P`. First you must handle `¬ P` using `ih`, the result for inputs satisfying `P`. -/
TacticDoc wlog

/-- `have h : P := by ...` adds an intermediate fact `h` after you prove `P`. -/
TacticDoc «have»

/-- `exact e` closes the current goal when `e` is a proof of it. -/
TacticDoc exact

/-- `rcases e with h₁ | h₂` splits a disjunction `e` into two cases. -/
TacticDoc rcases

/-- `linarith` combines inequalities and equalities by linear arithmetic. Use `linarith only [h]` to restrict it to `h`; it also normalizes polynomial expressions, which can verify a permutation of the goal. -/
TacticDoc linarith

/-- `apply h` works backward from the conclusion of `h`, leaving its premises to prove. -/
TacticDoc apply

/-- `rw [h]` rewrites the goal using an equality `h`. -/
TacticDoc rw

/-- If `a ≤ b` fails, `le_of_not_ge` gives `b ≤ a`. -/
TheoremDoc le_of_not_ge as "le_of_not_ge"

/-- `le_total a b` says that at least one of `a ≤ b` and `b ≤ a` holds. -/
TheoremDoc le_total as "le_total"

/-- `le_trans` chains two inequalities. -/
TheoremDoc le_trans as "le_trans"

/-- `sub_nonneg.mp` turns a nonnegative difference into an inequality; `sub_nonneg.mpr` goes the other way. -/
TheoremDoc sub_nonneg as "sub_nonneg"

/-- The square of a real number is nonnegative. -/
TheoremDoc sq_nonneg as "sq_nonneg"

/-- A product of two nonnegative numbers is nonnegative. -/
TheoremDoc mul_nonneg as "mul_nonneg"

/-- A sum of two nonnegative numbers is nonnegative. -/
TheoremDoc add_nonneg as "add_nonneg"

/-- Use `rw [olympiad_gap]` to replace the difference by a sum of products. -/
TheoremDoc olympiad_gap as "olympiad_gap"

Puzzle (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a^2 * (b + c - a) + b^2 * (c + a - b) + c^2 * (a + b - c) ≤ 3 * a * b * c := by
  Hint (hidden := true) (strict := true) "Start with `wlog hcb : c ≤ b generalizing a b c with ih`. In the case where `c ≤ b` fails, swap the roles of `b` and `c`."
  wlog hcb : c ≤ b generalizing a b c with ih
  · Hint (hidden := true) (strict := true) "Get `b ≤ c` with `le_of_not_ge {hcb}`. Then you can swap `b` and `c`."
    have hbc : b ≤ c := le_of_not_ge hcb
    Hint (hidden := true) "Apply `{ih}` to the order `a, c, b`, using `{hbc}` to justify that order. Use `linarith only` on the resulting inequality."
    linarith only [ih a c b ha hc hb hbc]
  Hint (hidden := true) (strict := true) "Now try `wlog hba : b ≤ a generalizing a b c with ih`. If `b ≤ a` fails, split on `le_total c a` to choose the permutation."
  wlog hba : b ≤ a generalizing a b c with ih
  · Hint (hidden := true) (strict := true) "Get `a ≤ b` with `le_of_not_ge {hba}`. This puts `b` first; it remains to compare `a` and `c`."
    have hab : a ≤ b := le_of_not_ge hba
    Hint (hidden := true) (strict := true) "Use `rcases le_total c a` to separate the orders `b, a, c` and `b, c, a`."
    rcases le_total c a with hca | hac
    · Hint (hidden := true) "Apply `{ih}` to the order `b, a, c`, using `{hca}` and `{hab}` for the comparisons. Use `linarith only` on the resulting inequality."
      linarith only [ih b a c hb ha hc hca hab]
    · Hint (hidden := true) "Apply `{ih}` to the order `b, c, a`, using `{hac}` and `{hcb}` for the comparisons. Use `linarith only` on the resulting inequality."
      linarith only [ih b c a hb hc ha hac hcb]
  Hint (hidden := true) "The inputs are now ordered. Use `apply sub_nonneg.mp` to turn the inequality into a statement about the gap."
  apply sub_nonneg.mp
  Hint (hidden := true) "Use `rw [olympiad_gap]` to bring back the warm-up factorization."
  rw [olympiad_gap]
  Hint (hidden := true) (strict := true) "For the first product, the square is nonnegative; show `0 ≤ a + b - c` with `linarith`."
  have hsum : 0 ≤ a + b - c := by linarith
  Hint (hidden := true) (strict := true) "For the second product, get `c ≤ a` with `le_trans {hcb} {hba}`. This will give the sign of `a - c`."
  have hca : c ≤ a := le_trans hcb hba
  Hint (hidden := true) "Use `add_nonneg` and `mul_nonneg` to combine the signs. Use `sq_nonneg` for the square, `{hsum}` for the sum factor, and `sub_nonneg.mpr` on `{hca}` and `{hcb}` for the two differences."
  exact add_nonneg (mul_nonneg (sq_nonneg _) hsum)
    (mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hca)) (sub_nonneg.mpr hcb))

Conclusion "Symmetry let you order the inputs. Then the factorization reduced the olympiad bound to the signs of a few simple factors."

NewTactic wlog «have» exact rcases linarith apply rw
NewTheorem olympiad_gap le_of_not_ge le_total le_trans sub_nonneg sq_nonneg mul_nonneg add_nonneg
