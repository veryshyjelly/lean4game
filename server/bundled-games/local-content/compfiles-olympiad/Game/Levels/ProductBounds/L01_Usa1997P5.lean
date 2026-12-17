/-
Copyright (c) 2025 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evan Chen
Adapted for Lean4Game with original instructions and a local denominator comparison.
-/
import Game.Puzzle
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

World "ProductBounds"
Level 1

Title "USA 1997, Problem 5: A common denominator"
Introduction "For positive real numbers `a`, `b`, and `c`, prove that the sum of the three displayed reciprocals is at most the reciprocal of their product."

Puzzle {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    1 / (a^3 + b^3 + a*b*c) + 1 / (b^3 + c^3 + a*b*c) +
      1 / (c^3 + a^3 + a*b*c) ≤ 1 / (a*b*c) := by
  Hint (hidden := true) "Bound the sum of two cubes below using their product and their sum. Then try a common denominator containing `a + b + c`."
  have bound (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
      1 / (x^3 + y^3 + x*y*z) ≤ z / (x*y*z*(x+y+z)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hs : 0 ≤ z * (x+y) * (x-y)^2 := by positivity
    linarith only [hs]
  have h₁ := bound a b c ha hb hc
  have h₂ := bound b c a hb hc ha
  have h₃ := bound c a b hc ha hb
  have e₂ : b*c*a*(b+c+a) = a*b*c*(a+b+c) := by ring
  have e₃ : c*a*b*(c+a+b) = a*b*c*(a+b+c) := by ring
  have p₂ : b*c*a = a*b*c := by ring
  have p₃ : c*a*b = a*b*c := by ring
  rw [e₂, p₂] at h₂
  rw [e₃, p₃] at h₃
  have total : c / (a*b*c*(a+b+c)) + a / (a*b*c*(a+b+c)) +
      b / (a*b*c*(a+b+c)) = 1 / (a*b*c) := by
    field_simp <;> ring
  linarith only [h₁, h₂, h₃, total]

Conclusion "After the comparison, the three numerators add up to the factor `a + b + c`, which cancels."

NewTactic «have» apply positivity linarith rw ring field_simp
NewTheorem div_le_div_iff₀ Iff.mpr
