/-
Copyright (c) 2025 lean-tom. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-tom (with assistance from Gemini)
Adapted for Lean4Game: original instructions and a local calculation from Heron's identity.
-/
import Game.Levels.EqualityCases.L01_Imo2008P2b
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum

World "EqualityCases"
Level 2

Title "IMO 1961, Problem 2a: A bound from Heron's formula"
Introduction "The positive side lengths `a`, `b`, and `c` and the real number `T` satisfy the displayed form of Heron's formula. Prove that the sum of the squares of the sides is at least `4 * Real.sqrt 3 * T`. The Lean statement does not assume a sign for `T`."

Puzzle (a b c T : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h_area : 16 * T^2 = (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c)) :
    a^2 + b^2 + c^2 ≥ 4 * Real.sqrt 3 * T := by
  Hint (hidden := true) "Compare the squares of the two sides. After replacing the squared area using Heron's formula, look for squared differences between the squared side lengths."
  have h3 : 0 ≤ (3 : ℝ) := by norm_num
  have hright : (4 * Real.sqrt 3 * T)^2 = 3 * (16 * T^2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt h3]
    ring
  have hgap : (a^2 + b^2 + c^2)^2 - (4 * Real.sqrt 3 * T)^2 =
      2 * ((a^2 - b^2)^2 + (b^2 - c^2)^2 + (c^2 - a^2)^2) := by
    rw [hright, h_area]
    ring
  apply nonneg_le_nonneg_of_sq_le_sq
  · positivity
  · linarith only [hgap, sq_nonneg (a^2 - b^2), sq_nonneg (b^2 - c^2), sq_nonneg (c^2 - a^2)]

Conclusion "The squared gap is a sum of nonnegative terms. The sum of the squared sides is nonnegative, so the comparison of squares gives the claimed bound."

NewTactic norm_num
NewTheorem Real.sq_sqrt mul_pow nonneg_le_nonneg_of_sq_le_sq
