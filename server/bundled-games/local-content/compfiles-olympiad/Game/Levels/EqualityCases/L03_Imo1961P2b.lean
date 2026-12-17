/-
Copyright (c) 2025 lean-tom. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-tom (with assistance from Gemini)
Adapted for Lean4Game: original instructions and a local proof in both directions.
-/
import Game.Levels.EqualityCases.L02_Imo1961P2a

World "EqualityCases"
Level 3

Title "IMO 1961, Problem 2b: When the area bound is sharp"
Introduction "Now assume the area `T` is positive. Under the same Heron identity, prove that the bound is attained exactly when the three sides are equal. Show both directions."

Puzzle (a b c T : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hT : 0 < T)
    (h_area : 16 * T^2 = (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c)) :
    a^2 + b^2 + c^2 = 4 * Real.sqrt 3 * T ↔ a = b ∧ b = c := by
  Hint (hidden := true) "Reuse the idea of comparing squares. An equality makes the sum of squared differences zero. Conversely, if the sides agree, why is it safe to pass from equal squares to equal values?"
  have h3 : 0 ≤ (3 : ℝ) := by norm_num
  have hright : (4 * Real.sqrt 3 * T)^2 = 3 * (16 * T^2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt h3]
    ring
  have hgap : (a^2 + b^2 + c^2)^2 - (4 * Real.sqrt 3 * T)^2 =
      2 * ((a^2 - b^2)^2 + (b^2 - c^2)^2 + (c^2 - a^2)^2) := by
    rw [hright, h_area]
    ring
  constructor
  · intro he
    rw [he, sub_self] at hgap
    have hab : (a^2 - b^2)^2 = 0 := by
      linarith only [hgap, sq_nonneg (a^2 - b^2), sq_nonneg (b^2 - c^2), sq_nonneg (c^2 - a^2)]
    have hbc : (b^2 - c^2)^2 = 0 := by
      linarith only [hgap, sq_nonneg (a^2 - b^2), sq_nonneg (b^2 - c^2), sq_nonneg (c^2 - a^2)]
    exact ⟨(sq_eq_sq₀ (le_of_lt ha) (le_of_lt hb)).1 (sub_eq_zero.mp (sq_eq_zero_iff.mp hab)),
      (sq_eq_sq₀ (le_of_lt hb) (le_of_lt hc)).1 (sub_eq_zero.mp (sq_eq_zero_iff.mp hbc))⟩
  · rintro ⟨hab, hbc⟩
    rw [hab, hbc] at hgap ⊢
    have hzero : 2 * ((c^2 - c^2)^2 + (c^2 - c^2)^2 + (c^2 - c^2)^2) = 0 := by ring
    rw [hzero] at hgap
    apply (sq_eq_sq₀ (by positivity) (by positivity)).1
    exact sub_eq_zero.mp hgap

Conclusion "A sum of real squares vanishes only when each square vanishes. Positivity rules out the opposite-sign alternatives when recovering the original equalities."

NewTactic constructor rintro
NewTheorem sub_self sq_eq_sq₀ sq_eq_zero_iff sub_eq_zero le_of_lt
