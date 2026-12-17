/-
Copyright (c) 2024 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zheng Yuan
Adapted for Lean4Game: original instructions and a proof using reciprocal variables.
-/
import Game.Levels.SquaredGaps.L02_Usa1975P2
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp

World "SquaredGaps"
Level 3

Title "IMO 1995, Problem 2: Reciprocal squares"
Introduction "Let three positive reals have product one. Show that the three displayed reciprocal terms sum to at least three halves."

Puzzle (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) :
    3 / 2 ≤ 1 / (a^3 * (b + c)) + 1 / (b^3 * (c + a)) + 1 / (c^3 * (a + b)) := by
  Hint (hidden := true) "Use the product constraint to express each summand using only reciprocals, then bound each fraction by completing a square."
  have bound (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
      (hxyz : x * y * z = 1) :
      1 / x - (1 / y + 1 / z) / 4 ≤ 1 / (x^3 * (y + z)) := by
    have hd : x * (y + z) = 1 / y + 1 / z := by
      field_simp
      linear_combination (y + z) * hxyz
    have he : 1 / (x^3 * (y + z)) = (1 / x)^2 / (1 / y + 1 / z) := by
      rw [← hd]
      field_simp <;> ring
    rw [he]
    apply (le_div_iff₀ (by positivity)).2
    nlinarith only [sq_nonneg (1 / x - (1 / y + 1 / z) / 2)]
  have ba := bound a b c ha hb hc habc
  have hbc : b * c * a = 1 := by linear_combination habc
  have hca : c * a * b = 1 := by linear_combination habc
  have bb := bound b c a hb hc ha hbc
  have bc := bound c a b hc ha hb hca
  have hp : (1 / a) * (1 / b) * (1 / c) = 1 := by
    field_simp
    linarith only [habc]
  have hw : (1 / 3 : ℝ) + 1 / 3 + 1 / 3 = 1 := by norm_num
  have ham := Real.geom_mean_le_arith_mean3_weighted (by positivity) (by positivity)
    (by positivity) (by positivity : 0 ≤ 1 / a) (by positivity : 0 ≤ 1 / b)
    (by positivity : 0 ≤ 1 / c) hw
  rw [← Real.mul_rpow (by positivity) (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity), hp, Real.one_rpow] at ham
  linarith only [ba, bb, bc, ham]

Conclusion "The termwise square bounds reduce the problem to the arithmetic–geometric mean inequality for the reciprocals."

NewTactic apply field_simp ring norm_num
NewTheorem le_div_iff₀ Real.geom_mean_le_arith_mean3_weighted Real.mul_rpow Real.one_rpow
