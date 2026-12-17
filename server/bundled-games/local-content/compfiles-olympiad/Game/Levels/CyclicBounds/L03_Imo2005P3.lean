/-
Copyright (c) 2021 Manuel Candales. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manuel Candales
Adapted for Lean4Game: original instructions and a cross-multiplied proof using Boreico's bound.
-/
import Game.Levels.CyclicBounds.L02_Usa2003P5

World "CyclicBounds"
Level 3

Title "IMO 2005, Problem 3: Fifth powers and squares"
Introduction "Assume `x`, `y`, and `z` are positive and their product is at least one. Prove that the displayed sum of three fractions is nonnegative. The individual fractions need not be nonnegative."

Puzzle (x y z : ℝ) (hx : x > 0) (hy : y > 0) (hz : z > 0) (h : x * y * z ≥ 1) :
    (x ^ 5 - x ^ 2) / (x ^ 5 + y ^ 2 + z ^ 2) + (y ^ 5 - y ^ 2) / (y ^ 5 + z ^ 2 + x ^ 2) +
      (z ^ 5 - z ^ 2) / (z ^ 5 + x ^ 2 + y ^ 2) ≥ 0 := by
  Hint (hidden := true) "Try bounding each fraction below by one with denominator equal to the sum of the three squares. Use the product hypothesis after clearing denominators."
  have bound (u v w : ℝ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
      (hp : 1 ≤ u * v * w) :
      (u ^ 2 - v * w) / (u ^ 2 + v ^ 2 + w ^ 2) ≤
        (u ^ 5 - u ^ 2) / (u ^ 5 + v ^ 2 + w ^ 2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    apply le_of_mul_le_mul_left _ hu
    have hs : 0 ≤ (u ^ 3 - 1) ^ 2 * (v ^ 2 + w ^ 2) := by positivity
    have ht : 0 ≤ (u * v * w - 1) * (u ^ 5 + v ^ 2 + w ^ 2) :=
      mul_nonneg (sub_nonneg.mpr hp) (by positivity)
    nlinarith only [hs, ht]
  have bx := bound x y z hx hy hz h
  have by' := bound y z x hy hz hx (by nlinarith only [h])
  have bz := bound z x y hz hx hy (by nlinarith only [h])
  have es : y ^ 2 + z ^ 2 + x ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by ring
  have et : z ^ 2 + x ^ 2 + y ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by ring
  rw [es] at by'
  rw [et] at bz
  have hsum : 0 ≤ (x ^ 2 - y * z) / (x ^ 2 + y ^ 2 + z ^ 2) +
      (y ^ 2 - z * x) / (x ^ 2 + y ^ 2 + z ^ 2) + (z ^ 2 - x * y) / (x ^ 2 + y ^ 2 + z ^ 2) := by
    rw [← add_div, ← add_div]
    apply div_nonneg _ (by positivity)
    nlinarith only [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
  linarith only [bx, by', bz, hsum]

Conclusion "Once the lower bounds share a denominator, their sum is nonnegative by the sum of squared pairwise differences."

NewTactic nlinarith
NewTheorem le_of_mul_le_mul_left div_nonneg sq_nonneg
