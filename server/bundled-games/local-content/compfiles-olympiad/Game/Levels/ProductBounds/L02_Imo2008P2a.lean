/-
Copyright (c) 2021 Manuel Candales. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manuel Candales
Adapted for Lean4Game with original instructions and a square identity for the inequality part.
-/
import Game.Levels.ProductBounds.L01_Usa1997P5

World "ProductBounds"
Level 2

Title "IMO 2008, Problem 2a: A square in disguise"
Introduction "Three real numbers have product one, and none of them equals one. Prove the stated lower bound for the sum of the three squared ratios. This level covers the inequality part of the problem."

Puzzle (x y z : ℝ) (h : x*y*z = 1) (hx : x ≠ 1) (hy : y ≠ 1) (hz : z ≠ 1) :
    1 ≤ x^2 / (x-1)^2 + y^2 / (y-1)^2 + z^2 / (z-1)^2 := by
  Hint (hidden := true) "Rewrite the terms as squares of ratios. The product condition gives a relation between the pairwise products of those ratios and their sum."
  have hx₀ : x-1 ≠ 0 := sub_ne_zero.mpr hx
  have hy₀ : y-1 ≠ 0 := sub_ne_zero.mpr hy
  have hz₀ : z-1 ≠ 0 := sub_ne_zero.mpr hz
  have e : x/(x-1) * (y/(y-1)) + y/(y-1) * (z/(z-1)) + z/(z-1) * (x/(x-1)) =
      x/(x-1) + y/(y-1) + z/(z-1) - 1 := by
    field_simp
    linarith only [h]
  rw [← div_pow, ← div_pow, ← div_pow]
  linarith only [e, sq_nonneg (x/(x-1) + y/(y-1) + z/(z-1) - 1)]

Conclusion "The product constraint makes the difference between the two sides a perfect square."

NewTheorem sub_ne_zero div_pow sq_nonneg
