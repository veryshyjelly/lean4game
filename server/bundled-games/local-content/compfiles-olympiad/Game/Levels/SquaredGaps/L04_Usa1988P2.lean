/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kimi K3
Adapted for Lean4Game: original instructions and direct coefficient comparison.
-/
import Game.Levels.SquaredGaps.L03_Imo1995P2
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

open Polynomial

World "SquaredGaps"
Level 4
Title "USA 1988, Problem 2: The spread of three roots"

Introduction "The given factorization identifies `r ≥ s ≥ t` as the roots of a monic cubic. Prove that `a ^ 2 - 3 * b` is nonnegative and its square root does not exceed the distance from the smallest root to the largest."

Puzzle (a b c r s t : ℝ) (hrs : s ≤ r) (hst : t ≤ s)
    (hroots : (X - C r) * (X - C s) * (X - C t)
      = X ^ 3 + C a * X ^ 2 + C b * X + C c) :
    0 ≤ a ^ 2 - 3 * b ∧ Real.sqrt (a ^ 2 - 3 * b) ≤ r - t := by
  Hint (hidden := true) "Compare the coefficients of degrees one and two. After substituting them, express the two differences using the gaps between roots."
  have expanded : (X - C r) * (X - C s) * (X - C t) =
      X ^ 3 + C (-(r + s + t)) * X ^ 2 + C (r*s + s*t + t*r) * X + C (-(r*s*t)) := by
    simp only [map_neg, map_add, map_mul]
    ring
  rw [expanded] at hroots
  have h₂ := congrArg (fun p : ℝ[X] => p.coeff 2) hroots
  have h₁ := congrArg (fun p : ℝ[X] => p.coeff 1) hroots
  norm_num only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C, reduceIte, mul_zero, mul_one, zero_add, add_zero] at h₂ h₁
  have hval : a ^ 2 - 3 * b = r ^ 2 + s ^ 2 + t ^ 2 - (r*s + s*t + t*r) := by
    rw [← h₂, ← h₁]
    ring
  constructor
  · rw [hval]
    nlinarith only [sq_nonneg (r - s), sq_nonneg (s - t), sq_nonneg (r - t)]
  · have spread : 0 ≤ r - t := by linarith
    apply (Real.sqrt_le_left spread).2
    rw [hval]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hrs) (sub_nonneg.mpr hst)]

Conclusion "The lower bound is a sum of squared gaps. The upper bound follows because the product of the two successive gaps is nonnegative."

NewTactic «have» simp ring rw norm_num constructor nlinarith linarith apply
NewTheorem map_neg map_add map_mul congrArg Polynomial.coeff_add Polynomial.coeff_C_mul
  Polynomial.coeff_X_pow Polynomial.coeff_X Polynomial.coeff_C reduceIte MulZeroClass.mul_zero
  mul_one zero_add add_zero
  sq_nonneg Real.sqrt_le_left mul_nonneg sub_nonneg
