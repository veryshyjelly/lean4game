/-
Copyright (c) 2024 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InternLM-MATH LEAN Formalizer v0.1, Hongyu Ouyang
Adapted for Lean4Game: original instructions and a proof by splitting the coefficient of yz.
-/
import Game.Puzzle
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

World "SquaredGaps"
Level 1

Title "IMO 1984, Problem 1: A cubic on the simplex"
Introduction "Three nonnegative reals add up to one. Prove both the lower and the upper bound for the displayed cubic expression."

Puzzle (x y z : ℝ) (h₀ : 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z) (h₁ : x + y + z = 1) :
    0 ≤ x * y + y * z + z * x - 2 * x * y * z ∧
      x * y + y * z + z * x - 2 * x * y * z ≤ (7 : ℝ) / 27 := by
  Hint (hidden := true) "Use the sum constraint to write the expression as `x * (1 - x) + (1 - 2 * x) * (y * z)` for the upper bound."
  obtain ⟨hx, hy, hz⟩ := h₀
  constructor
  · have hxy : 0 ≤ x * y * (1 - z) := mul_nonneg (mul_nonneg hx hy) (by linarith)
    have hyz : 0 ≤ y * z * (1 - x) := mul_nonneg (mul_nonneg hy hz) (by linarith)
    have hzx : 0 ≤ z * x := mul_nonneg hz hx
    linarith only [hxy, hyz, hzx]
  · have hform : x * y + y * z + z * x - 2 * x * y * z =
        x * (1 - x) + (1 - 2 * x) * (y * z) := by
      linear_combination x * h₁
    rw [hform]
    by_cases h : 0 ≤ 1 - 2 * x
    · have hcap : y * z ≤ (1 - x)^2 / 4 := by
        have hsum : 1 - x = y + z := by linarith
        rw [hsum]
        nlinarith only [sq_nonneg (y - z)]
      have hmul := mul_le_mul_of_nonneg_left hcap h
      have hgap : 0 ≤ (x - 1 / 3)^2 * (x / 2 + 1 / 12) := by positivity
      linarith only [hmul, hgap]
    · have hmul : (1 - 2 * x) * (y * z) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg hy hz)
      nlinarith only [hmul, sq_nonneg (x - 1 / 2)]

Conclusion "A square bounds the product of the last two variables, and another square certifies the resulting cubic bound."

NewTactic obtain constructor «have» rw by_cases linear_combination linarith nlinarith positivity
NewTheorem mul_nonneg sq_nonneg mul_le_mul_of_nonneg_left mul_nonpos_of_nonpos_of_nonneg
