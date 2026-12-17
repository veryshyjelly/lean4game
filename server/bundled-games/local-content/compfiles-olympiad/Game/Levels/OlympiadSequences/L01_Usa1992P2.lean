/-
Copyright (c) 2024 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hongyu Ouyang
Adapted for Lean4Game: original instructions and a telescoping proof with explicit cosine positivity.
-/
import Game.Puzzle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators Real

World "OlympiadSequences"
Level 1

Title "USA 1992, Problem 2: A telescoping trigonometric sum"
Introduction "Multiply each pair of consecutive cosine reciprocals from zero through eighty-nine degrees, then add the products. Prove the stated closed form. Lean uses radians, so each step is `π / 180`."

Puzzle :
    (∑ i ∈ Finset.range 89, 1 / Real.cos ((i : ℝ) * π / 180) /
      Real.cos (((i : ℝ) + 1) * π / 180)) =
      Real.cos (π / 180) / Real.sin (π / 180) ^ 2 := by
  Hint (hidden := true) "Multiply by the sine of one degree and use sine subtraction to express each summand as a difference of two consecutive ratios."
  let a : ℝ := π / 180
  let angle (x : ℝ) := x * π / 180
  let ratio (x : ℝ) := Real.sin x / Real.cos x
  have hsin : 0 < Real.sin a := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · dsimp [a]
      linarith only [Real.pi_pos]
    · dsimp [a]
      linarith only [Real.pi_pos]
  have cosPositive (x : ℝ) (hx : 0 ≤ x) (hx' : x < 90) :
      0 < Real.cos (angle x) := by
    apply Real.cos_pos_of_mem_Ioo
    dsimp [angle]
    constructor
    · have hp := mul_nonneg hx (le_of_lt Real.pi_pos)
      linarith only [hp, Real.pi_pos]
    · have hp := mul_lt_mul_of_pos_right hx' Real.pi_pos
      linarith only [hp]
  have term (i : ℕ) (hi : i ∈ Finset.range 89) :
      Real.sin a * (1 / Real.cos (angle (i : ℝ)) / Real.cos (angle ((i : ℝ) + 1))) =
        ratio (angle ((i + 1 : ℕ) : ℝ)) - ratio (angle (i : ℝ)) := by
    have hiBound : (i : ℝ) < 89 := by exact_mod_cast Finset.mem_range.mp hi
    have hic0 : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
    have hci := ne_of_gt (cosPositive (i : ℝ) hic0 (by linarith only [hiBound]))
    have hci' := ne_of_gt (cosPositive ((i : ℝ) + 1) (by linarith only [hic0])
      (by linarith only [hiBound]))
    have hAngle : angle ((i : ℝ) + 1) - angle (i : ℝ) = a := by dsimp [angle, a]; ring
    have hdiff := Real.sin_sub (angle ((i : ℝ) + 1)) (angle (i : ℝ))
    rw [hAngle] at hdiff
    rw [hdiff]
    dsimp [ratio]
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp [hci, hci'] <;> ring
  have hsum :
      Real.sin a * (∑ i ∈ Finset.range 89, 1 / Real.cos (angle (i : ℝ)) /
        Real.cos (angle ((i : ℝ) + 1))) = ratio (angle 89) - ratio (angle 0) := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ i ∈ Finset.range 89, (ratio (angle ((i + 1 : ℕ) : ℝ)) - ratio (angle (i : ℝ))) :=
        Finset.sum_congr rfl term
      _ = ratio (angle 89) - ratio (angle 0) :=
        Finset.sum_range_sub (fun i : ℕ => ratio (angle (i : ℝ))) 89
  have hzero : ratio (angle 0) = 0 := by simp [ratio, angle]
  have hlast : angle 89 = π / 2 - a := by dsimp [angle, a]; ring
  have hratio : ratio (angle 89) = Real.cos a / Real.sin a := by
    dsimp [ratio]
    rw [hlast, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  change (∑ i ∈ Finset.range 89, 1 / Real.cos (angle (i : ℝ)) /
    Real.cos (angle ((i : ℝ) + 1))) = Real.cos a / Real.sin a ^ 2
  have hne := ne_of_gt hsin
  apply (mul_right_inj' hne).mp
  rw [hsum, hratio, hzero, sub_zero]
  field_simp [hne] <;> ring

Conclusion "The differences cancel throughout the sum. The only nonzero endpoint is the ratio at eighty-nine degrees, which becomes the cotangent of one degree."

NewTactic «let» «have» apply dsimp linarith constructor exact_mod_cast «calc» rw simp field_simp
  ring change rfl
NewTheorem Real.sin_pos_of_pos_of_lt_pi Real.pi_pos Real.cos_pos_of_mem_Ioo mul_nonneg
  le_of_lt mul_lt_mul_of_pos_right Finset.mem_range Nat.cast_nonneg ne_of_gt Real.sin_sub
  Nat.cast_add Nat.cast_one Finset.mul_sum Finset.sum_congr Finset.sum_range_sub
  Real.sin_pi_div_two_sub Real.cos_pi_div_two_sub mul_right_inj' sub_zero
