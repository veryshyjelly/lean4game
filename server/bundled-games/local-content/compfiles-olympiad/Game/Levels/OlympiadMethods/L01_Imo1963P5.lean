/-
Copyright (c) 2024 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hongyu Ouyang
Adapted for Lean4Game: original instructions and a proof using a different sine multiplier.
-/
import Game.Puzzle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Real

World "OlympiadMethods"
Level 1

Title "IMO 1963, Problem 5: Three heptagon angles"
Introduction "For the angle `π / 7`, subtract the cosine of twice the angle from the cosine of the angle and add the cosine of three times the angle. Prove that the result is one half."

Puzzle : Real.cos (π / 7) - Real.cos (2 * π / 7) + Real.cos (3 * π / 7) = 1 / 2 := by
  Hint (hidden := true) "Multiply by twice the sine of three times the angle. The sine addition and subtraction formulas turn each product into two sine terms."
  let a : ℝ := π / 7
  change Real.cos a - Real.cos (2 * π / 7) + Real.cos (3 * π / 7) = 1 / 2
  have h2 : 2 * π / 7 = 2 * a := by dsimp [a]; ring
  have h3 : 3 * π / 7 = 3 * a := by dsimp [a]; ring
  rw [h2, h3]
  have hpos : 0 < Real.sin (3 * a) := by
    apply Real.sin_pos_of_pos_of_lt_pi <;> dsimp [a] <;> linarith only [Real.pi_pos]
  have hn : 2 * Real.sin (3 * a) ≠ 0 := by linarith only [hpos]
  have expand (b : ℝ) : 2 * Real.sin (3 * a) * Real.cos b =
      Real.sin (3 * a + b) + Real.sin (3 * a - b) := by
    rw [Real.sin_add, Real.sin_sub]
    ring
  have reflect (b : ℝ) : Real.sin (π - b) = Real.sin b := Real.sin_pi_sub b
  have h4Angle : 4 * a = π - 3 * a := by dsimp [a]; ring
  have h5Angle : 5 * a = π - 2 * a := by dsimp [a]; ring
  have h6Angle : 6 * a = π - a := by dsimp [a]; ring
  have h4 : Real.sin (4 * a) = Real.sin (3 * a) := by rw [h4Angle, reflect]
  have h5 : Real.sin (5 * a) = Real.sin (2 * a) := by rw [h5Angle, reflect]
  have h6 : Real.sin (6 * a) = Real.sin a := by rw [h6Angle, reflect]
  apply (mul_right_inj' hn).mp
  rw [mul_add, mul_sub, expand a, expand (2 * a), expand (3 * a)]
  have h31 : 3 * a + a = 4 * a := by ring
  have h32 : 3 * a - a = 2 * a := by ring
  have h35 : 3 * a + 2 * a = 5 * a := by ring
  have h33 : 3 * a - 2 * a = a := by ring
  have h36 : 3 * a + 3 * a = 6 * a := by ring
  rw [h31, h32, h35, h33, h36, sub_self, Real.sin_zero, h4, h5, h6]
  ring

Conclusion "Supplementary angles have the same sine. The terms at two and five times the angle cancel, as do the terms at one and six times the angle."

NewTactic «let» change «have» dsimp ring rw apply linarith
NewTheorem Real.sin_pos_of_pos_of_lt_pi Real.pi_pos Real.sin_add Real.sin_sub Real.sin_pi_sub
  mul_right_inj' mul_add mul_sub sub_self Real.sin_zero
