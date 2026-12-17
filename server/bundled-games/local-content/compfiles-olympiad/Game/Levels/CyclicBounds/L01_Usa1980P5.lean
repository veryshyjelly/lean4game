/-
Copyright (c) 2024 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Goedel-Prover-V2
Adapted for Lean4Game: original instructions and a local common-denominator proof.
-/
import Game.Puzzle
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

World "CyclicBounds"
Level 1

Title "USA 1980, Problem 5: Fractions on the unit interval"
Introduction "Let `x`, `y`, and `z` lie in the closed unit interval. Prove the displayed upper bound for the sum of the three cyclic fractions. Remember that all three variables can be zero."

Puzzle (x y z : ℝ) (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1) :
    x / (y + z + 1) + y / (z + x + 1) + z / (x + y + 1) ≤
      1 + (1 - x) * (1 - y) * (1 - z) := by
  Hint (hidden := true) "Can you bound the sum by one? Look for a common denominator using the upper bounds on the variables."
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  obtain ⟨hz0, hz1⟩ := hz
  have hp : 0 ≤ (1 - x) * (1 - y) * (1 - z) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hy1)) (sub_nonneg.mpr hz1)
  have hs : 0 ≤ x + y + z := by positivity
  by_cases hzero : 0 = x + y + z
  · have ex : x = 0 := by linarith
    have ey : y = 0 := by linarith
    have ez : z = 0 := by linarith
    rw [ex, ey, ez]
    norm_num
  · have hpos : 0 < x + y + z := lt_of_le_of_ne hs hzero
    have bx : x / (y + z + 1) ≤ x / (x + y + z) :=
      div_le_div_of_nonneg_left hx0 hpos (by linarith)
    have by' : y / (z + x + 1) ≤ y / (x + y + z) :=
      div_le_div_of_nonneg_left hy0 hpos (by linarith)
    have bz : z / (x + y + 1) ≤ z / (x + y + z) :=
      div_le_div_of_nonneg_left hz0 hpos (by linarith)
    have hone : x / (x + y + z) + y / (x + y + z) + z / (x + y + z) = 1 := by
      rw [← add_div, ← add_div, div_self hpos.ne']
    linarith only [bx, by', bz, hone, hp]

Conclusion "The sum is already at most one; the extra product in the original bound is nonnegative."

NewTactic obtain by_cases «have» rw norm_num linarith positivity exact
NewTheorem mul_nonneg sub_nonneg lt_of_le_of_ne div_le_div_of_nonneg_left add_div div_self ne_of_gt
