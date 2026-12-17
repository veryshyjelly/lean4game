/-
Copyright (c) 2025 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ansar Azharov
Adapted for Lean4Game: original instructions and a direct comparison of the two extreme entries.
-/
import Game.Puzzle
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith

World "DivisorCounting"
Level 1

Title "EGMO 2023, Problem 1: Order on a circle"
Introduction "Arrange positive real numbers around a circle. At each index define a second number by dividing the sum of its two neighbors by the number at that index. If the two families give the same ordering for every pair of indices, prove that all the original numbers are equal."

Puzzle (n : ℕ) [NeZero n] (hn : 3 ≤ n) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (b : Fin n → ℝ) (hb : ∀ i, b i = (a (i - 1) + a (i + 1)) / a i)
    (h : ∀ i j, a i ≤ a j ↔ b i ≤ b j) : ∀ i j, a i = a j := by
  Hint (hidden := true) "Choose an index of a minimum and an index of a maximum for the original numbers. Compare the two associated ratios with two."
  obtain ⟨m, least⟩ := Finite.exists_min a
  obtain ⟨M, greatest⟩ := Finite.exists_max a
  have high : 2 ≤ b m := by
    rw [hb m, le_div_iff₀ (ha m)]
    linarith only [least (m - 1), least (m + 1)]
  have low : b M ≤ 2 := by
    rw [hb M, div_le_iff₀ (ha M)]
    linarith only [greatest (M - 1), greatest (M + 1)]
  have reverse : a M ≤ a m := (h M m).mpr (le_trans low high)
  intro i j
  exact le_antisymm (le_trans (greatest i) (le_trans reverse (least j)))
    (le_trans (greatest j) (le_trans reverse (least i)))

Conclusion "The ratio at a maximum is at most the ratio at a minimum. The shared ordering makes the maximum no larger than the minimum."

NewTactic obtain «have» rw linarith intro exact
NewTheorem Finite.exists_min Finite.exists_max le_div_iff₀ div_le_iff₀ le_trans le_antisymm
