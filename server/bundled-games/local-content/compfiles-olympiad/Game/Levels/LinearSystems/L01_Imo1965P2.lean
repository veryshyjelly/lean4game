/-
Copyright (c) 2024 David Renshaw. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Renshaw
Adapted for Lean4Game: original instructions and a direct maximal-coordinate proof.
-/
import Game.Puzzle
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

World "LinearSystems"
Level 1

Title "IMO 1965, Problem 2: A homogeneous system"
Introduction "Consider three homogeneous equations in three real unknowns. Each diagonal coefficient is positive, every off-diagonal coefficient is negative, and every row has a positive sum. Show that all three unknowns are zero. The index type `Fin 3` labels the rows and columns."

Puzzle (x : Fin 3 → ℝ) (a : Fin 3 → Fin 3 → ℝ)
    (heqs : ∀ i, ∑ j : Fin 3, (a i j * x j) = 0)
    (hab : ∀ i j, if i = j then 0 < a i j else a i j < 0)
    (hc : ∀ i, 0 < ∑ j : Fin 3, a i j) : ∀ i, x i = 0 := by
  Hint (hidden := true) "Pick a coordinate of greatest absolute value. Multiply the corresponding equation by that coordinate, and compare each term with the same coefficient times its square."
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j : Fin 3 => |x j|) Finset.univ_nonempty
  have hmax (j : Fin 3) : |x j| ≤ |x i| := hi j (Finset.mem_univ j)
  have hterm (j : Fin 3) : a i j * (x i)^2 ≤ (a i j * x j) * x i := by
    by_cases h : i = j
    · subst j
      rw [pow_two, ← mul_assoc]
    · have hn : a i j < 0 := by simpa only [if_neg h] using hab i j
      have hprod : x j * x i ≤ (x i)^2 := by
        calc
          x j * x i ≤ |x j * x i| := le_abs_self _
          _ = |x j| * |x i| := abs_mul _ _
          _ ≤ |x i| * |x i| := mul_le_mul_of_nonneg_right (hmax j) (abs_nonneg _)
          _ = (x i)^2 := by rw [abs_mul_abs_self, pow_two]
      have hm := mul_le_mul_of_nonpos_left hprod hn.le
      linarith only [hm]
  have hs := Finset.sum_le_sum (fun j _ => hterm j : ∀ j ∈ Finset.univ, _)
  rw [← Finset.sum_mul, ← Finset.sum_mul, heqs i] at hs
  simp at hs
  have hz : x i = 0 := by
    by_contra hn
    have hp := mul_pos (hc i) (sq_pos_of_ne_zero hn)
    linarith only [hs, hp]
  intro j
  have hj := hmax j
  rw [hz, abs_zero] at hj
  exact abs_eq_zero.mp (le_antisymm hj (abs_nonneg _))

Conclusion "If the largest coordinate in absolute value were nonzero, the corresponding row sum times its square would be positive. The equation bounds that same product above by zero."

NewTactic obtain «have» by_cases subst simp simpa «calc» linarith rw by_contra intro exact
NewTheorem Finset.exists_max_image Finset.univ_nonempty Finset.mem_univ le_abs_self abs_mul
  mul_le_mul_of_nonneg_right abs_nonneg abs_mul_abs_self mul_le_mul_of_nonpos_left
  Finset.sum_le_sum Finset.sum_mul mul_pos sq_pos_of_ne_zero abs_zero abs_eq_zero le_antisymm
  if_neg pow_two mul_assoc
