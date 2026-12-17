/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kimi K3
Adapted for Lean4Game: original instructions and a local recurrence for the full powerset.
-/
import Game.Puzzle
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

World "OlympiadConstructions"
Level 1

Title "USA 1991, Problem 2: The sum of subset ratios"
Introduction "For each nonempty subset of the integers from 1 through `n`, divide the sum of its elements by their product. Prove the stated formula for the sum of all these ratios. The statement includes `n = 0` and uses rational arithmetic."

Puzzle (n : ℕ) :
    ∑ S ∈ (Finset.Icc 1 n).powerset.erase ∅, (∑ i ∈ S, (i : ℚ)) / (∏ i ∈ S, (i : ℚ)) =
      (n : ℚ)^2 + 2 * n - (n + 1) * ∑ i ∈ Finset.Icc 1 n, (1 : ℚ) / i := by
  Hint (hidden := true) "Separate the subsets according to whether they contain the largest element. The extra reciprocal products can be combined by expanding one product of sums."
  let value (S : Finset ℕ) := (∑ i ∈ S, (i : ℚ)) / (∏ i ∈ S, (i : ℚ))
  let harmonic (k : ℕ) := ∑ i ∈ Finset.Icc 1 k, (1 : ℚ) / i
  have interval (k : ℕ) : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have outside (k : ℕ) : k + 1 ∉ Finset.Icc 1 k := by
    intro hk
    have hl := (Finset.mem_Icc.mp hk).2
    omega
  have telescope (k : ℕ) :
      ∏ i ∈ Finset.Icc 1 k, (1 + (i : ℚ)⁻¹) = (k : ℚ) + 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : (k : ℚ) + 1 ≠ 0 := by positivity
      rw [interval k, Finset.prod_insert (outside k), ih]
      simp only [Nat.cast_add, Nat.cast_succ, Nat.cast_one]
      field_simp [hk] <;> ring
  have reciprocals (k : ℕ) :
      (∑ T ∈ (Finset.Icc 1 k).powerset, (∏ i ∈ T, (i : ℚ))⁻¹) = (k : ℚ) + 1 := by
    calc
      _ = ∑ T ∈ (Finset.Icc 1 k).powerset, ∏ i ∈ T, (i : ℚ)⁻¹ := by
        apply Finset.sum_congr rfl
        intro T _
        rw [Finset.prod_inv_distrib]
      _ = (k : ℚ) + 1 := by rw [← Finset.prod_one_add, telescope]
  have inserted (k : ℕ) (T : Finset ℕ) (hT : T ⊆ Finset.Icc 1 k) :
      value (insert (k + 1) T) = ((k : ℚ) + 1)⁻¹ * value T + (∏ i ∈ T, (i : ℚ))⁻¹ := by
    have hOut : k + 1 ∉ T := fun h => outside k (hT h)
    have hp : 0 < ∏ i ∈ T, (i : ℚ) := by
      apply Finset.prod_pos
      intro i hi
      have hiPos : 0 < i := (Finset.mem_Icc.mp (hT hi)).1
      exact_mod_cast hiPos
    have hden := ne_of_gt hp
    have hk : (k : ℚ) + 1 ≠ 0 := by positivity
    dsimp [value]
    rw [Finset.sum_insert hOut, Finset.prod_insert hOut]
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp [hden, hk] <;> ring
  have step (k : ℕ) :
      (∑ S ∈ (Finset.Icc 1 (k + 1)).powerset, value S) =
        (∑ S ∈ (Finset.Icc 1 k).powerset, value S) +
          (((k : ℚ) + 1)⁻¹ * (∑ S ∈ (Finset.Icc 1 k).powerset, value S) + ((k : ℚ) + 1)) := by
    have hfun : ∀ T ∈ (Finset.Icc 1 k).powerset,
        value (insert (k + 1) T) = ((k : ℚ) + 1)⁻¹ * value T + (∏ i ∈ T, (i : ℚ))⁻¹ := by
      intro T hT
      exact inserted k T (Finset.mem_powerset.mp hT)
    rw [interval k, Finset.sum_powerset_insert (outside k), Finset.sum_congr rfl hfun,
      Finset.sum_add_distrib, ← Finset.mul_sum, reciprocals]
  have harmonicStep (k : ℕ) : harmonic (k + 1) = harmonic k + 1 / ((k : ℚ) + 1) := by
    dsimp [harmonic]
    rw [interval k, Finset.sum_insert (outside k)]
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  have full (k : ℕ) :
      (∑ S ∈ (Finset.Icc 1 k).powerset, value S) =
        (k : ℚ)^2 + 2 * k - ((k : ℚ) + 1) * harmonic k := by
    induction k with
    | zero => simp [value, harmonic]
    | succ k ih =>
      have hk : (k : ℚ) + 1 ≠ 0 := by positivity
      rw [step k, ih, harmonicStep k]
      simp only [Nat.cast_succ, Nat.cast_add, Nat.cast_one]
      field_simp [hk] <;> ring
  change (∑ S ∈ (Finset.Icc 1 n).powerset.erase ∅, value S) =
    (n : ℚ)^2 + 2 * n - ((n : ℚ) + 1) * harmonic n
  have hErase : (∑ S ∈ (Finset.Icc 1 n).powerset.erase ∅, value S) =
      ∑ S ∈ (Finset.Icc 1 n).powerset, value S := by
    refine Finset.sum_erase _ ?_
    simp [value]
  rw [hErase]
  exact full n

Conclusion "Adjoining a new largest element gives a recurrence for the subset ratios. The reciprocal-product sum telescopes, and the harmonic part of the formula changes by exactly one term."

NewTactic «let» «have» ext simp omega intro induction positivity rw field_simp ring «calc» apply
  exact_mod_cast dsimp exact change refine rfl
NewTheorem Finset.mem_Icc Finset.mem_insert Finset.prod_insert Nat.cast_add Nat.cast_succ Nat.cast_one
  Finset.sum_congr Finset.prod_inv_distrib Finset.prod_one_add Finset.prod_pos ne_of_gt
  Finset.sum_insert Finset.mem_powerset Finset.sum_powerset_insert Finset.sum_add_distrib
  Finset.mul_sum Finset.sum_erase
