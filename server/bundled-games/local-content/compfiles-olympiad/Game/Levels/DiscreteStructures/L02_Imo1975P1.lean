/-
Copyright (c) 2022 Mantas Bakšys. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mantas Bakšys
Adapted for Lean4Game: original instructions and an explicit expansion for the squared distances.
-/
import Game.Puzzle
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

World "DiscreteStructures"
Level 2

Title "IMO 1975, Problem 1: Pairing two sorted sequences"
Introduction "Two real sequences are nonincreasing on the indices from one to `n`. Permute the entries of the second sequence within that interval. Prove that the sum of squared distances between paired entries cannot decrease."

Puzzle (n : ℕ) (σ : Equiv.Perm ℕ) (x y : ℕ → ℝ)
    (hx : AntitoneOn x (Finset.Icc 1 n)) (hy : AntitoneOn y (Finset.Icc 1 n))
    (hσ : {i | σ i ≠ i} ⊆ Finset.Icc 1 n) :
    ∑ i ∈ Finset.Icc 1 n, (x i - y i) ^ 2 ≤
      ∑ i ∈ Finset.Icc 1 n, (x i - y (σ i)) ^ 2 := by
  Hint (hidden := true) "Expand each square. The permutation leaves the sum of squares of the second sequence unchanged, so focus on the sum of pairwise products."
  have expand (z : ℕ → ℝ) :
      (∑ i ∈ Finset.Icc 1 n, (x i - z i) ^ 2) =
        (∑ i ∈ Finset.Icc 1 n, x i ^ 2) +
        (∑ i ∈ Finset.Icc 1 n, z i ^ 2) -
        2 * (∑ i ∈ Finset.Icc 1 n, x i * z i) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum]
    ring
  have squares :
      (∑ i ∈ Finset.Icc 1 n, y (σ i) ^ 2) = ∑ i ∈ Finset.Icc 1 n, y i ^ 2 :=
    Equiv.Perm.sum_comp σ (Finset.Icc 1 n) (fun i => y i ^ 2) hσ
  have products :
      (∑ i ∈ Finset.Icc 1 n, x i * y (σ i)) ≤ ∑ i ∈ Finset.Icc 1 n, x i * y i :=
    (AntitoneOn.monovaryOn hx hy).sum_mul_comp_perm_le_sum_mul hσ
  rw [expand y, expand (fun i => y (σ i)), squares]
  linarith only [products]

Conclusion "The two sums of individual squares match. The rearrangement inequality gives the largest sum of products for the sorted pairing, which gives the smallest sum of squared distances."

NewTactic «have» simp ring rw linarith
NewTheorem sub_sq Finset.sum_add_distrib Finset.sum_sub_distrib mul_assoc Finset.mul_sum
  Equiv.Perm.sum_comp AntitoneOn.monovaryOn MonovaryOn.sum_mul_comp_perm_le_sum_mul
