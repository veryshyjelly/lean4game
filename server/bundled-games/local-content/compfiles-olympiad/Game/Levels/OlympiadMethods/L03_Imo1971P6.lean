/-
Copyright (c) 2026 lean-tom. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-tom (with assistance from Gemini)
Adapted for Lean4Game: original instructions and a proof using separate row and column minima.
-/
import Game.Puzzle
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

open scoped BigOperators
open Matrix

World "OlympiadMethods"
Level 3

Title "IMO 1971, Problem 6: A matrix with constrained zeros"
Introduction "Fill a nonempty square matrix of size `n` with natural numbers. At each zero entry the sum of its row total and its column total is at least `n`. Prove that twice the sum of all entries is at least `n ^ 2`."

Puzzle {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (n_pos : 0 < n)
    (h_cond : ∀ i j, A i j = 0 → n ≤ (∑ k, A i k) + (∑ k, A k j)) :
    n ^ 2 ≤ 2 * ∑ i, ∑ j, A i j := by
  Hint (hidden := true) "Find the smallest total among all rows and columns. If it is small, that row or column has many zero entries."
  have estimate (B : Matrix (Fin n) (Fin n) ℕ)
      (hB : ∀ i j, B i j = 0 → n ≤ (∑ k, B i k) + (∑ k, B k j))
      (i : Fin n)
      (hrow : ∀ j, (∑ k, B i k) ≤ ∑ k, B j k)
      (hcol : ∀ j, (∑ k, B i k) ≤ ∑ k, B k j) :
      n ^ 2 ≤ 2 * ∑ i, ∑ j, B i j := by
    let x := ∑ j, B i j
    by_cases hx : n ≤ 2 * x
    · have hsum : n * x ≤ ∑ j, ∑ k, B j k := by
        simpa [Finset.sum_const, nsmul_eq_mul] using
          (Finset.sum_le_sum (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) => hrow j))
      calc
        n ^ 2 = n * n := pow_two _
        _ ≤ n * (2 * x) := Nat.mul_le_mul_left n hx
        _ = 2 * (n * x) := by ring
        _ ≤ 2 * ∑ j, ∑ k, B j k := Nat.mul_le_mul_left 2 hsum
    · let S := Finset.univ.filter (fun j => B i j ≠ 0)
      have hsupp : S.card ≤ x := by
        calc
          S.card = ∑ j ∈ S, (1 : ℕ) := by simp
          _ ≤ ∑ j ∈ S, B i j := by
            apply Finset.sum_le_sum
            intro j hj
            exact Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp hj).2
          _ ≤ x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            (fun _ _ _ => Nat.zero_le _)
      have hsub : S.card ≤ n := by
        simpa only [Finset.card_univ, Fintype.card_fin] using
          Finset.card_le_card (Finset.subset_univ S)
      have hfirst : S.card * x ≤ ∑ j ∈ S, ∑ k, B k j := by
        simpa [Finset.sum_const, nsmul_eq_mul] using
          (Finset.sum_le_sum (s := S) (fun j _ => hcol j))
      have hzero (j : Fin n) (hj : j ∈ Sᶜ) : n - x ≤ ∑ k, B k j := by
        have hb : B i j = 0 := by simpa [S] using hj
        have hh := hB i j hb
        change n ≤ x + ∑ k, B k j at hh
        omega
      have hsecond : (n - S.card) * (n - x) ≤ ∑ j ∈ Sᶜ, ∑ k, B k j := by
        simpa [Finset.sum_const, nsmul_eq_mul, Finset.card_compl, Fintype.card_fin] using
          Finset.sum_le_sum hzero
      have hsum := add_le_add hfirst hsecond
      rw [Finset.sum_add_sum_compl S, Finset.sum_comm] at hsum
      have hx' : x ≤ n := by omega
      zify [hsub, hx'] at hsum hsupp hx ⊢
      have hgap : 0 ≤ ((n : ℤ) - 2 * x) * ((x : ℤ) - (S.card : ℤ)) := by
        exact mul_nonneg (by omega) (by omega)
      have hsquare := sq_nonneg ((n : ℤ) - 2 * x)
      nlinarith only [hsum, hgap, hsquare]
  have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, n_pos⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun i => ∑ j, A i j) hnonempty
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ (fun j => ∑ i, A i j) hnonempty
  rcases le_total (∑ k, A i k) (∑ k, A k j) with h | h
  · exact estimate A h_cond i (fun k => hi k (Finset.mem_univ k))
      (fun k => le_trans h (hj k (Finset.mem_univ k)))
  · have htranspose : ∀ p q, Aᵀ p q = 0 → n ≤ (∑ k, Aᵀ p k) + (∑ k, Aᵀ k q) := by
      intro p q hpq
      simp only [Matrix.transpose_apply] at hpq ⊢
      rw [add_comm]
      exact h_cond q p hpq
    have hh := estimate Aᵀ htranspose j (fun k => hj k (Finset.mem_univ k))
      (fun k => le_trans h (hi k (Finset.mem_univ k)))
    have htotal : (∑ p : Fin n, ∑ q : Fin n, A p q) =
        ∑ q : Fin n, ∑ p : Fin n, A p q := Finset.sum_comm
    rw [htotal]
    exact hh

Conclusion "If the smallest total is at least half the size, adding the row or column totals gives the bound. Otherwise, the zeros on a minimum row force larger totals in their columns. The same argument handles a minimum column after transposing."

NewTactic «have» «let» by_cases simpa «calc» ring simp apply intro exact change omega rw zify
  nlinarith obtain rcases
NewTheorem Finset.sum_const nsmul_eq_mul Finset.sum_le_sum pow_two Nat.mul_le_mul_left
  Nat.one_le_iff_ne_zero Finset.mem_filter Finset.sum_le_sum_of_subset_of_nonneg
  Finset.subset_univ Nat.zero_le Finset.card_univ Fintype.card_fin Finset.card_le_card
  Finset.card_compl add_le_add Finset.sum_add_sum_compl Finset.sum_comm mul_nonneg sq_nonneg
  Finset.mem_univ Finset.exists_min_image le_total le_trans Matrix.transpose_apply add_comm
