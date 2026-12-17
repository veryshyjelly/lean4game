/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kimi K3
Adapted for Lean4Game: original instructions and one reusable box cardinality calculation.
-/
import Game.Puzzle
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

World "CountingAndRecurrences"
Level 1

Title "IMO 1976, Problem 5: A bounded integer solution"
Introduction "There are `n` homogeneous linear equations in `2 * n` integer unknowns. Each coefficient is zero, one, or minus one. Show that the equations have a common nonzero solution in which no entry has absolute value greater than `2 * n`."

Puzzle (n : ℕ) (hn : 0 < n) (a : Fin n → Fin (2 * n) → ℤ)
    (ha : ∀ i j, a i j = 0 ∨ a i j = 1 ∨ a i j = -1) :
    ∃ x : Fin (2 * n) → ℤ,
      (∀ j, |x j| ≤ 2 * (n : ℤ)) ∧ (∃ j, x j ≠ 0) ∧
        ∀ i, ∑ j, a i j * x j = 0 := by
  Hint (hidden := true) "Count vectors with all coordinates between minus n and n, and compare with the number of possible vectors of row sums. Two equal outputs give a useful difference."
  let box (d r : ℕ) := Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(r : ℤ)) (r : ℤ))
  have hcard (d r : ℕ) : (box d r).card = (2 * r + 1) ^ d := by
    have hi : (Finset.Icc (-(r : ℤ)) (r : ℤ)).card = 2 * r + 1 := by
      rw [Int.card_Icc]
      have hz : (r : ℤ) + 1 - -(r : ℤ) = ((2 * r + 1 : ℕ) : ℤ) := by
        push_cast
        ring
      rw [hz, Int.toNat_natCast]
    simp only [box, Fintype.card_piFinset, hi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hsmall : (box n (2 * n ^ 2)).card < (box (2 * n) n).card := by
    rw [hcard, hcard, pow_mul]
    apply Nat.pow_lt_pow_left _ hn.ne'
    nlinarith only [hn]
  let rowSums (x : Fin (2 * n) → ℤ) (i : Fin n) := ∑ j, a i j * x j
  have hmaps : Set.MapsTo rowSums ↑(box (2 * n) n) ↑(box n (2 * n ^ 2)) := by
    intro x hx
    have hxrange := Fintype.mem_piFinset.mp hx
    apply Fintype.mem_piFinset.mpr
    intro i
    apply Finset.mem_Icc.mpr
    apply abs_le.mp
    have htotal : |rowSums x i| ≤ (2 * (n : ℤ)^2) := by
      calc
        _ ≤ ∑ j, |a i j * x j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin (2 * n), (n : ℤ) := by
          apply Finset.sum_le_sum
          intro j _
          have xa := abs_le.mpr (Finset.mem_Icc.mp (hxrange j))
          obtain h | h | h := ha i j
          · simpa [h] using (Int.natCast_nonneg n)
          · simpa only [h, one_mul] using xa
          · simpa only [h, neg_one_mul, abs_neg] using xa
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
    push_cast
    exact htotal
  obtain ⟨u, hu, v, hv, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hsmall hmaps
  refine ⟨fun j => u j - v j, ?_, ?_, ?_⟩
  · intro j
    have h₁ := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hu j)
    have h₂ := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hv j)
    change |u j - v j| ≤ 2 * (n : ℤ)
    exact abs_le.mpr ⟨by omega, by omega⟩
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    exact ⟨j, sub_ne_zero.mpr hj⟩
  · intro i
    have hi : (∑ j, a i j * u j) = ∑ j, a i j * v j := congrFun heq i
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, hi, sub_self]

Conclusion "The input box has more vectors than the box of possible row sums. Subtracting two distinct inputs with equal row sums produces the required homogeneous solution."

NewTactic «let» «have» rw push_cast ring simp apply nlinarith intro «calc» obtain exact simpa
  refine omega simp_rw change
NewTheorem Int.card_Icc Int.toNat_natCast Fintype.card_piFinset Finset.prod_const
  Finset.card_univ Fintype.card_fin pow_mul Nat.pow_lt_pow_left Fintype.mem_piFinset Finset.mem_Icc
  abs_le Finset.abs_sum_le_sum_abs Finset.sum_le_sum Int.natCast_nonneg
  one_mul neg_one_mul abs_neg Finset.sum_const nsmul_eq_mul
  Finset.exists_ne_map_eq_of_card_lt_of_maps_to Function.ne_iff sub_ne_zero congrFun mul_sub
  Finset.sum_sub_distrib sub_self
