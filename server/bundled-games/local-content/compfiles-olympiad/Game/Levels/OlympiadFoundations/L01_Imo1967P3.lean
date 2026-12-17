/-
Copyright (c) 2025 Roozbeh Yousefzadeh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Roozbeh Yousefzadeh
Adapted for Lean4Game: original instructions and a proof organized around consecutive blocks.
-/
import Game.Puzzle
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

open scoped BigOperators

World "OlympiadFoundations"
Level 1

Title "IMO 1967, Problem 3: Divisibility of consecutive blocks"
Introduction "Let `c s = s * (s + 1)` for natural indices. For positive natural numbers `k`, `m`, and `n`, assume that `k + m + 1` is a prime strictly larger than `n + 1`. Show that the product of `c i` for `1 ≤ i ≤ n` divides the product of `c (m + i) - c k` over the same indices. The products and subtraction are in the integers."

Puzzle (k m n : ℕ) (c : ℕ → ℕ) (_hpos : 0 < k ∧ 0 < m ∧ 0 < n)
    (hc : ∀ s, c s = s * (s + 1)) (hp : Nat.Prime (k + m + 1))
    (hn : n + 1 < k + m + 1) :
    (∏ i ∈ Finset.Icc 1 n, (c i : ℤ)) ∣
      ∏ i ∈ Finset.Icc 1 n, ((c (m + i) : ℤ) - (c k : ℤ)) := by
  Hint (hidden := true) "Factor the difference of the two quadratic terms first. The resulting factors form consecutive blocks, so try relating their products to factorials."
  have hshift (f : ℕ → ℤ) : (∏ i ∈ Finset.Icc 1 n, f i) =
      ∏ i ∈ Finset.range n, f (i + 1) := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.prod_Ico_eq_prod_range]
    simp [Nat.add_comm]
  simp_rw [hshift]
  have hshiftedFactorial : (∏ i ∈ Finset.range n, (i + 1 + 1)) = (n + 1).factorial := by
    rw [← Finset.prod_range_add_one_eq_factorial, Finset.prod_range_succ']
    simp
  have hdenNat : (∏ i ∈ Finset.range n, c (i + 1)) = n.factorial * (n + 1).factorial := by
    simp_rw [hc]
    rw [Finset.prod_mul_distrib, Finset.prod_range_add_one_eq_factorial, hshiftedFactorial]
  have hden : (∏ i ∈ Finset.range n, (c (i + 1) : ℤ)) =
      (n.factorial : ℤ) * ((n + 1).factorial : ℤ) := by
    rw [← Nat.cast_prod, ← Nat.cast_mul, hdenNat]
  rw [hden]
  let p := k + m + 1
  have hnum :
      (∏ i ∈ Finset.range n, ((c (m + (i + 1)) : ℤ) - (c k : ℤ))) =
        (∏ i ∈ Finset.range n, ((m : ℤ) + ((i : ℤ) + 1) - k)) *
          ∏ i ∈ Finset.range n, ((p + (i + 1) : ℕ) : ℤ) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simp only [hc, Nat.cast_mul, Nat.cast_add, Nat.cast_one, p]
    ring
  rw [hnum]
  have hblock (t len : ℕ) : len.factorial ∣ ∏ i ∈ Finset.range len, (t + i) := by
    rw [← Nat.ascFactorial_eq_prod_range]
    exact Nat.factorial_dvd_ascFactorial t len
  have hfull : (n + 1).factorial ∣ p * (∏ i ∈ Finset.range n, (p + (i + 1))) := by
    have h := hblock p (n + 1)
    rw [Finset.prod_range_succ'] at h
    simpa only [Nat.add_zero, Nat.mul_comm] using h
  have hcop : (n + 1).factorial.Coprime p := Nat.Coprime.symm (hp.coprime_factorial_of_lt hn)
  have hplus : ((n + 1).factorial : ℤ) ∣ ∏ i ∈ Finset.range n, ((p + (i + 1) : ℕ) : ℤ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast hcop.dvd_of_dvd_mul_left hfull
  have hminus : (n.factorial : ℤ) ∣
      ∏ i ∈ Finset.range n, ((m : ℤ) + ((i : ℤ) + 1) - k) := by
    by_cases hkm : k ≤ m
    · have hterm (i : ℕ) : (m : ℤ) + ((i : ℤ) + 1) - k =
          ((m - k + 1 + i : ℕ) : ℤ) := by
        simp only [Nat.cast_add, Nat.cast_sub hkm, Nat.cast_one]
        ring
      simp_rw [hterm]
      rw [← Nat.cast_prod]
      exact_mod_cast hblock (m - k + 1) n
    by_cases hkn : k ≤ m + n
    · let j := k - m - 1
      have hj : j ∈ Finset.range n := Finset.mem_range.mpr (by dsimp [j]; omega)
      have hindex : m + (j + 1) = k := by dsimp [j]; omega
      have hindexCast : (m : ℤ) + ((j : ℤ) + 1) = (k : ℤ) := by exact_mod_cast hindex
      have hz : (∏ i ∈ Finset.range n, ((m : ℤ) + ((i : ℤ) + 1) - k)) = 0 :=
        Finset.prod_eq_zero_iff.mpr ⟨j, hj, sub_eq_zero.mpr hindexCast⟩
      rw [hz]
      exact dvd_zero _
    let t := k - (m + 1)
    have hneg :
        (∏ i ∈ Finset.range n, ((m : ℤ) + ((i : ℤ) + 1) - k)) =
          (∏ i ∈ Finset.range n, ((t - i : ℕ) : ℤ)) *
            ∏ _i ∈ Finset.range n, (-1 : ℤ) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hbound : m + (i + 1) ≤ k := by omega
      have ht : t - i = k - (m + (i + 1)) := by dsimp [t]; omega
      simp only [ht, Nat.cast_sub hbound, Nat.cast_add, Nat.cast_one]
      ring
    have hdesc : (n.factorial : ℤ) ∣ ∏ i ∈ Finset.range n, ((t - i : ℕ) : ℤ) := by
      rw [← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range]
      exact_mod_cast Nat.factorial_dvd_descFactorial t n
    rw [hneg]
    exact hdesc.mul_right _
  exact mul_dvd_mul hminus hplus

Conclusion "The divisor is the product of two factorials. One is supplied by the signed consecutive block, and the other by adjoining and cancelling the prime in the positive block."

NewTactic «have» rw simp simp_rw «let» apply intro ring exact simpa exact_mod_cast by_cases dsimp omega rfl
NewTheorem Finset.Ico_succ_right_eq_Icc Finset.prod_Ico_eq_prod_range Nat.add_comm
  Finset.prod_range_add_one_eq_factorial Finset.prod_range_succ' Finset.prod_mul_distrib
  Nat.cast_prod Nat.cast_mul Finset.prod_congr Eq.refl Nat.cast_add Nat.cast_one
  Nat.ascFactorial_eq_prod_range Nat.factorial_dvd_ascFactorial Nat.add_zero Nat.mul_comm
  Nat.Prime.coprime_factorial_of_lt Nat.Coprime.symm Nat.Coprime.dvd_of_dvd_mul_left
  Nat.cast_sub Finset.mem_range Finset.prod_eq_zero_iff sub_eq_zero dvd_zero
  Nat.descFactorial_eq_prod_range Nat.factorial_dvd_descFactorial Dvd.dvd.mul_right mul_dvd_mul
