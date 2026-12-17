/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kimi K3
Adapted for Lean4Game: original instructions and a modulus induction written within the level.
-/
import Game.Puzzle
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum

World "OlympiadConstructions"
Level 2

Title "USA 1991, Problem 3: Stable residues of a power tower"
Introduction "Start at `2` and repeatedly raise `2` to the current value. For every positive modulus `m`, prove that the sequence eventually has a constant residue. The sequence starts at index zero."

Puzzle (m : ℕ) (hm : 1 ≤ m) :
    let tower := fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 2 (fun _ u => 2 ^ u) n
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Nat.ModEq m (tower n) (tower N) := by
  Hint (hidden := true) "Induct on the modulus. A large power of two settles the even part, while Euler's theorem reduces an odd modulus to a smaller modulus for the exponent."
  have next (j : ℕ) : tower (j + 1) = 2 ^ tower j := rfl
  have growing : Monotone tower := by
    apply monotone_nat_of_le_succ
    intro j
    rw [next]
    have hstep : tower j < 2 ^ tower j := Nat.lt_two_pow_self
    exact le_of_lt hstep
  have lower (j : ℕ) : j + 2 ≤ tower j := by
    induction j with
    | zero =>
      change 2 ≤ 2
      exact le_rfl
    | succ j ih =>
      have hsmall : j + 3 ≤ 2 ^ (j + 2) := by
        have hpow : j + 2 < 2 ^ (j + 2) := Nat.lt_two_pow_self
        omega
      have hlarge := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ih
      rw [next]
      exact le_trans hsmall hlarge
  have twoPart (a j : ℕ) (ha : 1 ≤ a) (hj : a ≤ j) : 2 ^ a ∣ tower j := by
    have hj0 : j ≠ 0 := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    have hkl := lower k
    have hak : a ≤ tower k := by omega
    change 2 ^ a ∣ tower (k + 1)
    rw [next]
    exact Nat.pow_dvd_pow 2 hak
  induction m using Nat.strong_induction_on with
  | ind m smaller =>
    by_cases h1 : m = 1
    · subst m
      exact ⟨0, fun n _ => by simp only [Nat.ModEq, Nat.mod_one]⟩
    · have hgt : 1 < m := by omega
      by_cases heven : Even m
      · obtain ⟨a, b, hb, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := m) (by omega)
        have ha : 1 ≤ a := by
          by_contra hnot
          have ha0 : a = 0 := by omega
          rw [ha0, pow_zero, one_mul] at heven
          exact (Nat.not_even_iff_odd.mpr hb) heven
        have hbpos : 1 ≤ b := by
          obtain ⟨i, hi⟩ := hb
          omega
        have hpower : 2 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
        have hless : b < 2 ^ a * b := by
          have hmul := Nat.mul_lt_mul_of_pos_right (by omega : 1 < 2 ^ a) (by omega : 0 < b)
          simpa only [one_mul] using hmul
        obtain ⟨N, stable⟩ := smaller b hless hbpos
        have hcop : Nat.Coprime (2 ^ a) b := (Nat.coprime_two_left.mpr hb).pow_left a
        refine ⟨max N a, ?_⟩
        intro n hn
        have hla : a ≤ max N a := le_max_right N a
        have hlN : N ≤ max N a := le_max_left N a
        have ht : Nat.ModEq (2 ^ a) (tower (max N a)) 0 :=
          Nat.modEq_zero_iff_dvd.mpr (twoPart a _ ha hla)
        have hn2 : Nat.ModEq (2 ^ a) (tower n) 0 :=
          Nat.modEq_zero_iff_dvd.mpr (twoPart a n ha (le_trans hla hn))
        exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
          ⟨Nat.ModEq.trans hn2 (Nat.ModEq.symm ht),
            Nat.ModEq.trans (stable n (le_trans hlN hn)) (Nat.ModEq.symm (stable _ hlN))⟩
      · have hodd := Nat.not_even_iff_odd.mp heven
        have hphi : 1 ≤ Nat.totient m := Nat.totient_pos.mpr (by omega)
        obtain ⟨N, stable⟩ := smaller (Nat.totient m) (Nat.totient_lt m hgt) hphi
        have period : Nat.ModEq m (2 ^ Nat.totient m) 1 :=
          Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr hodd)
        refine ⟨N + 1, ?_⟩
        intro n hn
        have hn0 : n ≠ 0 := by omega
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        have hk : N ≤ k := by omega
        have hle : tower N ≤ tower k := growing hk
        obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp (Nat.ModEq.symm (stable k hk))
        have heq : tower k = tower N + Nat.totient m * t := by omega
        change Nat.ModEq m (tower (k + 1)) (tower (N + 1))
        rw [next k, next N, heq, pow_add, pow_mul]
        have hmul := (period.pow t).mul_left (2 ^ tower N)
        simpa only [one_pow, mul_one] using hmul

Conclusion "The two-power part of the modulus eventually divides every term. For an odd modulus, the previous tower terms only need to agree modulo Euler's totient."

NewTactic «have» apply intro rw exact induction change omega decide obtain by_cases subst simp
  by_contra simpa refine
NewTheorem monotone_nat_of_le_succ le_of_lt Nat.lt_two_pow_self le_rfl Nat.pow_le_pow_right le_trans
  Nat.exists_eq_succ_of_ne_zero Nat.pow_dvd_pow Nat.strong_induction_on Nat.mod_one
  Nat.exists_eq_two_pow_mul_odd pow_zero one_mul Nat.not_even_iff_odd Nat.mul_lt_mul_of_pos_right
  Nat.coprime_two_left le_max_right le_max_left Nat.modEq_zero_iff_dvd
  Nat.modEq_and_modEq_iff_modEq_mul Nat.ModEq.trans Nat.ModEq.symm Nat.totient_pos Nat.totient_lt
  Nat.ModEq.pow_totient Nat.modEq_iff_dvd' pow_add pow_mul Nat.ModEq.mul_left Nat.ModEq.pow one_pow mul_one
