/-
Copyright (c) 2024 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InternLM-MATH LEAN Formalizer v0.1, Constantin Seebach
Adapted for Lean4Game: original instructions and an increasing sequence with an extra factor of two.
-/
import Game.Puzzle
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.PNat.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators

World "OlympiadMethods"
Level 4

Title "IMO 1971, Problem 3: Coprime shifted powers of two"
Introduction "Show that there are infinitely many positive exponents for which the numbers `2 ^ n - 3` are pairwise coprime. The exponent type is the positive naturals, and the subtraction in the claim is natural-number subtraction."

Puzzle : ∃ s : Set ℕ+, s.Infinite ∧
    s.Pairwise (fun m n => Nat.Coprime (2 ^ m.val - 3) (2 ^ n.val - 3)) := by
  Hint (hidden := true) "Use prime factors of earlier values to constrain the later exponents. If a later exponent is a multiple of `p - 1`, Fermat's little theorem gives a useful remainder modulo the odd prime `p`."
  let a (n : ℕ) : ℕ :=
    Nat.rec (motive := fun _ => ℕ) 3
      (fun _ b => b * (2 * ∏ p ∈ (2 ^ b - 3).primeFactors, (p - 1))) n
  have prodPositive (n : ℕ) : 0 < ∏ p ∈ (2 ^ a n - 3).primeFactors, (p - 1) := by
    apply Finset.prod_pos
    intro p hp
    exact Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  have baseBound (n : ℕ) : 3 ≤ a n := by
    induction n with
    | zero => exact Nat.le_refl 3
    | succ n ih =>
      have hp := prodPositive n
      calc
        3 ≤ a n := ih
        _ = a n * 1 := by rw [mul_one]
        _ ≤ a (n + 1) := by
          change a n * 1 ≤ a n * (2 * ∏ p ∈ (2 ^ a n - 3).primeFactors, (p - 1))
          exact Nat.mul_le_mul_left _ (by omega)
  have hmono : StrictMono a := by
    apply strictMono_nat_of_lt_succ
    intro n
    have ha := baseBound n
    have hp := prodPositive n
    change a n < a n * (2 * ∏ p ∈ (2 ^ a n - 3).primeFactors, (p - 1))
    have hlt : a n * 1 < a n * (2 * ∏ p ∈ (2 ^ a n - 3).primeFactors, (p - 1)) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    rw [mul_one] at hlt
    exact hlt
  have powerBound (n : ℕ) : 8 ≤ 2 ^ a n :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (baseBound n)
  have period (i j p : ℕ) (hp : p ∈ (2 ^ a i - 3).primeFactors) (hij : i < j) :
      p - 1 ∣ a j := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases h : i = j
      · subst i
        have hd := Finset.dvd_prod_of_mem (fun q : ℕ => q - 1) hp
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd 2) (a j)
      · exact dvd_mul_of_dvd_left (ih (by omega)) _
  have pairs (i j : ℕ) (hij : i < j) : Nat.Coprime (2 ^ a i - 3) (2 ^ a j - 3) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hg
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hg
    have hleft := dvd_trans hd (Nat.gcd_dvd_left (2 ^ a i - 3) (2 ^ a j - 3))
    have hright := dvd_trans hd (Nat.gcd_dvd_right (2 ^ a i - 3) (2 ^ a j - 3))
    have hi := powerBound i
    have hj := powerBound j
    have hisub : 3 ≤ 2 ^ a i := by omega
    have hjsub : 3 ≤ 2 ^ a j := by omega
    have hie : a i ≠ 0 := by have := baseBound i; omega
    have hodd : Odd (2 ^ a i - 3) := by
      rw [Nat.odd_sub' hisub, iff_true_left (by decide : Odd (3 : ℕ)), Nat.even_pow' hie]
      decide
    have hpodd := Odd.of_dvd_nat hodd hleft
    obtain ⟨k, hk⟩ := period i j p (Nat.mem_primeFactors.mpr ⟨hp, hleft, by omega⟩) hij
    have hcoprime : IsCoprime (2 : ℤ) (p : ℤ) := by
      exact Nat.isCoprime_iff_coprime.mpr (Nat.coprime_two_left.mpr hpodd)
    have hfermat : (p : ℤ) ∣ (2 : ℤ) ^ a j - 1 := by
      rw [hk, mul_comm (p - 1) k, pow_mul]
      exact Int.prime_dvd_pow_sub_one hp hcoprime.pow_left
    have hshift : (p : ℤ) ∣ ((2 ^ a j - 3 : ℕ) : ℤ) := by exact_mod_cast hright
    rw [Nat.cast_sub hjsub, Nat.cast_pow] at hshift
    change (p : ℤ) ∣ (2 : ℤ) ^ a j - 3 at hshift
    have hdifference := dvd_sub hfermat hshift
    have htwo : (2 : ℤ) ^ a j - 1 - ((2 : ℤ) ^ a j - 3) = 2 := by ring
    rw [htwo] at hdifference
    have hpn : p ∣ 2 := by exact_mod_cast hdifference
    have hple := Nat.le_of_dvd (by decide : 0 < 2) hpn
    have heq : p = 2 := by have := hp.two_le; omega
    subst p
    obtain ⟨u, hu⟩ := hpodd
    omega
  let b (n : ℕ) : ℕ+ := ⟨a n, lt_of_lt_of_le (by decide) (baseBound n)⟩
  refine ⟨Set.range b, Set.infinite_range_of_injective ?_, ?_⟩
  · intro i j h
    exact hmono.injective (congrArg PNat.val h)
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    rcases lt_trichotomy i j with h | h | h
    · exact pairs i j h
    · exact (hne (congrArg b h)).elim
    · exact Nat.coprime_comm.mp (pairs j i h)

Conclusion "Each new exponent is a multiple of all the periods imposed by earlier prime divisors. A prime shared by two shifted powers would also divide their difference from the corresponding Fermat remainder, which is two."

NewTactic «let» «have» apply intro exact induction decide «calc» rw change omega by_cases subst
  by_contra obtain exact_mod_cast ring refine rintro rcases
NewTheorem Finset.prod_pos Nat.sub_pos_of_lt Nat.prime_of_mem_primeFactors
  Nat.Prime.one_lt Nat.le_refl mul_one Nat.mul_le_mul_left strictMono_nat_of_lt_succ
  Nat.mul_lt_mul_of_pos_left Nat.pow_le_pow_right Finset.dvd_prod_of_mem dvd_mul_of_dvd_right
  dvd_mul_of_dvd_left Nat.coprime_iff_gcd_eq_one Nat.exists_prime_and_dvd dvd_trans Nat.gcd_dvd_left
  Nat.gcd_dvd_right Nat.odd_sub' iff_true_left Nat.even_pow' Odd.of_dvd_nat Nat.mem_primeFactors
  Nat.isCoprime_iff_coprime Nat.coprime_two_left mul_comm pow_mul Int.prime_dvd_pow_sub_one
  IsCoprime.pow_left Nat.cast_sub Nat.cast_pow dvd_sub Nat.le_of_dvd Nat.Prime.two_le lt_of_lt_of_le
  Set.infinite_range_of_injective StrictMono.injective congrArg PNat.val lt_trichotomy Nat.coprime_comm
