/-
Copyright (c) 2024 David Renshaw. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Renshaw, Kimi K3
Adapted for Lean4Game: original instructions and a proof combining pairs of prime-power factors.
-/
import Game.Puzzle
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Rat.Cast.Order
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

World "DivisorCounting"
Level 3

Title "CIIM 2022, Problem 6: Counting divisors of consecutive factorials"
Introduction "Count the positive divisors of the factorials of two consecutive positive integers. Prove that moving to the larger factorial at most doubles the divisor count."

Puzzle (n : ℕ) (hn : 0 < n) :
    (Nat.factorial (n + 1)).divisors.card ≤ 2 * (Nat.factorial n).divisors.card := by
  Hint (hidden := true) "Express each divisor count as a product over prime exponents. Only primes dividing the new factor change their exponent. Try bounding the effect of each prime power and combining those bounds."
  let M := n + 1
  let S := M.primeFactors
  let O := (Nat.factorial n).primeFactors
  let P := (Nat.factorial (n + 1)).primeFactors
  let w (p : ℕ) := M.factorization p
  let e (p : ℕ) := (Nat.factorial n).factorization p
  let q (p : ℕ) := p ^ w p
  let A (p : ℕ) := ((e p + 1 : ℕ) : ℚ)
  let part (T : Finset ℕ) : ℕ := ∏ p ∈ T, q p
  have mNe : M ≠ 0 := by dsimp [M]; omega
  have mPos : (0 : ℚ) < (M : ℚ) := by
    exact_mod_cast Nat.pos_of_ne_zero mNe
  have oldNe : Nat.factorial n ≠ 0 := Nat.factorial_ne_zero n
  have newNe : Nat.factorial (n + 1) ≠ 0 := Nat.factorial_ne_zero (n + 1)
  have prime (p : ℕ) (hp : p ∈ S) : p.Prime := (Nat.mem_primeFactors.mp hp).1
  have wPos (p : ℕ) (hp : p ∈ S) : 0 < w p :=
    (prime p hp).factorization_pos_of_dvd mNe (Nat.mem_primeFactors.mp hp).2.1
  have qBase (p : ℕ) (hp : p ∈ S) : p ≤ q p :=
    Nat.le_self_pow (ne_of_gt (wPos p hp)) p
  have qMin (p : ℕ) (hp : p ∈ S) : 2 ≤ q p :=
    le_trans (prime p hp).two_le (qBase p hp)
  have partFull : part S = M := Eq.symm (Nat.prod_primeFactors_pow_factorization mNe)
  have merge (T : Finset ℕ) : T ⊆ S →
      (∏ p ∈ T, (1 + (q p : ℚ) / M)) ≤ 1 + (part T : ℚ) / M := by
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp [part] <;> positivity
    | @insert p T notIn ih =>
      intro sub
      have hp : p ∈ S := sub (Finset.mem_insert_self p T)
      have subT : T ⊆ S := fun _ hi => sub (Finset.mem_insert_of_mem hi)
      by_cases empty : T = ∅
      · subst T
        simp [part]
      · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr empty
        have hjS : j ∈ S := subT hj
        have different : j ≠ p := fun same => notIn (same ▸ hj)
        have pp := (prime p hp).two_le
        have pj := (prime j hjS).two_le
        have each (i : ℕ) (hi : i ∈ S) : 1 ≤ q i := by
          have h := qMin i hi
          omega
        have jBound : q j ≤ part T :=
          Finset.single_le_prod (fun i hi => each i (subT hi)) hj
        have partMin : 2 ≤ part T := le_trans (qMin j hjS) jBound
        have largeSum : 5 ≤ q p + part T := by
          have pBound := qBase p hp
          have jBase := qBase j hjS
          omega
        have partInsert : part (insert p T) = q p * part T := by
          dsimp [part]
          rw [Finset.prod_insert notIn]
        have boundedProduct : q p * part T ≤ M := by
          rw [← partInsert, ← partFull]
          exact Finset.prod_le_prod_of_subset_of_one_le sub (fun i hi _ => each i hi)
        let x : ℚ := (q p : ℚ)
        let y : ℚ := (part T : ℚ)
        have xMin : 2 ≤ x := by dsimp [x]; exact_mod_cast qMin p hp
        have yMin : 2 ≤ y := by dsimp [y]; exact_mod_cast partMin
        have sumMin : 5 ≤ x + y := by dsimp [x, y]; exact_mod_cast largeSum
        have productMax : x * y ≤ (M : ℚ) := by dsimp [x, y]; exact_mod_cast boundedProduct
        have pair : x + y + 1 ≤ x * y := by
          have h := mul_nonneg (sub_nonneg.mpr xMin) (sub_nonneg.mpr yMin)
          linarith only [h, sumMin]
        have quotient : x * y / M ≤ 1 := (div_le_one mPos).mpr productMax
        have numerators : x + y + x * y / M ≤ x * y := by
          linarith only [pair, quotient]
        have combined : (1 + x / M) * (1 + y / M) ≤ 1 + x * y / M := by
          calc
            _ = 1 + (x + y + x * y / M) / M := by ring
            _ ≤ _ := by linarith only [div_le_div_of_nonneg_right numerators mPos.le]
        have nonnegative : 0 ≤ 1 + x / (M : ℚ) := by positivity
        rw [Finset.prod_insert notIn, partInsert, Nat.cast_mul]
        exact le_trans (mul_le_mul_of_nonneg_left (ih subT) nonnegative) combined
  have smallProduct : (∏ p ∈ S, (1 + (q p : ℚ) / M)) ≤ 2 := by
    have h := merge S (fun _ hp => hp)
    rw [partFull, div_self mPos.ne'] at h
    norm_num at h
    exact h
  have weightedPower (p : ℕ) (hp : p ∈ S) : w p * p ≤ q p := by
    have wpos := wPos p hp
    have hbase : w p ≤ 2 ^ (w p - 1) := by
      have h := Nat.lt_two_pow_self (n := w p - 1)
      omega
    have hpow : (2 : ℕ) ^ (w p - 1) ≤ p ^ (w p - 1) :=
      Nat.pow_le_pow_left (prime p hp).two_le _
    have hstep : w p - 1 + 1 = w p := by omega
    calc
      w p * p ≤ p ^ (w p - 1) * p := Nat.mul_le_mul_right p (le_trans hbase hpow)
      _ = q p := by rw [← pow_succ, hstep]
  have denominator (p : ℕ) (hp : p ∈ S) : M ≤ p * (e p + 1) := by
    have hprime := prime p hp
    have division := Nat.mod_add_div n p
    have boundedRem := Nat.mod_lt n hprime.pos
    have mulDiv : p * (n / p) ≤ n := by omega
    have factDiv := Nat.factorial_dvd_factorial mulDiv
    have h := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) oldNe).mpr factDiv
    have term : (Nat.factorial (p * (n / p))).factorization p ≤ e p := h p
    rw [Nat.factorization_factorial_mul hprime] at term
    have exponent : n / p + 1 ≤ e p + 1 := by omega
    have count : M ≤ p * (n / p + 1) := by
      dsimp [M]
      rw [Nat.mul_add, Nat.mul_one]
      omega
    exact le_trans count (Nat.mul_le_mul_left p exponent)
  have localBound (p : ℕ) (hp : p ∈ S) : (w p : ℚ) ≤ A p * ((q p : ℚ) / M) := by
    have hden : (M : ℚ) ≤ (p : ℚ) * A p := by dsimp [A]; exact_mod_cast denominator p hp
    have hpow : (w p : ℚ) * p ≤ q p := by exact_mod_cast weightedPower p hp
    have hscale := mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg (α := ℚ) (w p))
    have hscale' := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (α := ℚ) (e p + 1))
    rw [← mul_div_assoc, le_div_iff₀ mPos]
    change (w p : ℚ) * M ≤ ((e p + 1 : ℕ) : ℚ) * (q p : ℚ)
    dsimp [A] at hscale
    linarith only [hscale, hscale']
  let B (p : ℕ) : ℚ := if p ∈ S then 1 + (q p : ℚ) / M else 1
  have oldSub : O ⊆ P := by
    intro p hp
    obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
    have h := Nat.factorial_dvd_factorial (Nat.le_succ n)
    exact Nat.mem_primeFactors.mpr ⟨hprime, dvd_trans hdiv h, newNe⟩
  have stepSub : S ⊆ P := by
    intro p hp
    obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
    have h : M ∣ Nat.factorial (n + 1) := by
      rw [Nat.factorial_succ]
      exact dvd_mul_right _ _
    exact Nat.mem_primeFactors.mpr ⟨hprime, dvd_trans hdiv h, newNe⟩
  have oldProduct : (∏ p ∈ O, A p) = ∏ p ∈ P, A p := by
    apply Finset.prod_subset oldSub
    intro p hp notOld
    have hprime := (Nat.mem_primeFactors.mp hp).1
    have notDiv : ¬ p ∣ Nat.factorial n := by
      intro h
      exact notOld (Nat.mem_primeFactors.mpr ⟨hprime, h, oldNe⟩)
    have zero : e p = 0 := Nat.factorization_eq_zero_of_not_dvd notDiv
    simp [A, zero]
  have ratioProduct : (∏ p ∈ P, B p) ≤ 2 := by
    have inner : (∏ p ∈ S, (1 + (q p : ℚ) / M)) = ∏ p ∈ S, B p := by
      apply Finset.prod_congr rfl
      intro p hp
      simp only [B, if_pos hp]
    have outer : (∏ p ∈ S, B p) = ∏ p ∈ P, B p := by
      apply Finset.prod_subset stepSub
      intro p _ hp
      simp only [B, if_neg hp]
    rw [← outer, ← inner]
    exact smallProduct
  have compare (p : ℕ) (hp : p ∈ P) :
      (((Nat.factorial (n + 1)).factorization p + 1 : ℕ) : ℚ) ≤ A p * B p := by
    have addExp : (Nat.factorial (n + 1)).factorization p = e p + w p := by
      rw [Nat.factorial_succ, Nat.factorization_mul mNe oldNe, Finsupp.add_apply]
      exact Nat.add_comm _ _
    have term : (((Nat.factorial (n + 1)).factorization p + 1 : ℕ) : ℚ) =
        A p + (w p : ℚ) := by
      rw [addExp]
      dsimp [A]
      push_cast
      ring
    rw [term]
    by_cases h : p ∈ S
    · simp only [B, if_pos h]
      linarith only [localBound p h]
    · have hprime := (Nat.mem_primeFactors.mp hp).1
      have notDiv : ¬ p ∣ M := by
        intro hd
        exact h (Nat.mem_primeFactors.mpr ⟨hprime, hd, mNe⟩)
      have zero : w p = 0 := Nat.factorization_eq_zero_of_not_dvd notDiv
      simp [B, if_neg h, zero]
  have productBound :
      (∏ p ∈ P, (((Nat.factorial (n + 1)).factorization p + 1 : ℕ) : ℚ)) ≤
        (2 : ℚ) * (∏ p ∈ O, A p) := by
    have nonnegative : 0 ≤ ∏ p ∈ P, A p :=
      Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
    calc
      _ ≤ ∏ p ∈ P, A p * B p :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) compare
      _ = (∏ p ∈ P, A p) * (∏ p ∈ P, B p) := Finset.prod_mul_distrib
      _ ≤ (∏ p ∈ P, A p) * 2 := mul_le_mul_of_nonneg_left ratioProduct nonnegative
      _ = _ := by rw [← oldProduct, mul_comm]
  rw [Nat.card_divisors newNe, Nat.card_divisors oldNe]
  dsimp [A] at productBound
  exact_mod_cast productBound

Conclusion "The divisor-count formula isolates the primes contributed by the new factor. Merging their prime-power bounds keeps the whole multiplier at most two."

NewTactic «let» «have» dsimp omega exact_mod_cast induction intro simp positivity by_cases subst
  obtain exact rw linarith «calc» ring norm_num apply push_cast change
NewTheorem Nat.pos_of_ne_zero Nat.factorial_ne_zero Nat.mem_primeFactors
  Nat.Prime.factorization_pos_of_dvd Nat.le_self_pow ne_of_gt le_trans Nat.Prime.two_le
  Nat.prod_primeFactors_pow_factorization Eq.symm Finset.induction_on Finset.mem_insert_self
  Finset.mem_insert_of_mem Finset.nonempty_iff_ne_empty Finset.single_le_prod Finset.prod_insert
  Finset.prod_le_prod_of_subset_of_one_le mul_nonneg sub_nonneg div_le_one
  div_le_div_of_nonneg_right Nat.cast_mul mul_le_mul_of_nonneg_left div_self
  Nat.lt_two_pow_self Nat.pow_le_pow_left Nat.mul_le_mul_right pow_succ Nat.mod_add_div
  Nat.mod_lt Nat.Prime.pos Nat.factorial_dvd_factorial Nat.factorization_le_iff_dvd
  Nat.factorization_factorial_mul Nat.mul_add Nat.mul_one Nat.mul_le_mul_left Nat.cast_nonneg
  mul_div_assoc le_div_iff₀ Nat.le_succ dvd_trans Nat.factorial_succ dvd_mul_right
  Finset.prod_subset Nat.factorization_eq_zero_of_not_dvd Finset.prod_congr if_pos if_neg
  Nat.factorization_mul Finsupp.add_apply Nat.add_comm Finset.prod_nonneg Finset.prod_le_prod₀
  Finset.prod_mul_distrib mul_comm Nat.card_divisors
