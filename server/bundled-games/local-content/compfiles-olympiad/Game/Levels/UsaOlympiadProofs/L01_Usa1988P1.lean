/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kimi K3
Adapted for Lean4Game: original instructions and a proof testing both primes on the cross product.
-/
import Game.Puzzle
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Ring

World "UsaOlympiadProofs"
Level 1

Title "USA 1988, Problem 1: The denominator of a repeating decimal"
Introduction "A repeating decimal is specified by a prefix of length `r` and a repeating block of length `s`, both positive. The block values are `a` and `b`, and their last digits differ. Prove that the denominator of the given reduced fraction is divisible by two or by five."

Puzzle {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) {a b : ℕ}
    (hab : a % 10 ≠ b % 10) {m n : ℕ} (hn : n ≠ 0) (hmn : m.Coprime n)
    (h : (m : ℚ) / (n : ℚ) = ((a * (10 ^ s - 1) + b : ℕ) : ℚ) /
        ((10 ^ r * (10 ^ s - 1) : ℕ) : ℚ)) :
    2 ∣ n ∨ 5 ∣ n := by
  Hint (hidden := true) "Cross-multiply the two fractions. If the denominator avoids both primes, ask what the cross product forces about the last digit of the other numerator."
  let N := a * (10 ^ s - 1) + b
  let D := 10 ^ r * (10 ^ s - 1)
  have largePower : (10 : ℕ) ≤ 10 ^ s := by
    calc
      10 = 10 ^ 1 := Eq.symm (pow_one 10)
      _ ≤ 10 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  have gap : 0 < 10 ^ s - 1 := by omega
  have dPos : 0 < D := Nat.mul_pos (pow_pos (by norm_num) r) gap
  have nNe : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have dNe : (D : ℚ) ≠ 0 := by exact_mod_cast dPos.ne'
  have crossRat : (m : ℚ) * (D : ℚ) = (N : ℚ) * (n : ℚ) := (div_eq_div_iff nNe dNe).mp h
  have cross : m * D = N * n := by exact_mod_cast crossRat
  have tenPower (k : ℕ) (hk : 1 ≤ k) : (10 : ℕ) ∣ 10 ^ k :=
    dvd_pow_self 10 (Nat.one_le_iff_ne_zero.mp hk)
  have tenD : 10 ∣ D := dvd_mul_of_dvd_left (tenPower r hr) _
  have tenProduct : 10 ∣ N * n := by
    rw [← cross]
    exact dvd_mul_of_dvd_right tenD m
  by_cases hn2 : 2 ∣ n
  · exact Or.inl hn2
  by_cases hn5 : 5 ∣ n
  · exact Or.inr hn5
  exfalso
  have pTwo : (2 : ℕ) ∣ 10 := by decide
  have pFive : (5 : ℕ) ∣ 10 := by decide
  have twoN : 2 ∣ N := (Nat.prime_two.dvd_mul.mp (dvd_trans pTwo tenProduct)).resolve_right hn2
  have fiveN : 5 ∣ N := (Nat.prime_five.dvd_mul.mp (dvd_trans pFive tenProduct)).resolve_right hn5
  have coprime : Nat.Coprime 2 5 := by decide
  have tenN : 10 ∣ N := coprime.mul_dvd_of_dvd_of_dvd twoN fiveN
  have shifted : N + a = a * 10 ^ s + b := by
    have before : 10 ^ s - 1 + 1 = 10 ^ s := Nat.sub_add_cancel (le_trans (by decide) largePower)
    calc
      N + a = a * (10 ^ s - 1 + 1) + b := by
        dsimp [N]
        ring
      _ = _ := by rw [before]
  have tenShifted : 10 ∣ a * 10 ^ s := dvd_mul_of_dvd_right (tenPower s hs) a
  have fromA : (N + a) % 10 = a % 10 := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd tenN, Nat.zero_add, Nat.mod_mod]
  have fromB : (N + a) % 10 = b % 10 := by
    rw [shifted, Nat.add_mod, Nat.mod_eq_zero_of_dvd tenShifted, Nat.zero_add, Nat.mod_mod]
  exact hab (Eq.trans (Eq.symm fromA) fromB)

Conclusion "Avoiding both prime divisors of ten forces the unreduced numerator to be a multiple of ten. Its remainder is instead determined by the two different last digits."

NewTactic «let» «have» «calc» norm_num omega exact_mod_cast rw exact by_cases exfalso decide dsimp ring
NewTheorem pow_one Nat.pow_le_pow_right Nat.mul_pos pow_pos div_eq_div_iff dvd_pow_self
  Nat.one_le_iff_ne_zero dvd_mul_of_dvd_left dvd_mul_of_dvd_right Or.inl Or.inr
  Nat.prime_two Nat.prime_five Nat.Prime.dvd_mul dvd_trans Or.resolve_right
  Nat.Coprime.mul_dvd_of_dvd_of_dvd Nat.sub_add_cancel le_trans Nat.add_mod
  Nat.mod_eq_zero_of_dvd Nat.zero_add Nat.mod_mod Eq.symm Eq.trans
