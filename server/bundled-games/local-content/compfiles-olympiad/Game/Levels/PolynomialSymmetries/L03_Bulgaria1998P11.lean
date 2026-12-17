/-
Copyright (c) 2023 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Renshaw, Adam Kurkiewicz
Adapted for Lean4Game: original instructions and a proof isolating the obstruction to four dividing m.
-/
import Game.Puzzle
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

World "PolynomialSymmetries"
Level 3

Title "Bulgaria 1998, Problem 11: Parity from a power"
Introduction "The naturals `m`, `n`, and `A` satisfy `3 * m * A = (m + 3)^n + 1`. Prove that `A` is odd."

Puzzle (m n A : ℕ) (h : 3 * m * A = (m + 3)^n + 1) : Odd A := by
  Hint (hidden := true) "Compare the two sides modulo three. If four divides m, look at the odd part of m and ask what the equation implies about its prime divisors."
  have hn : n ≠ 0 := by
    intro hz
    rw [hz, pow_zero, mul_assoc] at h
    omega
  have hz : (m : ZMod 3)^n + 1 = 0 := by
    have hcast := congrArg (fun a : ℕ => (a : ZMod 3)) h
    push_cast at hcast
    have h3 : (3 : ZMod 3) = 0 := by decide
    rw [h3] at hcast
    simpa using Eq.symm hcast
  have residues : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
  have hmZ : (m : ZMod 3) = 2 := by
    obtain h₀ | h₁ | h₂ := residues (m : ZMod 3)
    · rw [h₀, zero_pow hn] at hz
      exact False.elim ((by decide : (0 : ZMod 3) + 1 ≠ 0) hz)
    · rw [h₁, one_pow] at hz
      exact False.elim ((by decide : (1 : ZMod 3) + 1 ≠ 0) hz)
    · exact h₂
  have hm3 : m % 3 = 2 := by
    rw [← ZMod.val_natCast, hmZ] <;> decide
  have hnOdd : Odd n := by
    apply Nat.not_even_iff_odd.mp
    intro he
    have h2 : (2 : ZMod 3) = -1 := by decide
    rw [hmZ, h2, he.neg_one_pow] at hz
    exact (by decide : (1 : ZMod 3) + 1 ≠ 0) hz
  obtain ⟨k, hk⟩ := hnOdd
  have hmd : m ∣ 3^n + 1 := by
    have hR : m ∣ (m + 3)^n + 1 := ⟨3 * A, by rw [← h]; ring⟩
    have he : (m + 3) ≡ 3 [MOD m] := Nat.add_mod_left m 3
    have hm := (he.pow n).add_right 1
    exact Nat.modEq_zero_iff_dvd.mp
      (Nat.ModEq.trans (Nat.ModEq.symm hm) (Nat.modEq_zero_iff_dvd.mpr hR))
  have h8 : (3^n + 1) % 8 = 4 := by
    rw [hk]
    have hp : (3 : ℕ)^(2 * k + 1) = 9^k * 3 := by
      rw [pow_succ, pow_mul] <;> norm_num
    have h9 : (9 : ℕ)^k % 8 = 1 := by rw [Nat.pow_mod] <;> norm_num
    rw [hp, Nat.add_mod, Nat.mul_mod, h9]
  have findPrime : ∀ s : ℕ, s % 3 = 2 → ∃ p, p.Prime ∧ p ∣ s ∧ p % 3 = 2 := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro hs
      have hs1 : s ≠ 1 := by omega
      obtain ⟨p, hp, q, rfl⟩ := Nat.exists_prime_and_dvd hs1
      by_cases hp3 : p % 3 = 2
      · exact ⟨p, hp, dvd_mul_right p q, hp3⟩
      have hp0 : p % 3 ≠ 0 := by
        intro h0
        rw [Nat.mul_mod, h0] at hs
        simp at hs
      have hp1 : p % 3 = 1 := by omega
      have hq3 : q % 3 = 2 := by
        rw [Nat.mul_mod, hp1] at hs
        omega
      have hq : 0 < q := by omega
      have hlt : q < p * q := by nlinarith only [hp.two_le, hq]
      obtain ⟨r, hr, hrd, hrem⟩ := ih q hlt hq3
      exact ⟨r, hr, hrd.mul_left p, hrem⟩
  have noSquare (p : ℕ) (hp : p.Prime) (hp₂ : p ≠ 2) (hp₃ : p % 3 = 2)
      (z : ZMod p) : z^2 ≠ -3 := by
    letI : Fact p.Prime := ⟨hp⟩
    intro hsquare
    have htwo : (2 : ZMod p) ≠ 0 := by
      intro he
      have he' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast he
      have hd := (ZMod.natCast_eq_zero_iff 2 p).mp he'
      exact hp₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
    let w := (z - 1) / 2
    have hw : (2 : ZMod p) * w = z - 1 := by
      dsimp [w]
      field_simp [htwo] <;> ring
    have hroot : w^2 + w + 1 = 0 := by
      have hfour : (2 : ZMod p) * 2 * (w^2 + w + 1) = 0 := by
        linear_combination (2 * w + 1 + z) * hw + hsquare
      exact (mul_eq_zero.mp hfour).resolve_left (mul_ne_zero htwo htwo)
    have hw₀ : w ≠ 0 := by
      intro he
      rw [he] at hroot
      simp at hroot
    have hw₁ : w ≠ 1 := by
      intro he
      rw [he] at hroot
      have hthree : ((3 : ℕ) : ZMod p) = 0 := by
        push_cast
        linear_combination hroot
      have hd := (ZMod.natCast_eq_zero_iff 3 p).mp hthree
      have heq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd
      omega
    have hcube : w^3 = 1 := by linear_combination (w - 1) * hroot
    have horder := orderOf_eq_prime hcube hw₁
    have hdiv := ZMod.orderOf_dvd_card_sub_one hw₀
    rw [horder] at hdiv
    have hrem := Nat.mod_eq_zero_of_dvd hdiv
    have hb := hp.two_le
    omega
  have hm4 : m % 4 ≠ 0 := by
    intro hmdiv
    obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero hmdiv
    have huOdd : u % 2 = 1 := by
      by_contra hnot
      have htwo : 2 ∣ u := Nat.dvd_of_mod_eq_zero (by omega)
      obtain ⟨v, hv⟩ := htwo
      have hd : (8 : ℕ) ∣ m := ⟨v, by rw [hu, hv]; ring⟩
      have hzero := Nat.mod_eq_zero_of_dvd (Dvd.dvd.trans hd hmd)
      omega
    have hu3 : u % 3 = 2 := by rw [hu] at hm3; omega
    obtain ⟨p, hp, hpu, hp3⟩ := findPrime u hu3
    have hp2 : p ≠ 2 := by
      intro he
      rw [he] at hpu
      have hzero := Nat.mod_eq_zero_of_dvd hpu
      omega
    have hud : u ∣ m := ⟨4, by rw [hu]; ring⟩
    have hpD : p ∣ 3 * (3^n + 1) := (Dvd.dvd.trans hpu (Dvd.dvd.trans hud hmd)).mul_left 3
    have hs : ((3 : ℕ)^(k + 1))^2 + 3 = 3 * (3^n + 1) := by
      have hstep : (k + 1) * 2 = 2 * k + 1 + 1 := by omega
      rw [hk, ← pow_mul, hstep, pow_succ]
      ring
    rw [← hs] at hpD
    have hc : ((((3 : ℕ)^(k + 1))^2 + 3 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hpD
    push_cast at hc
    exact noSquare p hp hp2 hp3 ((3 : ZMod p)^(k + 1)) (by linear_combination hc)
  by_contra hA
  rw [Nat.not_odd_iff_even, Nat.even_iff] at hA
  have htwo : 2 ∣ A := Nat.dvd_of_mod_eq_zero hA
  obtain ⟨r, hr⟩ := htwo
  have hleft : (2 : ℕ) ∣ 3 * m * A := ⟨3 * m * r, by rw [hr]; ring⟩
  have hright := Nat.mod_eq_zero_of_dvd hleft
  rw [h] at hright
  have hm2 : m % 2 = 0 := by
    by_contra hnot
    have he : (m + 3) % 2 = 0 := by omega
    have hd : (m + 3)^n % 2 = 0 := by
      rw [Nat.pow_mod, he, Nat.zero_pow (Nat.pos_of_ne_zero hn), Nat.zero_mod]
    omega
  have hmR : (m + 3) % 4 = 1 := by omega
  have hfour : (4 : ℕ) ∣ 3 * m * A := by
    obtain ⟨s, hs⟩ := Nat.dvd_of_mod_eq_zero hm2
    exact ⟨3 * s * r, by rw [hs, hr]; ring⟩
  have hzero := Nat.mod_eq_zero_of_dvd hfour
  rw [h] at hzero
  have hrem : ((m + 3)^n + 1) % 4 = 2 := by
    rw [Nat.add_mod, Nat.pow_mod, hmR, one_pow] <;> decide
  omega

Conclusion "An odd prime in the odd part of m rules out four dividing m. If A were even, the two sides would then have different remainders modulo four."

NewTactic «have» intro rw omega push_cast simpa decide obtain exact apply induction by_cases simp
  nlinarith «letI» «let» dsimp field_simp ring linear_combination by_contra rfl norm_num
NewTheorem pow_zero mul_assoc congrArg Eq.symm zero_pow False.elim one_pow ZMod.val_natCast
  Nat.not_even_iff_odd Even.neg_one_pow Nat.add_mod_left Nat.ModEq.pow Nat.ModEq.add_right
  Nat.modEq_zero_iff_dvd Nat.ModEq.trans Nat.ModEq.symm pow_succ pow_mul Nat.pow_mod Nat.add_mod
  Nat.mul_mod Nat.strong_induction_on Nat.exists_prime_and_dvd dvd_mul_right Nat.Prime.two_le
  Dvd.dvd.mul_left ZMod.natCast_eq_zero_iff Nat.prime_dvd_prime_iff_eq Nat.prime_two
  mul_eq_zero Or.resolve_left mul_ne_zero Nat.prime_three orderOf_eq_prime
  ZMod.orderOf_dvd_card_sub_one Nat.mod_eq_zero_of_dvd Nat.dvd_of_mod_eq_zero Dvd.dvd.trans
  Nat.not_odd_iff_even Nat.even_iff Nat.zero_pow Nat.pos_of_ne_zero Nat.zero_mod
