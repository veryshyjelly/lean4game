/-
Copyright (c) 2023 David Renshaw. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Renshaw
Adapted for Lean4Game: original instructions and an induction over pairs in the alternating sum.
-/
import Game.Puzzle
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

World "CountingAndRecurrences"
Level 3

Title "IMO 1979, Problem 1: An alternating sum of reciprocals"
Introduction "Write the alternating sum from `1` through `1 / 1319` as `p / q` with positive integer numerator and denominator. Prove that `1979` divides `p`. The fraction need not be in lowest terms."

Puzzle (p q : ℤ) (hp : 0 < p) (hq : 0 < q)
    (h : (p : ℚ) / q = ∑ i ∈ Finset.range 1319, (-1 : ℚ)^i / (i + 1)) :
    1979 ∣ p := by
  Hint (hidden := true) "First cancel the even-denominator terms against an ordinary harmonic sum. Then try pairing the smallest remaining denominator with the largest one."
  let H (n : ℕ) := ∑ i ∈ Finset.range n, 1 / ((i : ℚ) + 1)
  let A (n : ℕ) := ∑ i ∈ Finset.range n, (-1 : ℚ)^i / ((i : ℚ) + 1)
  have hH (n : ℕ) : H (n + 1) = H n + 1 / ((n : ℚ) + 1) := by
    simp only [H, Finset.sum_range_succ]
  have hA (n : ℕ) : A (n + 1) = A n + (-1 : ℚ)^n / ((n : ℚ) + 1) := by
    simp only [A, Finset.sum_range_succ]
  have hpositive (n : ℕ) : (-1 : ℚ)^(2 * n) = 1 := by
    rw [pow_mul] <;> norm_num
  have hnegative (n : ℕ) : (-1 : ℚ)^(2 * n + 1) = -1 := by
    rw [pow_succ, hpositive] <;> norm_num
  have heven (n : ℕ) : A (2 * n) = H (2 * n) - H n := by
    induction n with
    | zero => simp [A, H]
    | succ n ih =>
      have hs : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
      calc
        A (2 * (n + 1)) = A (2 * n) +
            1 / (2 * (n : ℚ) + 1) - 1 / (2 * (n : ℚ) + 2) := by
          rw [hs, hA, hA, hnegative, hpositive]
          push_cast
          ring
        _ = H (2 * (n + 1)) - H (n + 1) := by
          rw [ih, hs, hH, hH, hH]
          push_cast
          field_simp <;> ring
  have ha : A 1319 = H 1319 - H 659 := by
    change A (2 * 659 + 1) = H (2 * 659 + 1) - H 659
    rw [hA, heven, hpositive, hH (2 * 659)]
    ring
  let R (i : ℕ) := 1 / (((660 + i : ℕ) : ℚ))
  have htail : H 1319 - H 659 = ∑ i ∈ Finset.range 660, R i := by
    change (∑ i ∈ Finset.range (659 + 660), 1 / ((i : ℚ) + 1)) -
      (∑ i ∈ Finset.range 659, 1 / ((i : ℚ) + 1)) = _
    rw [Finset.sum_range_add, add_sub_cancel_left]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [R]
    push_cast
    ring
  let d (i : ℕ) := (660 + i) * (1319 - i)
  have hd (i : ℕ) (hi : i < 330) : 0 < d i := by
    dsimp [d]
    exact Nat.mul_pos (by omega) (by omega)
  have hpairs : (∑ i ∈ Finset.range 660, R i) =
      1979 * ∑ i ∈ Finset.range 330, 1 / (d i : ℚ) := by
    change (∑ i ∈ Finset.range (330 + 330), R i) = _
    rw [Finset.sum_range_add, ← Finset.sum_range_reflect (fun i => R (330 + i)) 330,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hil := Finset.mem_range.mp hi
    have he : 660 + (330 + (330 - 1 - i)) = 1319 - i := by omega
    have hib : i ≤ 1319 := by omega
    dsimp [R, d]
    rw [he]
    push_cast [Nat.cast_sub hib]
    have hiQ : (i : ℚ) < 330 := by exact_mod_cast hil
    have h₁ : (660 : ℚ) + (i : ℚ) ≠ 0 := by positivity
    have h₂ : (1319 : ℚ) - (i : ℚ) ≠ 0 := by
      intro hz
      linarith only [hiQ, hz]
    field_simp [h₁, h₂] <;> ring
  have hpq : (p : ℚ) / q = 1979 * ∑ i ∈ Finset.range 330, 1 / (d i : ℚ) :=
    Eq.trans h (Eq.trans ha (Eq.trans htail hpairs))
  let D := ∏ i ∈ Finset.range 330, d i
  have hprime : Nat.Prime 1979 := by norm_num
  have hnot : ¬ 1979 ∣ D := by
    apply Prime.not_dvd_finsetProd (Nat.prime_iff.mp hprime)
    intro i hi hdiv
    have hil := Finset.mem_range.mp hi
    obtain hdiv | hdiv := (Nat.Prime.dvd_mul hprime).mp hdiv
    · have hbound := Nat.le_of_dvd (by omega : 0 < 660 + i) hdiv
      omega
    · have hbound := Nat.le_of_dvd (by omega : 0 < 1319 - i) hdiv
      omega
  let other (i : ℕ) := ∏ j ∈ (Finset.range 330).erase i, d j
  let N := ∑ i ∈ Finset.range 330, other i
  have hclear : (D : ℚ) * (∑ i ∈ Finset.range 330, 1 / (d i : ℚ)) = (N : ℚ) := by
    dsimp [N]
    rw [Finset.mul_sum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hsplit : (D : ℚ) = (other i : ℚ) * (d i : ℚ) := by
      exact_mod_cast Eq.symm (Finset.prod_erase_mul _ d hi)
    rw [hsplit]
    have hdpos : 0 < (d i : ℚ) := by exact_mod_cast hd i (Finset.mem_range.mp hi)
    field_simp [ne_of_gt hdpos] <;> ring
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hq
  have hmult := (div_eq_iff hq0).mp hpq
  have heq : (p : ℚ) * (D : ℚ) = 1979 * (q : ℚ) * (N : ℚ) := by
    calc
      _ = 1979 * (q : ℚ) * ((D : ℚ) * (∑ i ∈ Finset.range 330, 1 / (d i : ℚ))) := by
        rw [hmult]
        ring
      _ = _ := by rw [hclear]
  obtain ⟨p', rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hp)
  obtain ⟨q', rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hq)
  have hnat : p' * D = 1979 * q' * N := by exact_mod_cast heq
  have hprod : 1979 ∣ p' * D := ⟨q' * N, by simpa only [Nat.mul_assoc] using hnat⟩
  have hcop := (Nat.Prime.coprime_iff_not_dvd hprime).mpr hnot
  exact Int.ofNat_dvd.mpr ((Nat.Coprime.dvd_mul_right hcop).mp hprod)

Conclusion "The paired reciprocals introduce the same prime in every numerator. Clearing the common denominator leaves that prime dividing the numerator of the original fraction."

NewTactic «let» «have» simp rw norm_num induction «calc» omega push_cast ring field_simp
  change apply intro dsimp exact positivity linarith exact_mod_cast obtain simpa rfl
NewTheorem Finset.sum_range_succ pow_mul pow_succ Finset.sum_range_add add_sub_cancel_left
  Finset.sum_congr Eq.refl Nat.mul_pos Finset.sum_range_reflect Finset.sum_add_distrib Finset.mul_sum
  Finset.mem_range Nat.cast_sub Eq.trans Prime.not_dvd_finsetProd Nat.prime_iff Nat.Prime.dvd_mul
  Nat.le_of_dvd Nat.cast_sum Eq.symm Finset.prod_erase_mul ne_of_gt div_eq_iff
  Int.eq_ofNat_of_zero_le le_of_lt Nat.mul_assoc Nat.Prime.coprime_iff_not_dvd
  Int.ofNat_dvd Nat.Coprime.dvd_mul_right
