/-
Copyright (c) 2023 David Renshaw. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Renshaw
Adapted for Lean4Game: original instructions and a proof using a reduced polynomial expression.
-/
import Game.Puzzle
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

World "DivisorCounting"
Level 2

Title "Hungary 1998, Problem 6: A sum of ninety-nine squares"
Introduction "Take any ninety-nine consecutive integers and sum their squares. Prove that the result is unequal to an integer raised to any natural exponent greater than one."

Puzzle (x y : ℤ) (z : ℕ) (hz : 1 < z) :
    (∑ i ∈ Finset.range 99, (x + i + 1) ^ 2) ≠ y ^ z := by
  Hint (hidden := true) "Expand the squares and reduce the resulting polynomial modulo nine. Compare that divisibility with the divisibility of a power whose base is a multiple of three."
  have sums (k : ℕ) :
      2 * (∑ i ∈ Finset.range k, ((i : ℤ) + 1)) = (k : ℤ) * ((k : ℤ) + 1) ∧
        6 * (∑ i ∈ Finset.range k, ((i : ℤ) + 1) ^ 2) =
          (k : ℤ) * ((k : ℤ) + 1) * (2 * (k : ℤ) + 1) := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      constructor
      · rw [Finset.sum_range_succ, Nat.cast_succ, mul_add, ih.1]
        ring
      · rw [Finset.sum_range_succ, Nat.cast_succ, mul_add, ih.2]
        ring
  have linear : (∑ i ∈ Finset.range 99, ((i : ℤ) + 1)) = 4950 := by
    have h := (sums 99).1
    omega
  have constant : (∑ i ∈ Finset.range 99, ((i : ℤ) + 1) ^ 2) = 328350 := by
    have h := (sums 99).2
    omega
  have fixed : (∑ _i ∈ Finset.range 99, x ^ 2) = 99 * x ^ 2 := by norm_num
  have expand : (∑ i ∈ Finset.range 99, (x + i + 1) ^ 2) =
      99 * x ^ 2 + 9900 * x + 328350 := by
    calc
      _ = ∑ i ∈ Finset.range 99, (x ^ 2 + (2 * x) * ((i : ℤ) + 1) + ((i : ℤ) + 1) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 99 * x ^ 2 + 9900 * x + 328350 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, fixed, ← Finset.mul_sum, linear, constant]
        ring
  intro equality
  have divides : (3 : ℤ) ∣ y ^ z := by
    refine ⟨33 * x ^ 2 + 3300 * x + 109450, ?_⟩
    rw [← equality, expand]
    ring
  obtain ⟨k, hk⟩ := Prime.dvd_of_dvd_pow Int.prime_three divides
  obtain ⟨m, hm⟩ : ∃ m : ℕ, z = m + 2 := ⟨z - 2, by omega⟩
  have nine : (9 : ℤ) ∣ y ^ z := by
    refine ⟨k ^ 2 * y ^ m, ?_⟩
    rw [hm, pow_add, hk]
    ring
  obtain ⟨t, ht⟩ := nine
  rw [← equality, expand] at ht
  omega

Conclusion "The sum is divisible by three but leaves remainder three modulo nine. An integer power with exponent at least two cannot have that divisibility."

NewTactic «have» induction constructor norm_num «calc» apply intro ring rw refine obtain omega
NewTheorem Finset.sum_range_succ Nat.cast_succ mul_add Finset.sum_congr Finset.sum_add_distrib Finset.mul_sum Prime.dvd_of_dvd_pow
  Int.prime_three pow_add
