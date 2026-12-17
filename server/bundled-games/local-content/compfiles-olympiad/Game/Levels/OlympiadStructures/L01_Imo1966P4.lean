/-
Copyright (c) 2024 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pedro Duailibe
Adapted for Lean4Game: original instructions and a local proof of the cotangent increment.
-/
import Game.Puzzle
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

World "OlympiadStructures"
Level 1

Title "IMO 1966, Problem 4: A cotangent telescope"
Introduction "Sum the reciprocals of the sines of the first `n` successive doubles of an angle `x`. Prove that the sum is the difference between the cotangents at the initial and final angles. The hypothesis excludes integer multiples of π divided by any power of two."

Puzzle (n : ℕ) (x : ℝ) (hx : ∀ t : ℕ, ∀ k : ℤ, x ≠ k * Real.pi / 2 ^ t) :
    ∑ i ∈ Finset.range n, 1 / Real.sin (2 ^ (i + 1) * x) =
      Real.cot x - Real.cot (2 ^ n * x) := by
  Hint (hidden := true) "Compare the cotangents at consecutive doubled angles. The double-angle formulas let you express their difference as a single reciprocal."
  have sine (i : ℕ) : Real.sin (2 ^ i * x) ≠ 0 := by
    intro hz
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hz
    apply hx i k
    rw [eq_div_iff (pow_ne_zero i two_ne_zero), mul_comm, ← hk]
  have doubling (i : ℕ) : (2 : ℝ) ^ (i + 1) * x = 2 * (2 ^ i * x) := by
    rw [pow_succ', mul_assoc]
  have step (i : ℕ) :
      1 / Real.sin (2 ^ (i + 1) * x) =
        Real.cot (2 ^ i * x) - Real.cot (2 ^ (i + 1) * x) := by
    have cosine : Real.cos (2 ^ i * x) ≠ 0 := by
      intro hz
      have hn := sine (i + 1)
      rw [doubling, Real.sin_two_mul, hz] at hn
      exact hn (by simp)
    rw [doubling, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
      Real.sin_two_mul, Real.cos_two_mul]
    field_simp [sine i, cosine] <;> nlinarith only [Real.sin_sq_add_cos_sq (2 ^ i * x)]
  induction n with
  | zero => rw [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, sub_self]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, step]
    ring

Conclusion "The cotangent at each intermediate angle appears once with each sign, leaving only the two endpoint values."

NewTactic «have» intro obtain apply rw exact simp field_simp nlinarith induction ring
NewTheorem Real.sin_eq_zero_iff eq_div_iff pow_ne_zero two_ne_zero mul_comm pow_succ'
  mul_assoc Real.sin_two_mul Real.cot_eq_cos_div_sin Real.cos_two_mul
  Real.sin_sq_add_cos_sq Finset.range_zero Finset.sum_empty pow_zero one_mul
  sub_self Finset.sum_range_succ
