/-
Copyright (c) 2024 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InternLM-MATH LEAN Formalizer v0.1, Aristotle-Harmonic, David Renshaw
Adapted for Lean4Game: original instructions and local identities for the exponents.
-/
import Game.Puzzle
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

World "CountingAndRecurrences"
Level 2

Title "IMO 1976, Problem 6: The floor of a recurrence"
Introduction "A real sequence starts at two and five halves. To get each later term, multiply the previous term by (the square of the term before it minus two), then subtract five halves. For every positive index, prove the stated formula for the greatest integer below or equal to the term."

Puzzle (u : ℕ → ℝ) (h₀ : u 0 = 2) (h₁ : u 1 = 5 / 2)
    (h₂ : ∀ n, u (n + 2) = u (n + 1) * ((u n) ^ 2 - 2) - u 1) :
    ∀ n > 0, ⌊u n⌋ = (2 : ℝ) ^ (((2 : ℝ)^n - (-1 : ℝ)^n) / 3) := by
  Hint (hidden := true) "The identity for the square of a number plus its reciprocal suggests proving a formula for the whole term before taking its floor."
  let e (n : ℕ) := ((2 : ℝ)^n - (-1 : ℝ)^n) / 3
  let t (z : ℝ) := (2 : ℝ)^z
  have ht (x y : ℝ) : t x * t y = t (x + y) :=
    Eq.symm (Real.rpow_add (by norm_num : (0 : ℝ) < 2) x y)
  have htz : t 0 = 1 := by norm_num [t]
  have expand (x y : ℝ) :
      (t x + t (-x)) * ((t y + t (-y))^2 - 2) =
        t (x + 2 * y) + t (-(x + 2 * y)) + t (x - 2 * y) + t (-(x - 2 * y)) := by
    have hprod : t y * t (-y) = 1 := by rw [ht, add_neg_cancel, htz]
    have hsquare : (t y + t (-y))^2 - 2 = t (2 * y) + t (-(2 * y)) := by
      calc
        _ = t y * t y + t (-y) * t (-y) := by nlinarith only [hprod]
        _ = _ := by
          rw [ht, ht]
          have hpositive : y + y = 2 * y := by ring
          have hnegative : -y + -y = -(2 * y) := by ring
          rw [hpositive, hnegative]
    rw [hsquare, mul_add, add_mul, add_mul, ht, ht, ht, ht]
    have h1 : x + -(2 * y) = x - 2 * y := by ring
    have h2 : -x + 2 * y = -(x - 2 * y) := by ring
    have h3 : -x + -(2 * y) = -(x + 2 * y) := by ring
    rw [h1, h2, h3]
    ring
  have hsum (n : ℕ) : e (n + 2) = e (n + 1) + 2 * e n := by
    dsimp [e]
    simp only [pow_succ _ (n + 1), pow_succ _ n]
    ring
  have hdifference (n : ℕ) : e (n + 1) - 2 * e n = (-1 : ℝ)^n := by
    dsimp [e]
    simp only [pow_succ _ n]
    ring
  have hconstant (n : ℕ) : t (e (n + 1) - 2 * e n) + t (-(e (n + 1) - 2 * e n)) = 5 / 2 := by
    rw [hdifference]
    obtain h | h := neg_one_pow_eq_or ℝ n <;> norm_num [h, t, Real.rpow_neg]
  have hclosed : ∀ n, u n = t (e n) + t (-(e n)) := by
    refine Nat.twoStepInduction ?_ ?_ ?_
    · rw [h₀]
      norm_num [e, t]
    · rw [h₁]
      norm_num [e, t, Real.rpow_neg]
    · intro n hu hv
      rw [h₂, hu, hv, expand, ← hsum, add_assoc, hconstant, h₁]
      ring
  intro n hn
  have hdiv : (3 : ℤ) ∣ (2 : ℤ)^n - (-1 : ℤ)^n := by
    have h := sub_dvd_pow_sub_pow (2 : ℤ) (-1) n
    norm_num at h ⊢
    exact h
  obtain ⟨j, hj⟩ := hdiv
  have hreal : (2 : ℝ)^n - (-1 : ℝ)^n = 3 * (j : ℝ) := by exact_mod_cast hj
  have he : e n = (j : ℝ) := by
    dsimp [e]
    linarith only [hreal]
  have hpositive : 0 < e n := by
    have hpow : (2 : ℝ) ≤ (2 : ℝ)^n := by
      calc
        _ = (2 : ℝ)^1 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    have hsign : (-1 : ℝ)^n ≤ 1 := by
      obtain h | h := neg_one_pow_eq_or ℝ n <;> norm_num [h]
    dsimp [e]
    linarith only [hpow, hsign]
  have hjpos : 0 < j := by
    rw [he] at hpositive
    exact_mod_cast hpositive
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hjpos)
  let z : ℤ := (2 : ℤ)^m
  have hmain : t (e n) = (z : ℝ) := by
    rw [he]
    simp [t, z, Real.rpow_natCast]
  have hrem₀ : 0 ≤ t (-(e n)) := Real.rpow_nonneg (by norm_num) _
  have hrem₁ : t (-(e n)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hpositive)
  have hfloor : ⌊u n⌋ = z := by
    apply Int.floor_eq_iff.mpr
    rw [hclosed n, hmain]
    constructor <;> linarith only [hrem₀, hrem₁]
  change (⌊u n⌋ : ℝ) = t (e n)
  rw [hfloor, hmain]

Conclusion "Each term is the sum of two reciprocal powers of two. At positive indices the first is an integer and the second lies strictly between zero and one."

NewTactic «let» «have» norm_num rw «calc» nlinarith ring dsimp simp obtain refine intro exact
  exact_mod_cast linarith omega apply constructor change rfl
NewTheorem Eq.symm Real.rpow_add add_neg_cancel pow_succ neg_one_pow_eq_or Real.rpow_neg
  Nat.twoStepInduction add_assoc sub_dvd_pow_sub_pow pow_le_pow_right₀ Int.eq_ofNat_of_zero_le
  le_of_lt Real.rpow_natCast Real.rpow_nonneg Real.rpow_lt_one_of_one_lt_of_neg neg_neg_of_pos
  Int.floor_eq_iff mul_add add_mul
