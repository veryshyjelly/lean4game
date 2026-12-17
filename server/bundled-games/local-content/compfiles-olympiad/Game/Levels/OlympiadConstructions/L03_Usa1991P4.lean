/-
Copyright (c) 2026 pacmanboss256. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pacmanboss256, hillosanation
Adapted for Lean4Game: original instructions and a supporting-line proof using Bernoulli's inequality.
-/
import Game.Puzzle
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

World "OlympiadConstructions"
Level 3

Title "USA 1991, Problem 4: Powers at a weighted mean"
Introduction "The real number `a` is the weighted mean of the positive integers `m` and `n`, with weights `m^m` and `n^n`. Prove that `m^m + n^n ≤ a^m + a^n`."

Puzzle (m n : ℕ) (a : ℝ) (hm : 0 < m) (hn : 0 < n)
    (ha : a = ((m : ℝ)^(m + 1) + (n : ℝ)^(n + 1)) / ((m : ℝ)^m + (n : ℝ)^n)) :
    (m : ℝ)^m + (n : ℝ)^n ≤ a^m + a^n := by
  Hint (hidden := true) "Bound each power using the line tangent at its own integer base. A convenient way to prove the bound is to apply Bernoulli's inequality to the ratio of `a` to that base."
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have ha0 : 0 ≤ a := by
    rw [ha]
    positivity
  have bernoulli (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
      1 + (k : ℝ) * (x - 1) ≤ x ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hg := mul_le_mul_of_nonneg_right ih hx
      have hs := mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (sq_nonneg (x - 1))
      rw [pow_succ, Nat.cast_succ]
      nlinarith only [hg, hs]
  have support (k : ℕ) (hk : 0 < k) :
      (k : ℝ)^k + (k : ℝ)^k * (a - k) ≤ a ^ k := by
    have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
    have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkR
    have hratio : 0 ≤ a / (k : ℝ) := div_nonneg ha0 (le_of_lt hkR)
    have hscale := mul_le_mul_of_nonneg_right (bernoulli (a / (k : ℝ)) hratio k)
      (by positivity : 0 ≤ (k : ℝ)^k)
    have hleft : (1 + (k : ℝ) * (a / (k : ℝ) - 1)) * (k : ℝ)^k =
        (k : ℝ)^k + (k : ℝ)^k * (a - k) := by
      field_simp [hkne] <;> ring
    have hright : (a / (k : ℝ))^k * (k : ℝ)^k = a^k := by
      rw [← mul_pow, div_mul_cancel₀ _ hkne]
    rw [hleft, hright] at hscale
    exact hscale
  have hbalance : a * ((m : ℝ)^m + (n : ℝ)^n) =
      (m : ℝ)^(m + 1) + (n : ℝ)^(n + 1) := by
    have hden : (m : ℝ)^m + (n : ℝ)^n ≠ 0 := by positivity
    rw [ha, div_mul_cancel₀ _ hden]
  rw [pow_succ, pow_succ] at hbalance
  nlinarith only [support m hm, support n hn, hbalance]

Conclusion "The two supporting-line contributions beyond the original powers cancel because the weights defining the mean are exactly the two base powers."

NewTactic «have» exact_mod_cast rw positivity induction simp nlinarith field_simp ring exact
NewTheorem mul_le_mul_of_nonneg_right mul_nonneg Nat.cast_nonneg sq_nonneg pow_succ Nat.cast_succ
  ne_of_gt div_nonneg le_of_lt mul_pow div_mul_cancel₀
