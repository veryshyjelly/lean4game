/-
Copyright (c) 2024 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hongyu Ouyang
Adapted for Lean4Game: original instructions and a binomial base case with a factorial recurrence.
-/
import Game.Levels.Divisibility.L04_Imo1986P1
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Rify

open scoped Nat

World "Divisibility"
Level 5

Title "IMO 1972, Problem 3: A factorial ratio"
Introduction "For any two natural numbers `m` and `n`, prove that the product of the factorials of `m`, `n`, and `m + n` divides the product of the factorials of `2 * m` and `2 * n`."

/-- Multiplying a binomial coefficient by the two complementary factorials recovers the full factorial. -/
TheoremDoc Nat.choose_mul_factorial_mul_factorial as "Nat.choose_mul_factorial_mul_factorial"

Puzzle (m n : ℕ) : m ! * n ! * (m + n)! ∣ (2 * m)! * (2 * n)! := by
  Hint (hidden := true) "The base case is a central binomial coefficient. Write `F(m,n)` for the factorial ratio and compare `F(m,n+1)` with `4 * F(m,n) - F(m+1,n)`."
  let F (m n : ℕ) := ((2 * m)! * (2 * n)!) / (m ! * n ! * (m + n)!)
  induction n generalizing m with
  | zero =>
    use Nat.choose (2*m) m
    have hb := Nat.choose_mul_factorial_mul_factorial (n := 2*m) (k := m) (by omega)
    have hm : 2*m-m = m := by omega
    rw [hm] at hb
    simp only [mul_zero, Nat.factorial_zero, mul_one, add_zero]
    rw [← hb]
    ring
  | succ n ih =>
    zify
    use 4 * (F m n : ℤ) - (F (m+1) n : ℤ)
    rify
    dsimp only [F]
    rw [Nat.cast_div (ih m) (by positivity), Nat.cast_div (ih (m+1)) (by positivity)]
    have hn : 2 * (n+1) = (2*n).succ.succ := by omega
    have hs : m + (n+1) = (m+n).succ := by omega
    have hm : 2 * (m+1) = (2*m).succ.succ := by omega
    have ht : m+1+n = (m+n).succ := by omega
    rw [hn, hs, hm, ht]
    simp only [Nat.factorial_succ]
    push_cast
    field_simp
    ring

Conclusion "The recurrence expresses each ratio as an integer linear combination of two ratios from the preceding row. The binomial coefficients supply the initial row."

NewTactic «let» induction zify rify dsimp push_cast field_simp positivity
NewTheorem Nat.choose_mul_factorial_mul_factorial Nat.cast_div Nat.factorial_succ Nat.factorial_zero
  Nat.mul_zero mul_one add_zero
