/-
Copyright (c) 2026 pacmanboss256. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pacmanboss256, hillosanation
Adapted for Lean4Game: original instructions and a proof via prime factorization.
-/
import Game.Levels.FloorBounds.L01_Usa1975P1a
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Positivity

open scoped Nat BigOperators

World "FloorBounds"
Level 2

Title "USA 1975, Problem 1b: A factorial quotient"
Introduction "For natural numbers `m` and `n`, show that `(5 * m)! * (5 * n)!` is divisible by the product of `m!`, `n!`, `(3 * m + n)!`, and `(3 * n + m)!`. The Lean statement also covers zero inputs."

Puzzle (m n : ℕ) : (m ! * n ! * (3*m+n) ! * (3*n+m) !) ∣ ((5*m)! * (5*n)!) := by
  Hint (hidden := true) "Compare prime exponents using Legendre's formula. For part (a), keep the integer parts of `x` and `y` in the lower bound instead of discarding them."
  have floors (x y : ℝ) : ⌊x⌋ + ⌊y⌋ + ⌊3*x+y⌋ + ⌊3*y+x⌋ ≤ ⌊5*x⌋ + ⌊5*y⌋ := by
    let a : ℤ := ⌊5*x⌋ - 5 * ⌊x⌋
    let b : ℤ := ⌊5*y⌋ - 5 * ⌊y⌋
    let c : ℤ := ⌊3*x+y⌋ - 3 * ⌊x⌋ - ⌊y⌋
    let d : ℤ := ⌊3*y+x⌋ - 3 * ⌊y⌋ - ⌊x⌋
    have bounds (z : ℝ) : 0 ≤ ⌊5*z⌋ - 5 * ⌊z⌋ ∧ ⌊5*z⌋ - 5 * ⌊z⌋ < 5 := by
      constructor
      · have hz : 5 * ⌊z⌋ ≤ ⌊5*z⌋ := by
          apply Int.le_floor.mpr
          push_cast
          linarith [Int.floor_le z]
        omega
      · have hz : ⌊5*z⌋ ≤ 5 * ⌊z⌋ + 4 := by
          apply Int.floor_le_iff.mpr
          push_cast
          linarith [Int.lt_floor_add_one z]
        omega
    obtain ⟨ha0, ha5⟩ := bounds x
    obtain ⟨hb0, hb5⟩ := bounds y
    change 0 ≤ a at ha0
    change a < 5 at ha5
    change 0 ≤ b at hb0
    change b < 5 at hb5
    have hc : 5 * c < 3 * a + b + 4 := by
      apply (Int.cast_lt (R := ℝ)).mp
      dsimp [a, b, c]
      push_cast
      linarith [Int.floor_le (3*x+y), Int.lt_floor_add_one (5*x), Int.lt_floor_add_one (5*y)]
    have hd : 5 * d < 3 * b + a + 4 := by
      apply (Int.cast_lt (R := ℝ)).mp
      dsimp [a, b, d]
      push_cast
      linarith [Int.floor_le (3*y+x), Int.lt_floor_add_one (5*y), Int.lt_floor_add_one (5*x)]
    have hab : c + d ≤ a + b := by
      interval_cases a <;> interval_cases b <;> omega
    dsimp [a, b, c, d] at hab
    omega
  have quotients (k : ℕ) : m/k + n/k + (3*m+n)/k + (3*n+m)/k ≤ (5*m)/k + (5*n)/k := by
    have h := floors ((m : ℝ)/k) ((n : ℝ)/k)
    have mixed (u v : ℕ) : 3 * ((u : ℝ)/k) + (v : ℝ)/k = ((3*u+v : ℕ) : ℝ)/k := by
      push_cast
      rw [← mul_div_assoc, ← add_div]
    have scaled (u : ℕ) : 5 * ((u : ℝ)/k) = ((5*u : ℕ) : ℝ)/k := by
      push_cast
      rw [mul_div_assoc]
    rw [mixed, mixed, scaled, scaled] at h
    simp only [Int.floor_div_natCast, Int.floor_natCast] at h
    exact_mod_cast h
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  intro p
  by_cases hp : Nat.Prime p
  · let b := Nat.log p (5 * (m+n)) + 1
    have legendre (s : ℕ) (hs : s ≤ 5 * (m+n)) :
        s.factorial.factorization p = ∑ i ∈ Finset.Ico 1 b, s / p^i := by
      apply Nat.factorization_factorial hp
      have h := Nat.log_mono_right (b := p) hs
      dsimp [b]
      omega
    repeat rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply]
    rw [legendre m (by omega), legendre n (by omega), legendre (3*m+n) (by omega),
      legendre (3*n+m) (by omega), legendre (5*m) (by omega), legendre (5*n) (by omega)]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => quotients (p^i)
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

Conclusion "The strengthened floor bound compares each pair of contributions to Legendre's sums. Comparing all prime exponents gives the divisibility."

NewTactic exact_mod_cast intro by_cases rw simp positivity exact «repeat»
NewTheorem mul_div_assoc add_div Int.floor_div_natCast
  Int.floor_natCast Nat.factorization_le_iff_dvd Nat.factorization_factorial Nat.log_mono_right
  Nat.factorization_mul Finsupp.add_apply Finset.sum_add_distrib Finset.sum_le_sum
  Nat.factorization_eq_zero_of_not_prime
