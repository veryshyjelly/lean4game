/-
Copyright (c) 2026 pacmanboss256. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pacmanboss256, hillosanation
Adapted for Lean4Game: original instructions and a proof by integer residue bounds.
-/
import Game.Puzzle
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

World "FloorBounds"
Level 1

Title "USA 1975, Problem 1a: Two floors against two"
Introduction "Take nonnegative real numbers `x` and `y`. Compare rounding down the two mixed expressions `3 * x + y` and `3 * y + x` with rounding down `5 * x` and `5 * y`. Prove that the first pair has the smaller or equal sum."

Puzzle (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ⌊3 * x + y⌋ + ⌊3 * y + x⌋ ≤ ⌊5 * x⌋ + ⌊5 * y⌋ := by
  Hint (hidden := true) "Subtract the integer parts of `x` and `y` first. How many possibilities are left for each floor after multiplying its fractional part by five?"
  let a : ℤ := ⌊5 * x⌋ - 5 * ⌊x⌋
  let b : ℤ := ⌊5 * y⌋ - 5 * ⌊y⌋
  let c : ℤ := ⌊3 * x + y⌋ - 3 * ⌊x⌋ - ⌊y⌋
  let d : ℤ := ⌊3 * y + x⌋ - 3 * ⌊y⌋ - ⌊x⌋
  have bounds (z : ℝ) : 0 ≤ ⌊5 * z⌋ - 5 * ⌊z⌋ ∧ ⌊5 * z⌋ - 5 * ⌊z⌋ < 5 := by
    constructor
    · have hz : 5 * ⌊z⌋ ≤ ⌊5 * z⌋ := by
        apply Int.le_floor.mpr
        push_cast
        linarith [Int.floor_le z]
      omega
    · have hz : ⌊5 * z⌋ ≤ 5 * ⌊z⌋ + 4 := by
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
    linarith [Int.floor_le (3 * x + y), Int.lt_floor_add_one (5 * x), Int.lt_floor_add_one (5 * y)]
  have hd : 5 * d < 3 * b + a + 4 := by
    apply (Int.cast_lt (R := ℝ)).mp
    dsimp [a, b, d]
    push_cast
    linarith [Int.floor_le (3 * y + x), Int.lt_floor_add_one (5 * y), Int.lt_floor_add_one (5 * x)]
  have hab : c + d ≤ a + b := by
    interval_cases a <;> interval_cases b <;> omega
  have hx0 := Int.floor_nonneg.mpr hx
  have hy0 := Int.floor_nonneg.mpr hy
  dsimp [a, b, c, d] at hab
  omega

Conclusion "The fractional parts give a small integer calculation; the integer parts can only increase the advantage of the two floors on the right."

NewTactic «let» «have» constructor apply push_cast linarith omega obtain change dsimp interval_cases
NewTheorem Int.le_floor Int.floor_le Int.floor_le_iff Int.lt_floor_add_one Int.cast_lt Int.floor_nonneg
