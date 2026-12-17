/-
Copyright (c) 2023 David Renshaw. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Renshaw
Adapted for Lean4Game: original instructions and an induction on symmetric sums.
-/
import Game.Levels.FunctionBounds.L03_Imo2011P3
import Mathlib.Algebra.Order.Archimedean.Basic

World "FunctionBounds"
Level 4
Title "USA 2000, Problem 1: Too far below the midpoint"

Introduction "Can the value of `f` at every midpoint lie below the mean of its endpoint values by at least the distance between the endpoints? Prove that no real-valued function has this property."

Puzzle : ¬∃ f : ℝ → ℝ,
    ∀ x y : ℝ, f ((x + y) / 2) + |x - y| ≤ (f x + f y) / 2 := by
  Hint (hidden := true) "Pair each input with its negative. Seek a lower bound on the sum of the two values that improves each time you apply the rule at half the distance from zero."
  intro impossible
  obtain ⟨f, hf⟩ := impossible
  have growth (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
      2 * f 0 + 4 * (n : ℝ) * x ≤ f x + f (-x) := by
    induction n generalizing x with
    | zero =>
      have middle := hf x (-x)
      rw [add_neg_cancel, zero_div] at middle
      have nonnegative := abs_nonneg (x - (-x))
      push_cast
      linarith
    | succ n ih =>
      have right := hf x 0
      have left := hf (-x) 0
      rw [add_zero, sub_zero, abs_of_nonneg hx] at right
      rw [add_zero, sub_zero, abs_neg, abs_of_nonneg hx, neg_div] at left
      have half := ih (x / 2) (by linarith)
      push_cast
      linarith only [left, right, half]
  obtain ⟨n, hn⟩ := exists_nat_gt (f 1 + f (-1) - 2 * f 0)
  have h := growth n 1 (by linarith)
  have nonnegative : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

Conclusion "The symmetric sum at distance one would have to exceed an unbounded sequence of lower bounds, even though the sum is a fixed real number."

NewTactic induction push_cast
NewTheorem add_neg_cancel zero_div abs_nonneg add_zero sub_zero abs_of_nonneg abs_neg neg_div
  exists_nat_gt Nat.cast_nonneg
