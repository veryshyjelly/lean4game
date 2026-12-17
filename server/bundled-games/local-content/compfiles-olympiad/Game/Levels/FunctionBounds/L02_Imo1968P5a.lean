/-
Copyright (c) 2023 David Renshaw. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Renshaw
Adapted for Lean4Game: expanded hypotheses, original instructions, and a proof by comparing squares.
-/
import Game.Levels.FunctionBounds.L01_Imo1972P5
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Ring.Periodic

World "FunctionBounds"
Level 2
Title "IMO 1968, Problem 5a: A repeated square-root step"

Introduction "A positive shift transforms every value of `f` by the square-root rule below. The other hypothesis says the radicand is nonnegative everywhere. Prove that some positive shift leaves `f` unchanged."

Puzzle (f : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (hf : ∀ x, (f x)^2 ≤ f x ∧ f (x + a) = 1/2 + Real.sqrt (f x - (f x)^2)) :
    ∃ b, 0 < b ∧ f.Periodic b := by
  Hint (hidden := true) "Every input is a shifted input. First bound all function values below by one half, then compare squares after two shifts."
  have lower (x : ℝ) : 1/2 ≤ f x := by
    have step := (hf (x - a)).2
    rw [sub_add_cancel] at step
    linarith [Real.sqrt_nonneg (f (x - a) - (f (x - a))^2)]
  have squareStep (x : ℝ) : (f (x + a) - 1/2)^2 = f x - (f x)^2 := by
    rw [(hf x).2, add_sub_cancel_left]
    exact Real.sq_sqrt (sub_nonneg.mpr (hf x).1)
  refine ⟨a + a, by linarith, ?_⟩
  intro x
  rw [← add_assoc]
  have squares : (f (x + a + a) - 1/2)^2 = (f x - 1/2)^2 := by
    linarith only [squareStep x, squareStep (x + a)]
  have distances := (sq_eq_sq₀ (sub_nonneg.mpr (lower (x + a + a)))
    (sub_nonneg.mpr (lower x))).mp squares
  linarith only [distances]

Conclusion "The shifted values are all on the same side of one half. Two applications preserve the squared distance from one half, so they preserve the value itself."

NewTactic intro exact refine
NewTheorem sub_add_cancel Real.sqrt_nonneg add_sub_cancel_left Real.sq_sqrt sub_nonneg add_assoc
  sq_eq_sq₀
