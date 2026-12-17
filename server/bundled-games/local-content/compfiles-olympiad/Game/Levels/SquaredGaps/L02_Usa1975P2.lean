/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdelmouksit Sagueni
Adapted for Lean4Game: original instructions and a squared-norm proof.
-/
import Game.Levels.SquaredGaps.L01_Imo1984P1
import Mathlib.Analysis.InnerProductSpace.Basic

World "SquaredGaps"
Level 2

Title "USA 1975, Problem 2: Four cross distances"
Introduction "For two pairs of vectors, add the four squared distances between vectors from different pairs. Show that this sum is at least the sum of the two squared distances within the pairs."

Puzzle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A B C D : E) :
    ‖A - C‖ ^ 2 + ‖B - D‖ ^ 2 + ‖A - D‖ ^ 2 + ‖B - C‖ ^ 2 ≥
      ‖A - B‖ ^ 2 + ‖C - D‖ ^ 2 := by
  Hint (hidden := true) "Compare the difference of the two sides to the squared norm of `(A + B) - (C + D)`."
  have h := sq_nonneg ‖(A + B) - (C + D)‖
  simp only [norm_sub_sq_real, norm_add_sq_real, inner_add_left, inner_add_right] at h ⊢
  linarith only [h]

Conclusion "The gap is exactly the squared norm of the difference of the two pair sums."

NewTactic simp
NewTheorem norm_sub_sq_real norm_add_sq_real inner_add_left inner_add_right
