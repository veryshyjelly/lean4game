/-
Copyright (c) 2023 David Renshaw. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Renshaw
Adapted for Lean4Game: original instructions and a product identity with explicit witnesses.
-/
import Game.Puzzle
import Mathlib.Tactic.Ring

World "Divisibility"
Level 1

Title "India 1998, Problem 1a: Multiplying quadratic forms"
Introduction "Each of two integers can be written as a square plus three times a square. Show that their product admits the same kind of representation."

Puzzle (a₁ a₂ b₁ b₂ : ℤ) :
    ∃ a₃ b₃, (a₁^2 + 3 * b₁^2) * (a₂^2 + 3 * b₂^2) = a₃^2 + 3 * b₃^2 := by
  Hint (hidden := true) "Try a sum or difference of two products for each witness. Arrange for the two cross terms to cancel."
  use a₁ * a₂ - 3 * b₁ * b₂, a₁ * b₂ + a₂ * b₁
  ring

Conclusion "The opposite cross terms cancel, leaving exactly the product of the two original expressions."

NewTactic use ring
