/-
Copyright (c) 2020 Ruben Van de Velde, Stanislas Polu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ruben Van de Velde, Stanislas Polu
-/
import Game.Puzzle
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith

World "FunctionBounds"
Level 1
Title "IMO 1972, Problem 5: A bound from a functional equation"

Introduction "The norm of `f` is bounded above, and `f` takes a nonzero value somewhere. Use the relation between two shifted values of `f` and the product `2 * f x * g y` to prove that the norm of `g y` is at most one."

Puzzle (f g : ℝ → ℝ)
    (hf1 : ∀ x y, f (x + y) + f (x - y) = 2 * f x * g y)
    (hf2 : BddAbove (Set.range fun x => ‖f x‖))
    (hf3 : ∃ x, f x ≠ 0) (y : ℝ) : ‖g y‖ ≤ 1 := by
  Hint (hidden := true) "Try the supremum of the norms of `f`, rather than an arbitrary upper bound."
  let M := ⨆ x, ‖f x‖
  have upper (x : ℝ) : ‖f x‖ ≤ M := le_ciSup hf2 x
  obtain ⟨z, hz⟩ := hf3
  have positive : 0 < M := lt_of_lt_of_le (norm_pos_iff.mpr hz) (upper z)
  by_contra hn
  have hg : 1 < ‖g y‖ := lt_of_not_ge hn
  have gypos : 0 < ‖g y‖ := by linarith
  have improved (x : ℝ) : ‖f x‖ ≤ M / ‖g y‖ := by
    apply (le_div_iff₀ gypos).2
    have triangle := norm_add_le (f (x + y)) (f (x - y))
    rw [hf1, norm_mul, norm_mul] at triangle
    have two : ‖(2 : ℝ)‖ = 2 := by simp
    rw [two] at triangle
    linarith [upper (x + y), upper (x - y)]
  have bound : M ≤ M / ‖g y‖ := ciSup_le improved
  have product := (le_div_iff₀ gypos).1 bound
  have larger := mul_lt_mul_of_pos_left hg positive
  linarith

Conclusion "The functional equation would give a smaller upper bound on `‖f x‖` if `‖g y‖` were greater than one. The positive supremum rules that out."

NewTactic «let» «have» obtain by_contra linarith apply rw simp
NewTheorem le_ciSup ciSup_le lt_of_lt_of_le norm_pos_iff lt_of_not_ge le_div_iff₀ norm_add_le norm_mul mul_lt_mul_of_pos_left
