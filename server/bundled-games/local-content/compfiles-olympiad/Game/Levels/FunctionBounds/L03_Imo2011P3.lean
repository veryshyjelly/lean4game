/-
Copyright (c) 2021 David Renshaw. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Renshaw
Adapted for Lean4Game: original instructions and an affine-bound proof with an explicit test input.
-/
import Game.Levels.FunctionBounds.L02_Imo1968P5a

World "FunctionBounds"
Level 3
Title "IMO 2011, Problem 3: Vanishing on a half-line"

Introduction "The inequality holds for every pair of real inputs. Show that `f` vanishes at every nonpositive input."

Puzzle (f : ℝ → ℝ) (hf : ∀ x y, f (x + y) ≤ y * f x + f (f x)) :
    ∀ x ≤ 0, f x = 0 := by
  Hint (hidden := true) "Rewrite the hypothesis as an affine upper bound at an arbitrary input. Combine two such bounds with the inputs chosen from the range of `f`."
  have affine (x t : ℝ) : f t ≤ (t - x) * f x + f (f x) := by
    have bound := hf x (t - x)
    rwa [add_sub_cancel] at bound
  have pair (u v : ℝ) : u * f u + v * f v ≤ (2 * f u) * f v := by
    linarith [affine u (f v), affine v (f u)]
  have lower (x : ℝ) (hx : x < 0) : 0 ≤ f x := by
    have bound : x * f x ≤ 0 := by linarith only [pair x (2 * f x)]
    exact nonneg_of_mul_nonpos_right bound hx
  have upper (x : ℝ) : f x ≤ 0 := by
    by_contra hn
    have hp : 0 < f x := lt_of_not_ge hn
    let s := x - (f (f x) + 1) / f x
    let t := min (-1) s
    have ht : t < 0 := lt_of_le_of_lt (min_le_left (-1) s) (by linarith)
    have hst : t ≤ s := min_le_right (-1) s
    have scaled := mul_le_mul_of_nonneg_right hst hp.le
    have cancel : ((f (f x) + 1) / f x) * f x = f (f x) + 1 :=
      div_mul_cancel₀ _ hp.ne'
    dsimp [s] at scaled
    rw [sub_mul, cancel] at scaled
    linarith [affine x t, lower t ht]
  intro x hx
  obtain h | rfl := hx.lt_or_eq
  · exact le_antisymm (upper x) (lower x h)
  · have hneg : f (-1) = 0 := le_antisymm (upper (-1)) (lower (-1) (by linarith))
    have bound := affine (-1) (-1)
    rw [hneg] at bound
    exact le_antisymm (upper 0) (by linarith)

Conclusion "The same affine bounds give a lower bound on negative inputs and an upper bound everywhere. Substituting a negative input then settles zero."

NewTactic rwa dsimp
NewTheorem add_sub_cancel nonneg_of_mul_nonpos_right lt_of_le_of_lt min_le_left min_le_right
  mul_le_mul_of_nonneg_right sub_mul div_mul_cancel₀ le_antisymm
