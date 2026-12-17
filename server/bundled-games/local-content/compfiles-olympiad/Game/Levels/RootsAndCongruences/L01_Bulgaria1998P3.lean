/-
Copyright (c) 2023 David Renshaw. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Renshaw
Adapted for Lean4Game: original instructions and a proof using explicit dyadic inputs.
-/
import Game.Puzzle
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

World "RootsAndCongruences"
Level 1

Title "Bulgaria 1998, Problem 3: A positive function forced too low"
Introduction "Suppose a function takes positive values at positive inputs. For positive `x` and `y`, assume its value at `x + y` times `f x + y` is at most the square of its value at `x`. Derive a contradiction."

Puzzle (f : ℝ → ℝ) (hpos : ∀ x : ℝ, 0 < x → 0 < f x)
    (hf : ∀ x y : ℝ, 0 < x → 0 < y → f (x + y) * (f x + y) ≤ (f x) ^ 2) :
    False := by
  Hint (hidden := true) "Choose increments large enough to at least halve the function value. A geometric choice of increments lets all the inputs stay below one fixed positive input."
  have decrease (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : f (x + y) < f x := by
    have main := hf x y hx hy
    have extra := mul_pos (hpos (x + y) (add_pos hx hy)) hy
    have bound : f x * f (x + y) < f x * f x := by linarith only [main, extra]
    exact (mul_lt_mul_iff_right₀ (hpos x hx)).mp bound
  have half (x y : ℝ) (hx : 0 < x) (hxy : f x ≤ y) : f (x + y) ≤ f x / 2 := by
    have hfx := hpos x hx
    have hy := lt_of_lt_of_le hfx hxy
    have main := hf x y hx hy
    have hsum := add_le_add_left hxy (f x)
    have compare := mul_le_mul_of_nonneg_left hsum (hpos (x + y) (add_pos hx hy)).le
    have bound : f x * (2 * f (x + y)) ≤ f x * f x := by linarith only [main, compare]
    have doubled := (mul_le_mul_iff_right₀ hfx).mp bound
    linarith only [doubled]
  let M := f 1
  have Mpos : 0 < M := hpos 1 zero_lt_one
  have halfPos : (0 : ℝ) < 1 / 2 := by norm_num
  have halfLt : (1 : ℝ) / 2 < 1 := by norm_num
  let r (n : ℕ) := M * (1 / 2 : ℝ) ^ n
  let t (n : ℕ) := 1 + 2 * M - 2 * r n
  have rpos (n : ℕ) : 0 < r n := mul_pos Mpos (pow_pos halfPos n)
  have rstep (n : ℕ) : r (n + 1) = r n / 2 := by
    dsimp [r]
    rw [pow_succ]
    ring
  have rle (n : ℕ) : r n ≤ M := by
    induction n with
    | zero => simp [r]
    | succ n ih =>
      rw [rstep]
      linarith only [ih, rpos n]
  have tpos (n : ℕ) : 0 < t n := by
    dsimp [t]
    linarith only [rle n]
  have tstep (n : ℕ) : t (n + 1) = t n + r n := by
    dsimp [t]
    rw [rstep]
    ring
  have small (n : ℕ) : f (t n) ≤ r n := by
    induction n with
    | zero => simp [t, r, M]
    | succ n ih =>
      rw [tstep, rstep]
      have h := half (t n) (r n) (tpos n) ih
      linarith only [h, ih]
  let q := 1 + 2 * M
  have qpos : 0 < q := by
    dsimp [q]
    linarith only [Mpos]
  have lower (n : ℕ) : f q < r n := by
    have increment : 0 < 2 * r n := by linarith only [rpos n]
    have point : t n + 2 * r n = q := by
      dsimp [t, q]
      ring
    have h := decrease (t n) (2 * r n) (tpos n) increment
    rw [point] at h
    exact lt_of_lt_of_le h (small n)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (hpos q qpos) Mpos) halfLt
  have bound := (lt_div_iff₀ Mpos).mp hn
  have contradiction : r n < f q := by
    dsimp [r]
    linarith only [bound]
  exact (lt_asymm contradiction) (lower n)

Conclusion "The fixed upper input has a positive function value. The dyadic upper bounds force that same value below every term of a positive geometric sequence tending to zero."

NewTactic «have» linarith exact «let» norm_num dsimp rw ring induction simp obtain
NewTheorem mul_pos add_pos mul_lt_mul_iff_right₀ lt_of_lt_of_le add_le_add_left
  mul_le_mul_of_nonneg_left mul_le_mul_iff_right₀ zero_lt_one pow_pos pow_succ
  exists_pow_lt_of_lt_one div_pos lt_div_iff₀ lt_asymm
