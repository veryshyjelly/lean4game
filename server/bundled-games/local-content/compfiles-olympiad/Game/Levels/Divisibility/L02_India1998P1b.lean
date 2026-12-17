/-
Copyright (c) 2023 David Renshaw. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Renshaw
Adapted for Lean4Game: original instructions and reconstruction from one divisibility witness.
-/
import Game.Levels.Divisibility.L01_India1998P1a
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime

World "Divisibility"
Level 2

Title "India 1998, Problem 1b: Dividing quadratic forms by seven"
Introduction "Suppose seven times an integer is a square plus three times a square. Prove that the integer itself has such a representation."

Puzzle (n a b : ℤ) (hn : a^2 + 3 * b^2 = 7 * n) :
    ∃ x y : ℤ, x^2 + 3 * y^2 = n := by
  Hint (hidden := true) "Compare the residues of `a` and `2 * b` modulo seven. A sign change can arrange that `a - 2 * b` is divisible by seven; try expressing the new squares in terms of its quotient and `b`."
  have cancel (u v : ℤ) (h : u^2 + 3*v^2 = 7*n) (hd : 7 ∣ u-2*v) :
      ∃ x y : ℤ, x^2 + 3*y^2 = n := by
    obtain ⟨y, hy⟩ := hd
    use v + 2*y, y
    have he : 7 * ((v + 2*y)^2 + 3*y^2) = 7*n := by
      linear_combination h - (u + 2*v + 7*y)*hy
    omega
  have hh : ((a : ZMod 7) ^ 2 + 3 * (b : ZMod 7) ^ 2) = 0 := by
    have hz := congrArg (fun t : ℤ => (t : ZMod 7)) hn
    push_cast at hz
    have hseven : (7 : ZMod 7) = 0 := by decide
    simpa [hseven] using hz
  have hthree : (3 : ZMod 7) = -4 := by decide
  have hf : ((a : ZMod 7) - 2*b) * ((a : ZMod 7) + 2*b) = 0 := by
    rw [hthree] at hh
    linear_combination hh
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain h | h := mul_eq_zero.mp hf
  · apply cancel a b hn
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
    push_cast
    exact h
  · apply cancel a (-b) (by simpa only [neg_sq] using hn)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
    push_cast
    linear_combination h

Conclusion "The two possible congruences are the same after changing the sign of `b`. The resulting divisibility witness gives the new squares."

NewTactic «have» obtain linear_combination simpa rw apply omega decide push_cast exact norm_num
NewTheorem congrArg mul_eq_zero ZMod.intCast_zmod_eq_zero_iff_dvd neg_sq
