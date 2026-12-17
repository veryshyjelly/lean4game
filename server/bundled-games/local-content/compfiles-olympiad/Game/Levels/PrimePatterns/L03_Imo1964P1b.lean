/-
Copyright (c) 2023 David Renshaw. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Renshaw, Anand Rao, Harald Carlens
Adapted for Lean4Game: original introduction and a proof in the residue ring.
-/
import Game.Levels.PrimePatterns.L02_Imo1969P1
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases

World "PrimePatterns"
Level 3

Title "IMO 1964, Problem 1b: Powers modulo seven"
Introduction "Take any natural number `n`. Show that adding one to `2 ^ n` never gives a multiple of seven. This is the second part of the original problem."

/-- A natural number casts to zero modulo `n` precisely when `n` divides it. -/
TheoremDoc ZMod.natCast_eq_zero_iff as "ZMod.natCast_eq_zero_iff"

Puzzle (n : ℕ) : ¬ 7 ∣ (2 ^ n + 1) := by
  Hint (hidden := true) "Work modulo seven. What happens to a power of two when you increase its exponent by three?"
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff (2 ^ n + 1) 7).2 hd
  push_cast at hz
  have hn : n = 3 * (n / 3) + n % 3 := by omega
  have hcycle : (2 : ZMod 7) ^ 3 = 1 := by decide
  rw [hn, pow_add, pow_mul, hcycle, one_pow, one_mul] at hz
  have hr : n % 3 < 3 := by omega
  interval_cases n % 3 <;> contradiction

Conclusion "Modulo seven, the power only depends on the remainder of the exponent upon division by three. None of the three residues becomes zero after adding one."

NewTactic interval_cases contradiction
NewTheorem ZMod.natCast_eq_zero_iff pow_add pow_mul one_pow one_mul
