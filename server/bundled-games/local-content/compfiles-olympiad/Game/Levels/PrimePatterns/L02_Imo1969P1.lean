/-
Copyright (c) 2020 Kevin Lacker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kevin Lacker
Adapted for Lean4Game: local factorization proof and original teaching material.
-/
import Game.Levels.PrimePatterns.L01_Imo1959P1
import Mathlib.Data.Int.NatPrime
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

World "PrimePatterns"
Level 2

Title "IMO 1969, Problem 1: Always composite"
Introduction "Find a way to produce infinitely many natural numbers `a` for which `n ^ 4 + a` is never prime, no matter which natural number `n` is chosen. You need an infinite family, not just a single working value."

/-- An injective map from an infinite type whose outputs lie in a set proves that the set is infinite. -/
TheoremDoc Set.infinite_of_injective_forall_mem as "Set.infinite_of_injective_forall_mem"

/-- To disprove primality, factor the natural number over the integers into factors whose absolute values are not one. -/
TheoremDoc Int.not_prime_of_int_mul as "Int.not_prime_of_int_mul"

Puzzle : Set.Infinite {a : ℕ | ∀ n : ℕ, ¬ Nat.Prime (n ^ 4 + a)} := by
  Hint (hidden := true) "Can you add a fourth power times a constant to make a difference of squares? For an infinite family, vary the base of that fourth power."
  let f (i : ℕ) := 4 * (i + 2) ^ 4
  have hf : StrictMono f := ((strictMono_id.add_const 2).nat_pow (by decide)).const_mul (by decide)
  apply Set.infinite_of_injective_forall_mem hf.injective
  intro i n
  let m : ℤ := (i : ℤ) + 2
  have hm : 2 ≤ m := by omega
  have hlarge (x : ℤ) : 1 < (x ^ 2 + m ^ 2).natAbs := by
    have hx : 1 < x ^ 2 + m ^ 2 := by
      nlinarith [sq_nonneg x, sq_nonneg (m - 2)]
    exact_mod_cast lt_of_lt_of_le hx Int.le_natAbs
  change ¬ Nat.Prime (n ^ 4 + 4 * (i + 2) ^ 4)
  apply Int.not_prime_of_int_mul (hlarge (↑n - m)).ne' (hlarge (↑n + m)).ne'
  push_cast
  dsimp [m]
  ring

Conclusion "A fourth-power family gives two factors bigger than one for every input. Strict increase ensures the family contains infinitely many distinct values."

NewTactic «let» decide nlinarith exact_mod_cast change push_cast dsimp
NewTheorem StrictMono.add_const StrictMono.nat_pow StrictMono.const_mul StrictMono.injective strictMono_id
  Set.infinite_of_injective_forall_mem Int.not_prime_of_int_mul sq_nonneg lt_of_lt_of_le Int.le_natAbs
  Ne.symm ne_of_gt
