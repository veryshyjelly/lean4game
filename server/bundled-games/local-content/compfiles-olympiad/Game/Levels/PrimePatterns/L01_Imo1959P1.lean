/-
Copyright (c) 2020 Kevin Lacker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kevin Lacker
Adapted for Lean4Game: original instructions and a proof using explicit divisibility witnesses.
-/
import Game.Puzzle
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

World "PrimePatterns"
Level 1

Title "IMO 1959, Problem 1: Consecutive multiples"
Introduction "For each natural number `n`, show that the fraction with numerator `21 * n + 4` and denominator `14 * n + 3` is already in lowest terms. In Lean, prove that the numerator and denominator are coprime."

/-- Turn coprimality into the assertion that every positive common divisor divides one. -/
TheoremDoc Nat.coprime_of_dvd' as "Nat.coprime_of_dvd'"

/-- `omega` solves linear arithmetic over natural numbers and integers. -/
TacticDoc omega

Puzzle : ∀ n : ℕ, Nat.Coprime (21 * n + 4) (14 * n + 3) := by
  Hint (hidden := true) "Try proving that any common divisor must divide one. Look for small multiples of the two expressions whose difference is constant."
  intro n
  apply Nat.coprime_of_dvd'
  intro d _ ha hb
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  have h : d * (3 * v) = d * (2 * u) + 1 := by
    calc
      d * (3 * v) = 3 * (d * v) := by ring
      _ = 2 * (d * u) + 1 := by omega
      _ = d * (2 * u) + 1 := by ring
  have hnot : ¬ 3 * v ≤ 2 * u := by
    intro hle
    have hmul := Nat.mul_le_mul_left d hle
    omega
  have hlt : 2 * u < 3 * v := by omega
  exact ⟨3 * v - 2 * u, by rw [Nat.mul_sub_left_distrib]; omega⟩

Conclusion "A common divisor of the two expressions must divide the difference of their scaled values, which is one."

NewTactic intro apply obtain «have» omega «calc» ring exact rw
NewTheorem Nat.coprime_of_dvd' Nat.mul_le_mul_left Nat.mul_sub_left_distrib
