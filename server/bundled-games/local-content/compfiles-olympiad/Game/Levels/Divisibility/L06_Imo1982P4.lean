/-
Copyright (c) 2024 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InternLM-MATH LEAN Formalizer v0.1, Goedel-Prover-V2
Adapted for Lean4Game: original instructions, a residue calculation, and an explicit three-element orbit.
-/
import Game.Levels.Divisibility.L05_Imo1972P3
import Mathlib.Data.ZMod.Basic

World "Divisibility"
Level 6

Title "IMO 1982, Problem 4: Orbits of a cubic"
Introduction "Suppose the displayed cubic in two integer variables represents a positive natural number `n`. Prove that `n` is not 2891 and produce three pairwise distinct ordered pairs of integers that represent `n`."

Puzzle (n : ℕ) (hn : 0 < n) (hxy : ∃ x y : ℤ, x^3 - 3*x*y^2 + y^3 = n) :
    n ≠ 2891 ∧ ∃ x₁ x₂ x₃ y₁ y₂ y₃ : ℤ,
      x₁^3 - 3*x₁*y₁^2 + y₁^3 = n ∧
      x₂^3 - 3*x₂*y₂^2 + y₂^3 = n ∧
      x₃^3 - 3*x₃*y₃^2 + y₃^3 = n ∧
      (x₁ ≠ x₂ ∨ y₁ ≠ y₂) ∧ (x₁ ≠ x₃ ∨ y₁ ≠ y₃) ∧ (x₂ ≠ x₃ ∨ y₂ ≠ y₃) := by
  Hint (hidden := true) "Reduce the cubic modulo seven and inspect its zeros. For the three representations, try iterating the substitution `(x, y) ↦ (y - x, -x)`."
  obtain ⟨x, y, h⟩ := hxy
  constructor
  · intro he
    have hz := congrArg (fun t : ℤ ↦ (t : ZMod 7)) h
    rw [he] at hz
    push_cast at hz
    have hc : (2891 : ZMod 7) = 0 := by decide
    rw [hc] at hz
    have roots : ∀ a b : ZMod 7, a^3 - 3*a*b^2 + b^3 = 0 → a = 0 ∧ b = 0 := by
      decide
    obtain ⟨hx, hy⟩ := roots (x : ZMod 7) (y : ZMod 7) hz
    obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 7).1 hx
    obtain ⟨v, hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y 7).1 hy
    have hm : (343 : ℤ) ∣ (n : ℤ) := by
      use u^3 - 3*u*v^2 + v^3
      rw [← h, hu, hv]
      ring
    rw [he] at hm
    norm_num at hm
  · have notOrigin : ¬ (x = 0 ∧ y = 0) := by
      intro hz
      rw [hz.1, hz.2] at h
      norm_num at h
      omega
    refine ⟨x, y-x, -y, y, -x, x-y, h, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← h]
      ring
    · rw [← h]
      ring
    · by_contra! he
      exact notOrigin ⟨by omega, by omega⟩
    · by_contra! he
      exact notOrigin ⟨by omega, by omega⟩
    · by_contra! he
      exact notOrigin ⟨by omega, by omega⟩

Conclusion "Only the zero pair can make the cubic vanish modulo seven, so a multiple of seven represented by the cubic must in fact be a multiple of 343. The substitution cycles through three different pairs unless it starts at the origin."

NewTactic constructor decide norm_num by_contra! push_cast refine
NewTheorem congrArg ZMod.intCast_zmod_eq_zero_iff_dvd
