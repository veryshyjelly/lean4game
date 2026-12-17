/-
Copyright (c) 2023 Moritz Firsching. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Firsching
Adapted for Lean4Game: original instructions and a proof by square residues modulo sixteen.
-/
import Game.Levels.Divisibility.L03_Usa1974P1
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.IntervalCases

World "Divisibility"
Level 4

Title "IMO 1986, Problem 1: An impossible set of squares"
Introduction "Add a new positive integer `d` to the set containing two, five, and thirteen. Prove that some two distinct members have a product that is not one more than a square."

Puzzle (d : ℤ) (_hdpos : 1 ≤ d) (h2 : d ≠ 2) (h5 : d ≠ 5) (h13 : d ≠ 13) :
    ∃ a b : ({2, 5, 13, d} : Finset ℤ), a ≠ b ∧ ¬ ∃ z : ℤ, z^2 = a * (b : ℤ) - 1 := by
  Hint (hidden := true) "Pair `d` with each of the three fixed numbers. If all three expressions are squares, compare their possible residues modulo sixteen."
  have squareResidue (z : ℤ) :
      z^2 % 16 = 0 ∨ z^2 % 16 = 1 ∨ z^2 % 16 = 4 ∨ z^2 % 16 = 9 := by
    rw [pow_two, Int.mul_emod z z 16]
    have hlo : 0 ≤ z % 16 := Int.emod_nonneg _ (by decide)
    have hhi : z % 16 < 16 := Int.emod_lt_of_pos _ (by decide)
    interval_cases z % 16 <;> decide
  by_cases hp : ∃ p : ℤ, p^2 = 2*d-1
  · by_cases hq : ∃ q : ℤ, q^2 = 5*d-1
    · use ⟨13, by simp⟩, ⟨d, by simp⟩
      constructor
      · intro he
        exact h13 (congrArg Subtype.val he).symm
      · intro hr
        obtain ⟨p, hp⟩ := hp
        obtain ⟨q, hq⟩ := hq
        obtain ⟨r, hr⟩ := hr
        change r^2 = 13*d-1 at hr
        have ep := squareResidue p
        have eq := squareResidue q
        have er := squareResidue r
        rw [hp] at ep
        rw [hq] at eq
        rw [hr] at er
        omega
    · use ⟨5, by simp⟩, ⟨d, by simp⟩
      exact ⟨fun he => h5 (congrArg Subtype.val he).symm, hq⟩
  · use ⟨2, by simp⟩, ⟨d, by simp⟩
    exact ⟨fun he => h2 (congrArg Subtype.val he).symm, hp⟩

Conclusion "An odd square residue for the pair with two forces `d` to be odd. The other two pairs would then have even square residues differing by eight modulo sixteen, which is impossible."

NewTactic by_cases constructor change simp interval_cases
NewTheorem Subtype.val Ne.symm Eq.symm pow_two Int.mul_emod Int.emod_nonneg Int.emod_lt_of_pos
