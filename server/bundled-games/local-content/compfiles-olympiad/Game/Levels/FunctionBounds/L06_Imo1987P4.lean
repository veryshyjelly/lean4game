/-
Copyright (c) 2023 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Renshaw
Adapted for Lean4Game: original instructions and a range-complement counting proof.
-/
import Game.Levels.FunctionBounds.L05_Imo1977P6
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat

World "FunctionBounds"
Level 6
Title "IMO 1987, Problem 4: An odd gap"

Introduction "Could applying a function from the natural numbers to themselves twice have the same effect as adding 1987? Prove that no such function exists."

Puzzle : ¬∃ f : ℕ → ℕ, ∀ n, f (f n) = n + 1987 := by
  Hint (hidden := true) "Compare the numbers omitted by one application of the function with those omitted by two. The extra omissions arise by applying the function to the first set."
  intro impossible
  obtain ⟨f, hf⟩ := impossible
  have injective : Function.Injective f := by
    intro x y hxy
    have hx := hf x
    rw [hxy, hf y] at hx
    omega
  let R := f '' (Set.univ : Set ℕ)
  let A := (Set.univ : Set ℕ) \ R
  let B := f '' A
  have subR : R ⊆ (Set.univ : Set ℕ) := Set.subset_univ R
  have sub : f '' R ⊆ R := Set.image_mono subR
  have hB : B = R \ (f '' R) := Set.image_sdiff injective Set.univ R
  have union : A ∪ B = (Set.univ : Set ℕ) \ (f '' R) := by
    rw [hB]
    exact Set.sdiff_union_sdiff_cancel subR sub
  have range : f '' R = Set.Ici 1987 := by
    ext x
    change x ∈ f '' (f '' (Set.univ : Set ℕ)) ↔ 1987 ≤ x
    simp only [Set.mem_image, Set.mem_univ, true_and, exists_exists_eq_and, hf]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := hx
      omega
    · intro hx
      exact ⟨x - 1987, by omega⟩
  have initial : A ∪ B = Set.Iio 1987 := by
    rw [union, range]
    ext x
    simp
  have apart : Disjoint A B := by
    rw [hB]
    exact Set.disjoint_left.mpr (fun x hx hy => hx.2 hy.1)
  have finite : (A ∪ B).Finite := by
    rw [initial]
    exact Set.finite_lt_nat _
  obtain ⟨finA, finB⟩ := Set.finite_union.mp finite
  have count : (A ∪ B).ncard = 1987 := by
    rw [initial, ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
  rw [Set.ncard_union_eq apart finA finB] at count
  have equicard : B.ncard = A.ncard := Set.ncard_image_of_injective _ injective
  omega

Conclusion "The missing initial segment would be the disjoint union of two equally large sets. Its length is odd, so this is impossible."

NewTactic intro obtain «have» rw omega «let» ext change simp constructor exact apply
NewTheorem Set.subset_univ Set.image_mono Set.image_sdiff Set.sdiff_union_sdiff_cancel Set.mem_image
  Set.mem_univ true_and exists_exists_eq_and Set.disjoint_left Set.finite_lt_nat Set.finite_union
  Finset.coe_range Set.ncard_coe_finset Finset.card_range Set.ncard_union_eq Set.ncard_image_of_injective
