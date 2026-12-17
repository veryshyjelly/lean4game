/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kimi K3
Adapted for Lean4Game: original instructions and a direct image comparison between adjacent subset sizes.
-/
import Game.Puzzle
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Push

World "UsaOlympiadProofs"
Level 2

Title "USA 1988, Problem 3: A set avoiding every prediction"
Introduction "A function assigns a natural number to each finite set of naturals. Find a ten-element subset of the numbers from one through twenty such that removing any element makes the function return a different number from the one removed."

Puzzle (f : Finset ℕ → ℕ) :
    ∃ Y : Finset ℕ, Y ⊆ Finset.Icc 1 20 ∧ Y.card = 10 ∧
      ∀ k ∈ Y, f (Y.erase k) ≠ k := by
  Hint (hidden := true) "For a nine-element subset, adjoin its predicted number. If every ten-element subset has a successful prediction, compare the size of this image with the number of nine-element subsets."
  by_contra! missing
  let ground := Finset.Icc 1 20
  let small := ground.powersetCard 9
  let large := ground.powersetCard 10
  let extend (X : Finset ℕ) := insert (f X) X
  have covered : large ⊆ small.image extend := by
    intro Y hY
    have setup : Y ⊆ ground ∧ Y.card = 10 := Finset.mem_powersetCard.mp hY
    obtain ⟨k, hk, prediction⟩ := missing Y setup.1 setup.2
    have reduced : (Y.erase k).card = 9 := by
      rw [Finset.card_erase_of_mem hk, setup.2]
    have member : Y.erase k ∈ small :=
      Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset k Y).trans setup.1, reduced⟩
    apply Finset.mem_image.mpr
    refine ⟨Y.erase k, member, ?_⟩
    dsimp [extend]
    rw [prediction, Finset.insert_erase hk]
  have count : large.card ≤ small.card :=
    le_trans (Finset.card_le_card covered) Finset.card_image_le
  have largeCount : large.card = Nat.choose 20 10 := by
    dsimp [large, ground]
    rw [Finset.card_powersetCard, Nat.card_Icc]
  have smallCount : small.card = Nat.choose 20 9 := by
    dsimp [small, ground]
    rw [Finset.card_powersetCard, Nat.card_Icc]
  rw [largeCount, smallCount] at count
  have impossible : ¬ Nat.choose 20 10 ≤ Nat.choose 20 9 := by decide
  exact impossible count

Conclusion "Each nine-element set produces one extended set, so the image cannot cover the more numerous ten-element subsets."

NewTactic by_contra! «let» «have» intro obtain rw apply refine dsimp decide exact
NewTheorem Finset.mem_powersetCard Finset.card_erase_of_mem Finset.erase_subset
  Finset.mem_image Finset.insert_erase le_trans Finset.card_le_card Finset.card_image_le
  Finset.card_powersetCard Nat.card_Icc
