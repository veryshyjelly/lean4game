/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kimi K3
Adapted for Lean4Game: original instructions and a proof using the secant bound for the square.
-/
import Game.Puzzle
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped BigOperators

World "FiniteSums"
Level 1

Title "USA 1999, Problem 4: A large term in a finite sum"
Introduction "A list of more than three real numbers has sum at least its length and sum of squares at least the square of its length. Prove that some entry is at least two. The entries need not be nonnegative."

Puzzle (n : ℕ) (hn : 3 < n) (a : Fin n → ℝ) (hsum : (n : ℝ) ≤ ∑ i, a i)
    (hsq : (n : ℝ)^2 ≤ ∑ i, (a i)^2) : ∃ i, 2 ≤ a i := by
  Hint (hidden := true) "If every entry is below two, use the sum condition to bound each entry below by `2-n`. Then expand the product of its two gaps to those endpoints."
  classical
  by_contra! h
  have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hlo (i : Fin n) : 2 - (n : ℝ) < a i := by
    have hr : (Finset.univ.erase i).Nonempty := by
      let j : Fin n := ⟨if i.val = 0 then 1 else 0, by split <;> omega⟩
      have hji : j ≠ i := by
        intro e
        have ev := congrArg Fin.val e
        dsimp [j] at ev
        split at ev <;> omega
      exact ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩
    have hgap := Finset.sum_pos (fun j _ => sub_pos.mpr (h j)) hr
    have he := Finset.sum_erase_add Finset.univ (fun j => 2 - a j) (Finset.mem_univ i)
    have hg : ∑ j, (2 - a j) = (n : ℝ) * 2 - ∑ j, a j := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hg] at he
    linarith only [hgap, he, hsum]
  have hterm (i : Fin n) : (a i)^2 < (4 - (n : ℝ)) * a i + (2 * (n : ℝ) - 4) := by
    have hp := mul_pos (sub_pos.mpr (h i)) (sub_pos.mpr (hlo i))
    linarith only [hp]
  have htotal := Finset.sum_lt_sum_of_nonempty hnonempty (fun i _ => hterm i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at htotal
  have hcoef : 0 ≤ (n : ℝ) - 4 := by
    apply sub_nonneg.mpr
    have hn4 : 4 ≤ n := by omega
    exact_mod_cast hn4
  have hp := mul_nonneg hcoef (sub_nonneg.mpr hsum)
  linarith only [hp, htotal, hsq]

Conclusion "On the interval forced by the sum condition, each square lies below the line joining the two endpoint squares. Adding these linear bounds contradicts the assumed sum of squares."

NewTactic classical by_contra! «have» exact_mod_cast omega rw linarith «let» split intro dsimp exact apply
NewTheorem Finset.mem_univ Finset.mem_erase congrArg Fin.val Finset.sum_pos Finset.sum_erase_add
  sub_nonneg Finset.sum_sub_distrib
  Finset.sum_const Finset.card_univ Fintype.card_fin nsmul_eq_mul mul_pos sub_pos
  Finset.sum_lt_sum_of_nonempty Finset.sum_add_distrib Finset.mul_sum mul_nonneg
