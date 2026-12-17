/-
Copyright (c) 2023 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Roozbeh Yousefzadeh
Adapted for Lean4Game: original instructions and a proof by eliminating the sine coefficient.
-/
import Game.Puzzle
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open scoped BigOperators

World "OlympiadStructures"
Level 2

Title "IMO 1969, Problem 2: Two zeros of a cosine sum"
Introduction "A function is a weighted sum of cosines whose angles share the same variable shift. Its value at zero is nonzero. Show that the difference between any two of its zeros is an integer multiple of π."

Puzzle (x₁ x₂ : ℝ) (n : ℕ) (a : ℕ → ℝ) (f : ℝ → ℝ)
    (h₁ : ∀ x, f x = ∑ i ∈ Finset.range n, Real.cos (a i + x) / 2 ^ i)
    (h₂ : f x₂ = 0) (h₃ : f x₁ = 0)
    (h₄ : ∑ i ∈ Finset.range n, Real.cos (a i) / 2 ^ i ≠ 0) :
    ∃ m : ℤ, x₂ - x₁ = m * Real.pi := by
  Hint (hidden := true) "Expand the shifted cosines. Both zeros give linear equations in the same two coefficients, so try eliminating one coefficient before using an angle subtraction formula."
  let C := ∑ i ∈ Finset.range n, Real.cos (a i) / 2 ^ i
  let S := ∑ i ∈ Finset.range n, Real.sin (a i) / 2 ^ i
  have expand (y : ℝ) : f y = C * Real.cos y - S * Real.sin y := by
    rw [h₁ y]
    dsimp [C, S]
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.cos_add]
    ring
  have first : C * Real.cos x₁ - S * Real.sin x₁ = 0 := by
    rw [← expand x₁, h₃]
  have second : C * Real.cos x₂ - S * Real.sin x₂ = 0 := by
    rw [← expand x₂, h₂]
  have product : C * Real.sin (x₂ - x₁) = 0 := by
    rw [Real.sin_sub]
    linear_combination Real.sin x₂ * first - Real.sin x₁ * second
  have hC : C ≠ 0 := h₄
  have hz := (mul_eq_zero.mp product).resolve_left hC
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hz
  exact ⟨m, hm.symm⟩

Conclusion "Eliminating one coefficient gives the sine of the angle difference times the nonzero cosine coefficient. The zeros of sine give the required integer multiple."

NewTactic «let» «have» rw dsimp apply intro ring linear_combination obtain exact
NewTheorem Finset.sum_mul Finset.sum_sub_distrib Finset.sum_congr Real.cos_add
  Real.sin_sub mul_eq_zero Or.resolve_left Real.sin_eq_zero_iff Eq.symm
