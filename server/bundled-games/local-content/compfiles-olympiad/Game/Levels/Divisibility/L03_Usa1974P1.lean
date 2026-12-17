/-
Copyright (c) 2025 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maximiliano Onofre Martínez
Adapted for Lean4Game: original instructions and a proof using positive distances.
-/
import Game.Levels.Divisibility.L02_India1998P1b
import Mathlib.Algebra.Polynomial.Div

World "Divisibility"
Level 3

Title "USA 1974, Problem 1: No three-cycle"
Introduction "An integer polynomial takes integers to integers. Show that it cannot send three distinct integers around a cycle, returning the third to the first."

/-- The difference between two inputs divides the difference between the corresponding polynomial values. -/
TheoremDoc Polynomial.sub_dvd_eval_sub as "Polynomial.sub_dvd_eval_sub"

Puzzle {P : Polynomial ℤ} (a b c : ℤ) (hne : a ≠ b ∧ b ≠ c ∧ c ≠ a) :
    ¬ (P.eval a = b ∧ P.eval b = c ∧ P.eval c = a) := by
  Hint (hidden := true) "Compare the three absolute distances. Polynomial evaluation gives you a cycle of divisibilities between the differences."
  intro cycle
  obtain ⟨ha, hb, hc⟩ := cycle
  have hab : a - b ∣ b - c := by
    simpa only [ha, hb] using Polynomial.sub_dvd_eval_sub a b P
  have hbc : b - c ∣ c - a := by
    simpa only [hb, hc] using Polynomial.sub_dvd_eval_sub b c P
  have hca : c - a ∣ a - b := by
    simpa only [hc, ha] using Polynomial.sub_dvd_eval_sub c a P
  have e₁ := Int.natAbs_eq_of_dvd_dvd hab (dvd_trans hbc hca)
  have e₂ := Int.natAbs_eq_of_dvd_dvd hbc (dvd_trans hca hab)
  rw [Int.natAbs_eq_natAbs_iff] at e₁ e₂
  omega

Conclusion "The three distances would have to be equal. Three distinct points on a line cannot have that property."

NewTactic intro
NewTheorem Polynomial.sub_dvd_eval_sub Int.natAbs_eq_of_dvd_dvd dvd_trans Int.natAbs_eq_natAbs_iff
