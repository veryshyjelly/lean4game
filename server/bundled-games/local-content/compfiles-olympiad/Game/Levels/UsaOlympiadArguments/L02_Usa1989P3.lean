/-
Copyright (c) 2026 David Renshaw. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Renshaw, Kimi K3
Adapted for Lean4Game: original instructions and paired evaluations at the two imaginary units.
-/
import Game.Puzzle
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Polynomial

World "UsaOlympiadArguments"
Level 2

Title "USA 1989, Problem 3: A root near the imaginary axis"
Introduction "Let `P` be a monic polynomial with real coefficients and with `‖P(i)‖ < 1`. Prove there is a root `a + bi` for which `(a² + b² + 1)² < 4b² + 1`. The polynomial is represented over the complex numbers, and the coefficient hypothesis makes every coefficient real."

Puzzle (P : Polynomial ℂ) (hmonic : P.Monic)
    (hreal : ∀ n : ℕ, (P.coeff n).im = 0)
    (hP : ‖P.eval Complex.I‖ < 1) :
    ∃ a b : ℝ, P.eval ((a : ℂ) + (b : ℂ) * Complex.I) = 0 ∧
      (a ^ 2 + b ^ 2 + 1) ^ 2 < 4 * b ^ 2 + 1 := by
  Hint (hidden := true) "Pair the evaluation at `i` with the evaluation at `-i`. Factoring the monic polynomial turns their product into one distance factor for each root."
  have hsplit : P.Splits := Complex.isAlgClosed.splits P
  have hnonzero : P ≠ 0 := hmonic.ne_zero
  have evalConj (z : ℂ) :
      (starRingEnd ℂ) (P.eval z) = P.eval ((starRingEnd ℂ) z) := by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul, map_pow]
    have hk : (starRingEnd ℂ) (P.coeff k) = P.coeff k :=
      Complex.conj_eq_iff_im.mpr (hreal k)
    rw [hk]
  have heval : P.eval (-Complex.I) = star (P.eval Complex.I) := by
    simpa [Complex.star_def, Complex.conj_I] using Eq.symm (evalConj Complex.I)
  have product (z : ℂ) :
      (P.roots.map (fun r => Complex.normSq (z - r))).prod = Complex.normSq (P.eval z) := by
    rw [hsplit.eval_eq_prod_roots_of_monic hmonic, map_multiset_prod, Multiset.map_map] <;> rfl
  have distance (r : ℂ) :
      Complex.normSq (Complex.I - r) * Complex.normSq (-Complex.I - r) =
        (r.re ^ 2 + r.im ^ 2 + 1) ^ 2 - 4 * r.im ^ 2 := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im]
    ring
  have hproduct :
      (P.roots.map (fun r => Complex.normSq (Complex.I - r) * Complex.normSq (-Complex.I - r))).prod =
        Complex.normSq (P.eval Complex.I) ^ 2 := by
    rw [Multiset.prod_map_mul, product Complex.I, product (-Complex.I), heval,
      Complex.star_def, Complex.normSq_conj, pow_two]
  have hsmall : Complex.normSq (P.eval Complex.I) < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    have hn := norm_nonneg (P.eval Complex.I)
    have hp := mul_pos (sub_pos.mpr hP) (by linarith : 0 < 1 + ‖P.eval Complex.I‖)
    nlinarith only [hp]
  by_contra hnone
  have factors (r : ℂ) (hr : r ∈ P.roots) :
      1 ≤ Complex.normSq (Complex.I - r) * Complex.normSq (-Complex.I - r) := by
    have hz : P.eval r = 0 := (Polynomial.mem_roots hnonzero).mp hr
    have hz' : P.eval ((r.re : ℂ) + (r.im : ℂ) * Complex.I) = 0 := by
      rwa [Complex.re_add_im]
    have hge : 4 * r.im ^ 2 + 1 ≤ (r.re ^ 2 + r.im ^ 2 + 1) ^ 2 := by
      apply le_of_not_gt
      intro hlt
      exact hnone ⟨r.re, r.im, hz', hlt⟩
    rw [distance]
    linarith only [hge]
  have hn := Multiset.one_le_prod_map factors
  rw [hproduct] at hn
  have hnorm : 0 ≤ Complex.normSq (P.eval Complex.I) := Complex.normSq_nonneg _
  have hp := mul_pos (sub_pos.mpr hsmall) (by linarith : 0 < 1 + Complex.normSq (P.eval Complex.I))
  nlinarith only [hp, hn]

Conclusion "Conjugation makes the two evaluations equally large in norm. If every root contributed a factor of at least one, the product would contradict the bound at the imaginary unit."

NewTactic «have» rw apply rfl intro simpa simp ring linarith nlinarith by_contra rwa exact
NewTheorem Polynomial.eval_eq_sum_range map_sum Finset.sum_congr map_mul
  map_pow Complex.conj_eq_iff_im Complex.star_def Complex.conj_I Eq.symm map_multiset_prod
  Multiset.map_map Complex.normSq_apply Complex.sub_re Complex.sub_im Complex.neg_re Complex.neg_im
  Complex.I_re Complex.I_im Multiset.prod_map_mul Complex.normSq_conj pow_two Complex.normSq_eq_norm_sq
  norm_nonneg mul_pos sub_pos Polynomial.mem_roots Complex.re_add_im le_of_not_gt
  Multiset.one_le_prod_map Complex.normSq_nonneg
