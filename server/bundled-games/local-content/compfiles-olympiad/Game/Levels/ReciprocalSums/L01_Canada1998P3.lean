/-
Copyright (c) 2023 David Renshaw. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Renshaw
Adapted for Lean4Game with original instructions and a direct comparison of the sums.
-/
import Game.Puzzle
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open scoped BigOperators

World "ReciprocalSums"
Level 1

Title "Canada 1998, Problem 3: Odd and even reciprocals"
Introduction "Take the reciprocals of the first `n` positive even numbers and the first `n` positive odd numbers. Divide the even sum by `n` and the odd sum by `n + 1`. Prove that the odd sum still gives the larger result when `n` is at least two."

Puzzle (n : ℕ) (hn : 2 ≤ n) :
    (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, 1 / (2 * (i : ℝ) + 2) <
      (1 / ((n : ℝ) + 1)) * ∑ i ∈ Finset.range n, 1 / (2 * (i : ℝ) + 1) := by
  Hint (hidden := true) "Compare the two sums before dividing. The difference between their first terms can cover an upper bound for the average of the even terms."
  let e (i : ℕ) : ℝ := 1 / (2 * (i : ℝ) + 2)
  let o (i : ℕ) : ℝ := 1 / (2 * (i : ℝ) + 1)
  have he (i : ℕ) : e i ≤ 1 / 2 := by
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hden : (2 : ℝ) ≤ 2 * (i : ℝ) + 2 := by linarith only [hi]
    exact one_div_le_one_div_of_le (by norm_num) hden
  have ho (i : ℕ) : e i ≤ o i := by
    have hden : (2 : ℝ) * i + 1 ≤ 2 * i + 2 := by linarith
    exact one_div_le_one_div_of_le (by positivity) hden
  have hev : (∑ i ∈ Finset.range n, e i) < ∑ _i ∈ Finset.range n, (1 / 2 : ℝ) := by
    refine Finset.sum_lt_sum (fun i _ => he i) ?_
    exact ⟨1, Finset.mem_range.mpr (by omega), by norm_num [e]⟩
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hev
  have hhead : o 0 - e 0 = 1 / 2 := by norm_num [o, e]
  have hgap : (1 / 2 : ℝ) ≤ ∑ i ∈ Finset.range n, (o i - e i) := by
    rw [← hhead]
    exact Finset.single_le_sum (fun i _ => sub_nonneg.mpr (ho i))
      (Finset.mem_range.mpr (by omega))
  rw [Finset.sum_sub_distrib] at hgap
  have hnNat : 0 < n := by omega
  have hnReal : (0 : ℝ) < n := Nat.cast_pos.mpr hnNat
  have hnNext : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hgap (le_of_lt hnReal)
  have cross (m x y : ℝ) (h : x < m * (y - x)) : x * (m + 1) < y * m := by
    nlinarith only [h]
  change (1 / (n : ℝ)) * (∑ i ∈ Finset.range n, e i) <
    (1 / ((n : ℝ) + 1)) * (∑ i ∈ Finset.range n, o i)
  rw [one_div_mul_eq_div, one_div_mul_eq_div, div_lt_div_iff₀ hnReal hnNext]
  exact cross _ _ _ (lt_of_lt_of_le hev hscaled)

Conclusion "The first odd term exceeds the first even term by a half. Every even term is at most a half, and the second is strictly smaller. These two estimates account for the extra factor when comparing the denominators."

NewTactic «let» «have» exact positivity norm_num linarith refine omega simp rw change nlinarith
NewTheorem Nat.cast_nonneg one_div_le_one_div_of_le Finset.sum_lt_sum Finset.mem_range Finset.sum_const
  Finset.card_range nsmul_eq_mul Finset.single_le_sum sub_nonneg Finset.sum_sub_distrib
  Nat.cast_pos mul_le_mul_of_nonneg_left le_of_lt one_div_mul_eq_div div_lt_div_iff₀ lt_of_lt_of_le
