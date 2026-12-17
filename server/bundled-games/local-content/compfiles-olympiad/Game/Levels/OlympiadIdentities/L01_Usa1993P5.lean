/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kimi K3
Adapted for Lean4Game: original instructions and a local pairing argument for the averages.
-/
import Game.Puzzle
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

World "OlympiadIdentities"
Level 1

Title "USA 1993, Problem 5: Comparing two running averages"
Introduction "A positive sequence satisfies `x n * x (n + 2) ≤ x (n + 1)^2`. Compare the running averages that include the initial term with those that start at the next term. Prove the stated product inequality for every `n ≥ 2`."

Puzzle (x : ℕ → ℝ) (hx : ∀ j, 0 < x j)
    (h : ∀ j, x j * x (j + 2) ≤ x (j + 1) ^ 2)
    (n : ℕ) (hn : 2 ≤ n) :
    ((∑ i ∈ Finset.range (n + 1), x i) / ((n : ℝ) + 1)) *
        ((∑ i ∈ Finset.range (n - 1), x (i + 1)) / ((n - 1 : ℕ) : ℝ)) ≥
      ((∑ i ∈ Finset.range ((n - 1) + 1), x i) / (((n - 1 : ℕ) : ℝ) + 1)) *
        ((∑ i ∈ Finset.range n, x (i + 1)) / (n : ℝ)) := by
  Hint (hidden := true) "Compare successive term ratios, then move both indices inward from the endpoints. Apply the arithmetic-geometric mean inequality to the resulting symmetric pairs."
  have decreasing : Antitone (fun j => x (j + 1) / x j) := by
    apply antitone_nat_of_succ_le
    intro j
    change x (j + 2) / x (j + 1) ≤ x (j + 1) / x j
    apply (div_le_div_iff₀ (hx (j + 1)) (hx j)).mpr
    simpa only [pow_two, mul_comm] using h j
  have inward (i j : ℕ) (hij : i ≤ j) : x i * x (j + 1) ≤ x (i + 1) * x j := by
    have hRatio : x (j + 1) / x j ≤ x (i + 1) / x i := decreasing hij
    have hCross := (div_le_div_iff₀ (hx j) (hx i)).mp hRatio
    simpa only [mul_comm] using hCross
  have inner (i : ℕ) (hi : 2 * i ≤ n) : x 0 * x n ≤ x i * x (n - i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hleft : 2 * i ≤ n := by omega
      have hright : i ≤ n - (i + 1) := by omega
      have hindex : n - (i + 1) + 1 = n - i := by omega
      have hStep := inward i (n - (i + 1)) hright
      rw [hindex] at hStep
      exact le_trans (ih hleft) hStep
  have amgm (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) : 2 * Real.sqrt (u * v) ≤ u + v := by
    rw [Real.sqrt_mul hu]
    nlinarith only [sq_nonneg (Real.sqrt u - Real.sqrt v), Real.sq_sqrt hu, Real.sq_sqrt hv]
  let k := ∑ i ∈ Finset.range (n - 1), x (i + 1)
  let d := Real.sqrt (x 0 * x n)
  have pair (i : ℕ) (hi : i ≤ n) : 2 * d ≤ x i + x (n - i) := by
    have hprod : x 0 * x n ≤ x i * x (n - i) := by
      by_cases hh : 2 * i ≤ n
      · exact inner i hh
      · have hmirror : n - (n - i) = i := by omega
        have hp := inner (n - i) (by omega)
        rw [hmirror, mul_comm (x (n - i)) (x i)] at hp
        exact hp
    have hroot : d ≤ Real.sqrt (x i * x (n - i)) := Real.sqrt_le_sqrt hprod
    have hsum := amgm (x i) (x (n - i)) (le_of_lt (hx i)) (le_of_lt (hx (n - i)))
    linarith only [hroot, hsum]
  have reflect :
      (∑ i ∈ Finset.range (n - 1), x (n - (i + 1))) = k := by
    dsimp [k]
    rw [← Finset.sum_range_reflect (fun i => x (i + 1)) (n - 1)]
    apply Finset.sum_congr rfl
    intro i hi
    have hbound := Finset.mem_range.mp hi
    have hidx : n - (i + 1) = n - 1 - 1 - i + 1 := by omega
    rw [hidx]
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnPos : 0 < (n : ℝ) := by linarith only [hnR]
  have hMinus : 0 < (n : ℝ) - 1 := by linarith only [hnR]
  have hPlus : 0 < (n : ℝ) + 1 := by linarith only [hnR]
  have hnat : 1 ≤ n := by omega
  have hCast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hnat, Nat.cast_one]
  have pairSum :
      (∑ _i ∈ Finset.range (n - 1), (2 * d)) ≤
        ∑ i ∈ Finset.range (n - 1), (x (i + 1) + x (n - (i + 1))) := by
    apply Finset.sum_le_sum
    intro i hi
    have hbound := Finset.mem_range.mp hi
    exact pair (i + 1) (by omega)
  have hConstant : (∑ _i ∈ Finset.range (n - 1), (2 * d)) =
      ((n : ℝ) - 1) * (2 * d) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hCast]
  rw [hConstant, Finset.sum_add_distrib, reflect] at pairSum
  change ((n : ℝ) - 1) * (2 * d) ≤ k + k at pairSum
  have hLow : ((n : ℝ) - 1) * d ≤ k := by nlinarith only [pairSum]
  have hEnds : 2 * d ≤ x 0 + x n :=
    amgm (x 0) (x n) (le_of_lt (hx 0)) (le_of_lt (hx n))
  have hHigh : ((n : ℝ) + 1) * d ≤ k + x 0 + x n := by nlinarith only [hLow, hEnds]
  have hk0 : 0 ≤ k := Finset.sum_nonneg (fun i _ => le_of_lt (hx (i + 1)))
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d^2 = x 0 * x n := Real.sq_sqrt (mul_nonneg (le_of_lt (hx 0)) (le_of_lt (hx n)))
  have hMultiply := mul_le_mul hLow hHigh (mul_nonneg (le_of_lt hPlus) hd0) hk0
  have hRewrite : ((n : ℝ) - 1) * d * (((n : ℝ) + 1) * d) =
      ((n : ℝ)^2 - 1) * (x 0 * x n) := by
    rw [← hd2]
    ring
  have hKey : ((n : ℝ)^2 - 1) * (x 0 * x n) ≤ k * (k + x 0 + x n) := by
    rwa [← hRewrite]
  have hIndex : n - 1 + 1 = n := by omega
  have hTail : (∑ i ∈ Finset.range n, x (i + 1)) = k + x n := by
    have ht := Finset.sum_range_succ (fun i => x (i + 1)) (n - 1)
    rw [hIndex] at ht
    exact ht
  have hFull : (∑ i ∈ Finset.range (n + 1), x i) = x 0 + k + x n := by
    rw [Finset.sum_range_succ', hTail] <;> ring
  have hPrev : (∑ i ∈ Finset.range (n - 1 + 1), x i) = x 0 + k := by
    rw [Finset.sum_range_succ'] <;> ring
  rw [hFull, hTail, hPrev, hCast]
  have hCancel : (n : ℝ) - 1 + 1 = (n : ℝ) := by ring
  rw [hCancel]
  change ((x 0 + k) / (n : ℝ)) * ((k + x n) / (n : ℝ)) ≤
    ((x 0 + k + x n) / ((n : ℝ) + 1)) * (k / ((n : ℝ) - 1))
  rw [div_mul_div_comm, div_mul_div_comm,
    div_le_div_iff₀ (mul_pos hnPos hnPos) (mul_pos hPlus hMinus)]
  nlinarith only [hKey]

Conclusion "Pairing interior terms bounds their sum by the geometric mean of the endpoints. After clearing the positive denominators in the average inequality, this bound gives exactly the required comparison."

NewTactic «have» apply intro change simpa induction simp omega rw exact nlinarith «let» by_cases
  linarith dsimp exact_mod_cast ring rwa
NewTheorem antitone_nat_of_succ_le div_le_div_iff₀ pow_two mul_comm le_trans Real.sqrt_mul
  sq_nonneg Real.sq_sqrt Real.sqrt_le_sqrt le_of_lt Finset.sum_range_reflect Finset.sum_congr
  Finset.mem_range Nat.cast_sub Nat.cast_one Finset.sum_le_sum Finset.sum_const Finset.card_range
  nsmul_eq_mul Finset.sum_add_distrib Finset.sum_nonneg Real.sqrt_nonneg mul_nonneg mul_le_mul
  Finset.sum_range_succ Finset.sum_range_succ' div_mul_div_comm mul_pos
