/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kimi K3
Adapted for Lean4Game: original instructions and a local proof comparing the weighted digit sums.
-/
import Game.Puzzle
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

World "OlympiadStructures"
Level 3

Title "IMO 1970, Problem 2: Ratios of base expansions"
Introduction "Read the same digit string in two bases greater than one. In each base divide the value after deleting the leading digit by the value of the full string. Prove that the first ratio is smaller exactly when the first base is larger. The two leading digits are nonzero and each digit fits in both bases."

Puzzle (a b n : ℕ) (ha : 1 < a) (hb : 1 < b) (hn : 1 < n) (x : ℕ → ℕ)
    (hdig : ∀ i ≤ n, x i < min a b) (hxn : x n ≠ 0) (hxn1 : x (n - 1) ≠ 0) :
    let value (c m : ℕ) : ℝ :=
      ∑ i ∈ Finset.range (m + 1), (x i : ℝ) * (c : ℝ) ^ i
    value a (n - 1) / value a n < value b (n - 1) / value b n ↔ b < a := by
  Hint (hidden := true) "Split off the leading digit before multiplying by the denominators. The products of the two shorter strings then cancel, so compare the remaining weighted sums."
  have hprev : n - 1 + 1 = n := Nat.sub_add_cancel hn.le
  have splitValue (c : ℕ) :
      value c n = value c (n - 1) + (x n : ℝ) * (c : ℝ) ^ n := by
    dsimp [value]
    rw [hprev, Finset.sum_range_succ]
  have leading : (0 : ℝ) < (x n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hxn)
  have next : (0 : ℝ) < (x (n - 1) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hxn1)
  have positive (c : ℕ) (hc : 1 < c) : 0 < value c n := by
    have shorter : 0 ≤ value c (n - 1) := by
      apply Finset.sum_nonneg
      intro i _
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
    have base : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [splitValue]
    exact add_pos_of_nonneg_of_pos shorter (mul_pos leading (pow_pos base n))
  have compare (c d : ℕ) (hc : 1 < c) (hcd : c < d) :
      value d (n - 1) / value d n < value c (n - 1) / value c n := by
    have hd : 1 < d := Nat.lt_trans hc hcd
    have hc0 : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have castLt : (c : ℝ) < (d : ℝ) := Nat.cast_lt.mpr hcd
    have powers (i : ℕ) (hi : i < n) :
        (c : ℝ) ^ n * (d : ℝ) ^ i < (d : ℝ) ^ n * (c : ℝ) ^ i := by
      have factor (r : ℝ) : r ^ n = r ^ (n - i) * r ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hi.le]
      have high : (c : ℝ) ^ (n - i) < (d : ℝ) ^ (n - i) :=
        pow_lt_pow_left₀ castLt hc0.le (by omega)
      have common : 0 < (c : ℝ) ^ i * (d : ℝ) ^ i :=
        mul_pos (pow_pos hc0 i) (pow_pos hd0 i)
      calc
        (c : ℝ) ^ n * (d : ℝ) ^ i = (c : ℝ) ^ (n - i) * ((c : ℝ) ^ i * (d : ℝ) ^ i) := by
          rw [factor (c : ℝ)]
          ring
        _ < (d : ℝ) ^ (n - i) * ((c : ℝ) ^ i * (d : ℝ) ^ i) :=
          mul_lt_mul_of_pos_right high common
        _ = (d : ℝ) ^ n * (c : ℝ) ^ i := by
          rw [factor (d : ℝ)]
          ring
    have weighted : (c : ℝ) ^ n * value d (n - 1) <
        (d : ℝ) ^ n * value c (n - 1) := by
      dsimp [value]
      rw [hprev, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_lt_sum
      · intro i hi
        have h := mul_le_mul_of_nonneg_left (powers i (Finset.mem_range.mp hi)).le
          (Nat.cast_nonneg (α := ℝ) (x i))
        calc
          (c : ℝ) ^ n * ((x i : ℝ) * (d : ℝ) ^ i) =
              (x i : ℝ) * ((c : ℝ) ^ n * (d : ℝ) ^ i) := by ring
          _ ≤ (x i : ℝ) * ((d : ℝ) ^ n * (c : ℝ) ^ i) := h
          _ = (d : ℝ) ^ n * ((x i : ℝ) * (c : ℝ) ^ i) := by ring
      · have hi : n - 1 < n := by omega
        refine ⟨n - 1, Finset.mem_range.mpr hi, ?_⟩
        calc
          (c : ℝ) ^ n * ((x (n - 1) : ℝ) * (d : ℝ) ^ (n - 1)) =
              (x (n - 1) : ℝ) * ((c : ℝ) ^ n * (d : ℝ) ^ (n - 1)) := by ring
          _ < (x (n - 1) : ℝ) * ((d : ℝ) ^ n * (c : ℝ) ^ (n - 1)) :=
            mul_lt_mul_of_pos_left (powers (n - 1) hi) next
          _ = (d : ℝ) ^ n * ((x (n - 1) : ℝ) * (c : ℝ) ^ (n - 1)) := by ring
    rw [div_lt_div_iff₀ (positive d hd) (positive c hc), splitValue d, splitValue c]
    linarith only [mul_lt_mul_of_pos_left weighted leading]
  constructor
  · intro h
    rcases lt_trichotomy b a with below | equal | above
    · exact below
    · subst b
      exact (lt_irrefl _ h).elim
    · exact (lt_asymm h (compare a b ha above)).elim
  · exact compare b a hb

Conclusion "The leading terms make the denominator positive. After cancellation, the ratio comparison reduces to comparing each smaller place value with the leading power of its base."

NewTactic intro «have» dsimp rw apply exact omega «calc» ring refine linarith constructor rcases subst
NewTheorem Nat.sub_add_cancel Nat.cast_pos Nat.pos_of_ne_zero Finset.sum_range_succ
  Finset.sum_nonneg mul_nonneg Nat.cast_nonneg pow_nonneg add_pos_of_nonneg_of_pos mul_pos pow_pos
  Nat.lt_trans Nat.cast_lt pow_add pow_lt_pow_left₀ mul_lt_mul_of_pos_right Finset.mul_sum
  Finset.sum_lt_sum mul_le_mul_of_nonneg_left Finset.mem_range mul_lt_mul_of_pos_left
  div_lt_div_iff₀ lt_trichotomy lt_irrefl lt_asymm False.elim
