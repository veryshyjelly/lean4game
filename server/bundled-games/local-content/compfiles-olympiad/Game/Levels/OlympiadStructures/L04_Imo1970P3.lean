/-
Copyright (c) 2025 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomas Ortega
Adapted for Lean4Game: original instructions, an explicit telescope and a natural-power construction.
-/
import Game.Puzzle
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

World "OlympiadStructures"
Level 4

Title "IMO 1970, Problem 3: A sharp bound for a sum"
Introduction "Start with a nondecreasing sequence of reals whose first entry is one. Each summand measures the drop from one to the ratio of two successive entries, divided by the square root of the latter entry. Prove that every partial sum belongs to `[0, 2)`. Then, for each `c` in that interval, find a sequence whose partial sums eventually stay above `c`."

Puzzle :
    let b (a : ℕ → ℝ) (n : ℕ) : ℝ :=
      ∑ k ∈ Finset.range n, (1 - a k / a (k + 1)) / Real.sqrt (a (k + 1))
    (∀ (a : ℕ → ℝ), a 0 = 1 → Monotone a → ∀ n : ℕ, 0 ≤ b a n ∧ b a n < 2) ∧
    (∀ c : ℝ, 0 ≤ c ∧ c < 2 → ∃ (a : ℕ → ℝ), a 0 = 1 ∧ Monotone a ∧
      ∃ N : ℕ, ∀ n ≥ N, c < b a n) := by
  Hint (hidden := true) "Compare a summand with the drop in the reciprocals of two successive square roots. For the sharpness direction, try making those reciprocals a geometric progression."
  constructor
  · intro a ha hmono n
    have pos (k : ℕ) : 0 < a k := by
      have first := hmono (Nat.zero_le k)
      rw [ha] at first
      exact lt_of_lt_of_le zero_lt_one first
    have rootPos (k : ℕ) : 0 < Real.sqrt (a k) := Real.sqrt_pos.mpr (pos k)
    constructor
    · apply Finset.sum_nonneg
      intro k _
      have h := (div_le_one (pos (k + 1))).mpr (hmono (Nat.le_succ k))
      exact div_nonneg (sub_nonneg.mpr h) (rootPos (k + 1)).le
    · have term (k : ℕ) :
          (1 - a k / a (k + 1)) / Real.sqrt (a (k + 1)) ≤
            2 * (1 / Real.sqrt (a k) - 1 / Real.sqrt (a (k + 1))) := by
        let u := Real.sqrt (a k)
        let v := Real.sqrt (a (k + 1))
        have up : 0 < u := rootPos k
        have vp : 0 < v := rootPos (k + 1)
        have order : u ≤ v := Real.sqrt_le_sqrt (hmono (Nat.le_succ k))
        have usq : u ^ 2 = a k := Real.sq_sqrt (pos k).le
        have vsq : v ^ 2 = a (k + 1) := Real.sq_sqrt (pos (k + 1)).le
        have gap : 0 ≤ 1 / u - 1 / v := sub_nonneg.mpr (one_div_le_one_div_of_le up order)
        have ratio : u / v ≤ 1 := (div_le_one vp).mpr order
        have coefficient : u / v + (u / v) ^ 2 ≤ 2 := by
          have nonnegative := div_nonneg up.le vp.le
          nlinarith only [ratio, mul_nonneg nonnegative (sub_nonneg.mpr ratio)]
        change (1 - a k / a (k + 1)) / v ≤ 2 * (1 / u - 1 / v)
        calc
          _ = (u / v + (u / v) ^ 2) * (1 / u - 1 / v) := by
            rw [← usq, ← vsq]
            field_simp [up.ne', vp.ne'] <;> ring
          _ ≤ _ := mul_le_mul_of_nonneg_right coefficient gap
      have bound : b a n ≤ 2 * (1 - 1 / Real.sqrt (a n)) := by
        calc
          _ ≤ ∑ k ∈ Finset.range n, 2 * (1 / Real.sqrt (a k) -
              1 / Real.sqrt (a (k + 1))) := Finset.sum_le_sum fun k _ => term k
          _ = _ := by
            rw [← Finset.mul_sum,
              Finset.sum_range_sub' (fun k => 1 / Real.sqrt (a k)),
              ha, Real.sqrt_one, div_one]
      have onePositive : (0 : ℝ) < 1 := one_pos
      have positive := div_pos onePositive (rootPos n)
      linarith only [bound, positive]
  · intro c hc
    let d := (c + 2) / 4
    have dpos : 0 < d := by dsimp [d]; linarith only [hc.1]
    have dlt : d < 1 := by dsimp [d]; linarith only [hc.2]
    let u (k : ℕ) := (d ^ k)⁻¹
    let a (k : ℕ) := (u k) ^ 2
    have powPos (k : ℕ) : 0 < d ^ k := pow_pos dpos k
    have uPos (k : ℕ) : 0 < u k := inv_pos.mpr (powPos k)
    have ha : a 0 = 1 := by simp [a, u]
    have hmono : Monotone a := by
      intro i j hij
      have h : 1 / d ^ i ≤ 1 / d ^ j :=
        one_div_le_one_div_of_le (powPos j) (pow_le_pow_of_le_one dpos.le dlt.le hij)
      have hu : u i ≤ u j := by simpa only [u, one_div] using h
      exact pow_le_pow_left₀ (uPos i).le hu 2
    have term (k : ℕ) :
        (1 - a k / a (k + 1)) / Real.sqrt (a (k + 1)) = (1 - d ^ 2) * d ^ (k + 1) := by
      have step : u (k + 1) = u k / d := by
        dsimp [u]
        rw [pow_succ]
        field_simp [(powPos k).ne', dpos.ne'] <;> ring
      have ratio : a k / a (k + 1) = d ^ 2 := by
        change (u k) ^ 2 / (u (k + 1)) ^ 2 = d ^ 2
        rw [step]
        field_simp [(uPos k).ne', dpos.ne'] <;> ring
      have root : Real.sqrt (a (k + 1)) = u (k + 1) := by
        change Real.sqrt ((u (k + 1)) ^ 2) = u (k + 1)
        rw [Real.sqrt_sq_eq_abs, abs_of_pos (uPos (k + 1))]
      calc
        _ = (1 - d ^ 2) * (u (k + 1))⁻¹ := by rw [ratio, root, div_eq_mul_inv]
        _ = _ := by simp [u]
    have total (n : ℕ) : b a n = d * (1 + d) * (1 - d ^ n) := by
      induction n with
      | zero => simp [b]
      | succ n ih =>
        change (∑ k ∈ Finset.range (n + 1),
          (1 - a k / a (k + 1)) / Real.sqrt (a (k + 1))) = _
        rw [Finset.sum_range_succ]
        change b a n + _ = _
        rw [ih, term, pow_succ]
        ring
    have above : c < d * (1 + d) := by
      have identity : d * (1 + d) - c = (1 - d) * (2 - d) := by dsimp [d]; ring
      have twoMinus : 0 < 2 - d := by linarith only [dlt]
      have positive := mul_pos (sub_pos.mpr dlt) twoMinus
      linarith only [identity, positive]
    have scale : 0 < d * (1 + d) := mul_pos dpos (by linarith only [dpos])
    have small : 0 < 1 - c / (d * (1 + d)) :=
      sub_pos.mpr ((div_lt_one scale).mpr above)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one small dlt
    refine ⟨a, ha, hmono, N, ?_⟩
    intro n hn
    have tail := lt_of_le_of_lt (pow_le_pow_of_le_one dpos.le dlt.le hn) hN
    rw [total, mul_comm (d * (1 + d))]
    exact (div_lt_iff₀ scale).mp (by linarith only [tail])

Conclusion "Reciprocal square roots control the upper bound by telescoping. A geometric sequence with ratio close to one makes the same bound arbitrarily sharp."

NewTactic intro constructor «have» rw exact apply «let» nlinarith change «calc» field_simp ring
  linarith dsimp simp simpa induction obtain refine
NewTheorem Nat.zero_le lt_of_lt_of_le zero_lt_one Real.sqrt_pos Finset.sum_nonneg
  div_le_one Nat.le_succ div_nonneg sub_nonneg Real.sqrt_le_sqrt Real.sq_sqrt
  one_div_le_one_div_of_le mul_nonneg mul_le_mul_of_nonneg_right Finset.sum_le_sum
  Finset.mul_sum Finset.sum_range_sub' Real.sqrt_one div_one div_pos one_pos
  pow_pos inv_pos pow_le_pow_of_le_one one_div pow_le_pow_left₀ pow_succ
  Real.sqrt_sq_eq_abs abs_of_pos div_eq_mul_inv Finset.sum_range_succ
  mul_pos sub_pos div_lt_one exists_pow_lt_of_lt_one lt_of_le_of_lt mul_comm div_lt_iff₀
