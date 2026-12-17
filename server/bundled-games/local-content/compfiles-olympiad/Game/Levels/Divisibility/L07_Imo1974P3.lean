/-
Copyright (c) 2025 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Roozbeh Yousefzadeh
Adapted for Lean4Game: original instructions and a grouped binomial expansion using the quadratic norm.
-/
import Game.Levels.Divisibility.L06_Imo1982P4
import Mathlib.NumberTheory.Zsqrtd.Basic

open scoped BigOperators

World "Divisibility"
Level 7

Title "IMO 1974, Problem 3: A binomial sum modulo five"
Introduction "Take the odd-indexed binomial coefficients of order `2 * n + 1`, weighting the coefficient at `2 * k + 1` by `2 ^ (3 * k)`. Prove that the resulting sum is never a multiple of five. In `Zsqrtd 8`, `Zsqrtd.sqrtd` denotes a formal square root of eight, and `.im` gives its coefficient."

Puzzle (n : ℕ) : ¬ 5 ∣ ∑ k ∈ Finset.range (n + 1),
    Nat.choose (2 * n + 1) (2 * k + 1) * 2 ^ (3 * k) := by
  Hint (hidden := true) "Expand the odd power of `Zsqrtd.sqrtd + 1` and collect its square-root coefficient. If that coefficient vanished modulo five, what would the norm say about the square of the real coefficient?"
  intro hd
  let s : Zsqrtd 8 := Zsqrtd.sqrtd
  let p : Zsqrtd 8 := (s + 1) ^ (2*n+1)
  have hs : s ^ 2 = (8 : Zsqrtd 8) := by
    rw [pow_two]
    exact Zsqrtd.dmuld
  have hp (f : ℕ → Zsqrtd 8) (m : ℕ) :
      ∑ i ∈ Finset.range (2*m), f i = ∑ i ∈ Finset.range m, (f (2*i) + f (2*i+1)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have he : 2 * (m + 1) = (2*m+1)+1 := by omega
      rw [he, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc]
  let im : Zsqrtd 8 →+ ℤ := ⟨⟨Zsqrtd.im, rfl⟩, Zsqrtd.im_add⟩
  have him : p.im = ∑ k ∈ Finset.range (n + 1),
      (Nat.choose (2*n+1) (2*k+1) : ℤ) * 8 ^ k := by
    have he : 2*n+1+1 = 2*(n+1) := by omega
    dsimp only [p]
    rw [add_pow, he, hp]
    change im (∑ k ∈ Finset.range (n+1), _) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    change (s^(2*k) * 1^(2*n+1-2*k) * ↑((2*n+1).choose (2*k)) +
      s^(2*k+1) * 1^(2*n+1-(2*k+1)) * ↑((2*n+1).choose (2*k+1))).im = _
    rw [pow_succ s (2*k), pow_mul s 2 k, hs]
    have h8 : (8 : Zsqrtd 8) = ((8 : ℤ) : Zsqrtd 8) := rfl
    rw [h8, ← Int.cast_pow]
    simp only [s, one_pow, mul_one, Zsqrtd.im_add, Zsqrtd.im_mul, Zsqrtd.re_mul,
      Zsqrtd.re_intCast, Zsqrtd.im_intCast, Zsqrtd.re_natCast, Zsqrtd.im_natCast,
      Zsqrtd.re_sqrtd, Zsqrtd.im_sqrtd]
    ring
  have hz := (ZMod.natCast_eq_zero_iff _ 5).2 hd
  push_cast at hz
  have hz' : (p.im : ZMod 5) = 0 := by
    rw [him]
    push_cast
    have h8 : (2 : ZMod 5)^3 = 8 := by decide
    simpa only [pow_mul, h8] using hz
  have hbase : (s+1).norm = -7 := by
    norm_num [s, Zsqrtd.norm_def, Zsqrtd.re_add, Zsqrtd.im_add]
  have hnorm : p.norm = (-7)^(2*n+1) := by
    change Zsqrtd.normMonoidHom ((s+1)^(2*n+1)) = _
    rw [map_pow]
    change (s+1).norm ^ (2*n+1) = _
    rw [hbase]
  have hc := congrArg (fun t : ℤ ↦ (t : ZMod 5)) hnorm
  rw [Zsqrtd.norm_def] at hc
  push_cast at hc
  have ht : (-7 : ZMod 5)^2 = -1 := by decide
  have hterm : (8 : ZMod 5) * (p.im : ZMod 5) * (p.im : ZMod 5) = 0 := by
    rw [hz']
    ring
  rw [hterm, sub_zero, pow_succ, pow_mul, ht] at hc
  have hn : ∀ x : ZMod 5, x*x ≠ 1 * -7 ∧ x*x ≠ (-1) * -7 := by decide
  obtain h | h := neg_one_pow_eq_or (ZMod 5) n
  · rw [h] at hc
    exact (hn (p.re : ZMod 5)).1 hc
  · rw [h] at hc
    exact (hn (p.re : ZMod 5)).2 hc

Conclusion "A zero square-root coefficient modulo five would make the norm a square. But the norm is an odd power of minus seven, which is always a nonsquare modulo five."

NewTactic change norm_num decide simpa
NewTheorem pow_two Zsqrtd.dmuld Finset.sum_range_succ add_assoc Zsqrtd.im_add add_pow map_sum
  Finset.sum_congr pow_succ pow_mul Zsqrtd.im_mul Zsqrtd.re_mul Int.cast_pow
  ZMod.natCast_eq_zero_iff Zsqrtd.norm_def Zsqrtd.re_add map_pow congrArg
  sub_zero neg_one_pow_eq_or Zsqrtd.re_intCast Zsqrtd.im_intCast Zsqrtd.re_natCast Zsqrtd.im_natCast
  Zsqrtd.re_sqrtd Zsqrtd.im_sqrtd one_pow
