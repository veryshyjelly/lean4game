/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantin Seebach
Adapted for Lean4Game: original instructions and a proof with a uniform positive correction.
-/
import Game.Puzzle
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

World "OlympiadFoundations"
Level 4

Title "IMO 1973, Problem 6: Controlled growth between neighbors"
Introduction "Start with `n` positive real entries and a real number `q` strictly between zero and one. Construct a strictly larger entry at each index. Each ratio of consecutive new entries must lie strictly between `q` and `1 / q`, and their total must stay below the stated multiple of the original total."

Puzzle (n : ℕ) (a : Fin n → ℝ) (q : ℝ) (hn : 0 < n) (hq : q ∈ Set.Ioo 0 1)
    (ha : ∀ i, 0 < a i) :
    ∃ b : Fin n → ℝ,
      (∀ k, a k < b k) ∧
      (∀ k : ℕ, ∀ hk : k < n - 1,
        b ⟨k + 1, Nat.lt_sub_iff_add_lt.mp hk⟩ /
          b ⟨k, Nat.lt_trans (Nat.lt_succ_self k) (Nat.lt_sub_iff_add_lt.mp hk)⟩ ∈
            Set.Ioo q (1 / q)) ∧
      (∑ k, b k) < (1 + q) / (1 - q) * ∑ k, a k := by
  Hint (hidden := true) "At each index collect contributions from all original entries, damping them geometrically by their distance from that index. A small uniform correction can turn weak comparisons into strict ones."
  let d (i j : ℕ) := (i - j) + (j - i)
  let w (i j : ℕ) := q ^ d i j
  let c (i : Fin n) := ∑ j : Fin n, w i j * a j
  let T := (1 + q) / (1 - q) * ∑ j, a j
  have hq0 : 0 < q := hq.1
  have hq1 : q < 1 := hq.2
  have hden : 0 < 1 - q := sub_pos.mpr hq1
  have hwpos (i j : ℕ) : 0 < w i j := pow_pos hq0 _
  have hmajor (i : Fin n) : a i ≤ c i := by
    have hi := Finset.single_le_sum
      (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) =>
        (mul_pos (hwpos i j) (ha j)).le) (Finset.mem_univ i)
    simpa only [c, w, d, Nat.sub_self, Nat.add_zero, pow_zero, one_mul] using hi
  have hgeom (t : ℕ) : (1 - q) * (∑ k ∈ Finset.range t, q ^ (k + 1)) =
      q - q ^ (t + 1) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ q (t + 1)]
      ring
  have htail (t : ℕ) : (∑ k ∈ Finset.range t, q ^ (k + 1)) < q / (1 - q) := by
    apply (lt_div_iff₀ hden).mpr
    rw [mul_comm, hgeom]
    exact sub_lt_self _ (pow_pos hq0 _)
  have hcolumn (j : Fin n) : (∑ i : Fin n, w i j) < (1 + q) / (1 - q) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => w i j)]
    let v := (j : ℕ)
    have hsplit : v + 1 + (n - (v + 1)) = n := by
      have hj := j.isLt
      dsimp [v]
      omega
    have hleft : (∑ i ∈ Finset.range (v + 1), w i v) =
        (∑ i ∈ Finset.range v, q ^ (i + 1)) + 1 := by
      calc
        _ = ∑ i ∈ Finset.range (v + 1), q ^ (v - i) := by
          apply Finset.sum_congr rfl
          intro i hi
          have h := Finset.mem_range.mp hi
          have hz : d i v = v - i := by dsimp [d]; omega
          simp only [w, hz]
        _ = ∑ i ∈ Finset.range (v + 1), q ^ i := by
          simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect (fun i => q ^ i) (v + 1)
        _ = _ := by rw [Finset.sum_range_succ', pow_zero]
    have hright : (∑ i ∈ Finset.range (n - (v + 1)), w (v + 1 + i) v) =
        ∑ i ∈ Finset.range (n - (v + 1)), q ^ (i + 1) := by
      apply Finset.sum_congr rfl
      intro i _
      have h : d (v + 1 + i) v = i + 1 := by dsimp [d]; omega
      simp only [w, h]
    change (∑ i ∈ Finset.range n, w i v) < _
    rw [← hsplit, Finset.sum_range_add, hleft, hright]
    have heq : q / (1 - q) + 1 + q / (1 - q) = (1 + q) / (1 - q) := by
      field_simp [hden.ne'] <;> ring
    rw [← heq]
    linarith only [htail v, htail (n - (v + 1))]
  have htotal : (∑ i, c i) < T := by
    have hsum : (∑ i, c i) = ∑ j : Fin n, (∑ i : Fin n, w i j) * a j := by
      dsimp [c]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
    rw [hsum]
    dsimp [T]
    rw [Finset.mul_sum]
    have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    exact Finset.sum_lt_sum_of_nonempty hne fun j _ => mul_lt_mul_of_pos_right (hcolumn j) (ha j)
  let ε := (T - ∑ i, c i) / (2 * (n : ℝ))
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hε : 0 < ε := div_pos (sub_pos.mpr htotal) (mul_pos (by norm_num) hnR)
  let b (i : Fin n) := c i + ε
  have hb (i : Fin n) : a i < b i := by
    dsimp [b]
    linarith only [hmajor i, hε]
  have hscale (i j : ℕ) : q * (q * w i j) ≤ w i j := by
    have hqSq : q * q ≤ 1 := by
      have h := mul_lt_mul_of_pos_right hq1 hq0
      linarith only [h, hq1]
    rw [← mul_assoc]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hqSq (hwpos i j).le
  have hstep (k j : ℕ) : q * w k j ≤ w (k + 1) j ∧ q * w (k + 1) j ≤ w k j := by
    by_cases h : j ≤ k
    · have hd : d (k + 1) j = d k j + 1 := by dsimp [d]; omega
      have he : w (k + 1) j = q * w k j := by simp only [w, hd, pow_succ']
      rw [he]
      exact ⟨le_rfl, hscale _ _⟩
    · have hd : d k j = d (k + 1) j + 1 := by dsimp [d]; omega
      have he : w k j = q * w (k + 1) j := by simp only [w, hd, pow_succ']
      rw [he]
      exact ⟨hscale _ _, le_rfl⟩
  have hcompare (u v : Fin n) (h : ∀ j : Fin n, q * w u j ≤ w v j) :
      q * b u < b v := by
    have hcv : q * c u ≤ c v := by
      dsimp [c]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h j) (ha j).le
    have hδ : q * ε < ε := by simpa only [one_mul] using mul_lt_mul_of_pos_right hq1 hε
    dsimp [b]
    rw [mul_add]
    exact add_lt_add_of_le_of_lt hcv hδ
  refine ⟨b, hb, ?_, ?_⟩
  · intro k hk
    let u : Fin n := ⟨k, by omega⟩
    let v : Fin n := ⟨k + 1, by omega⟩
    have hu : 0 < b u := (ha u).trans (hb u)
    have hleft := hcompare u v fun j => (hstep k j).1
    have hright := hcompare v u fun j => (hstep k j).2
    change q < b v / b u ∧ b v / b u < 1 / q
    exact ⟨(lt_div_iff₀ hu).mpr hleft, (div_lt_div_iff₀ hu hq0).mpr (by
      simpa only [one_mul, mul_comm] using hright)⟩
  have hεsum : (n : ℝ) * ε = (T - ∑ i, c i) / 2 := by
    dsimp [ε]
    field_simp [hnR.ne'] <;> ring
  change (∑ i, b i) < T
  simp only [b, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hεsum]
  linarith only [htotal]

Conclusion "The geometric weights let neighboring entries control each other in both directions. Each column has bounded total weight, leaving enough room for the positive correction."

NewTactic «let» «have» exact simpa induction simp rw ring apply intro dsimp omega «calc» change
  field_simp refine norm_num exact_mod_cast linarith by_cases rfl
NewTheorem sub_pos pow_pos Finset.single_le_sum mul_pos Finset.mem_univ Nat.sub_self
  Nat.add_zero pow_zero one_mul Finset.sum_range_succ mul_add pow_succ lt_div_iff₀ mul_comm
  sub_lt_self Fin.sum_univ_eq_sum_range Finset.sum_congr Eq.refl Finset.mem_range
  Nat.add_sub_cancel Finset.sum_range_reflect Finset.sum_range_succ' Finset.sum_range_add
  Finset.sum_comm Finset.sum_mul Finset.mul_sum
  Finset.sum_lt_sum_of_nonempty mul_lt_mul_of_pos_right div_pos mul_assoc le_rfl pow_succ'
  Finset.sum_le_sum mul_le_mul_of_nonneg_right add_lt_add_of_le_of_lt div_lt_div_iff₀
  Finset.sum_add_distrib Finset.sum_const Finset.card_univ Fintype.card_fin nsmul_eq_mul
