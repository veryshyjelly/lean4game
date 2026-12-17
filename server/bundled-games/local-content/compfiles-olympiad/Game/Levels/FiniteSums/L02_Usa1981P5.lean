/-
Copyright (c) 2023 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Renshaw
Adapted for Lean4Game: original instructions and an interval-splitting proof.
-/
import Game.Levels.FiniteSums.L01_Usa1999P4
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

World "FiniteSums"
Level 2

Title "USA 1981, Problem 5: A sum of rounded multiples"
Introduction "Fix any real number `x`, possibly negative. For each index from one through `n`, round `k * x` down to an integer and divide by `k`. Show that the sum of these terms is at most `n * x` rounded down. When `n` is zero, the sum is empty."

Puzzle (x : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, ((⌊k * x⌋ : ℝ) / k) ≤ ⌊n * x⌋ := by
  Hint (hidden := true) "Choose an index `m` where the summand is largest. Compare the last `m` terms with `m` copies of that summand, and use strong induction on the remaining prefix."
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      simp
    let f (k : ℕ) : ℝ := (⌊(k : ℝ) * x⌋ : ℝ) / k
    have hne : (Finset.Icc 1 n).Nonempty := ⟨n, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 n) f hne
    obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
    let q := n - m
    have hq : q < n := by omega
    have hsum : q + m = n := by omega
    have htail : ∑ k ∈ Finset.Ioc q n, f k ≤ (⌊(m : ℝ) * x⌋ : ℝ) := by
      calc
        ∑ k ∈ Finset.Ioc q n, f k ≤ ∑ _k ∈ Finset.Ioc q n, f m := by
          apply Finset.sum_le_sum
          intro k hk
          obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hk
          exact hmax k (Finset.mem_Icc.mpr ⟨by omega, hhi⟩)
        _ = (⌊(m : ℝ) * x⌋ : ℝ) := by
          have hcard : n - q = m := by omega
          rw [Finset.sum_const, Nat.card_Ioc, hcard, nsmul_eq_mul]
          have hm0 : (m : ℝ) ≠ 0 := by positivity
          dsimp [f]
          field_simp
    have hsplit : Finset.Icc 1 q ∪ Finset.Ioc q n = Finset.Icc 1 n := by
      ext k
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    have hdis : Disjoint (Finset.Icc 1 q) (Finset.Ioc q n) := by
      apply Finset.disjoint_left.mpr
      intro k hk hk'
      exact (not_lt_of_ge (Finset.mem_Icc.mp hk).2) (Finset.mem_Ioc.mp hk').1
    have hadd : (⌊(q : ℝ) * x⌋ : ℝ) + (⌊(m : ℝ) * x⌋ : ℝ) ≤ ⌊(n : ℝ) * x⌋ := by
      have hargs : (q : ℝ) * x + (m : ℝ) * x = (n : ℝ) * x := by
        rw [← add_mul, ← Nat.cast_add, hsum]
      have hfloor := Int.le_floor_add ((q : ℝ) * x) ((m : ℝ) * x)
      rw [hargs] at hfloor
      exact_mod_cast hfloor
    change ∑ k ∈ Finset.Icc 1 n, f k ≤ _
    rw [← hsplit, Finset.sum_union hdis]
    exact (add_le_add (ih q hq) htail).trans hadd

Conclusion "The largest summand controls a block of just the right length. The two resulting floor bounds combine by superadditivity."

NewTactic induction by_cases subst simp «let» «have» exact obtain omega «calc» apply intro rw
  positivity dsimp field_simp ext change exact_mod_cast
NewTheorem Nat.strong_induction_on Finset.mem_Icc Finset.exists_max_image Finset.sum_le_sum
  Finset.mem_Ioc Finset.sum_const Nat.card_Ioc nsmul_eq_mul Finset.mem_union Finset.disjoint_left
  not_lt_of_ge add_mul Nat.cast_add Int.le_floor_add Finset.sum_union add_le_add LE.le.trans le_rfl
