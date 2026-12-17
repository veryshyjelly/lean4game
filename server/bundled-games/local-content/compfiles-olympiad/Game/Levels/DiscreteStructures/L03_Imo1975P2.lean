/-
Copyright (c) 2024 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InternLM-MATH LEAN Formalizer v0.1, Shahar Blumentzvaig
Adapted for Lean4Game: original instructions and an infinite-fiber pigeonhole proof.
-/
import Game.Puzzle
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

World "DiscreteStructures"
Level 3

Title "IMO 1975, Problem 2: Repeating remainders in a sequence"
Introduction "Fix one term of a strictly increasing sequence of positive integers. Find arbitrarily late terms that are positive integer combinations of the fixed term and some term with a larger index than the fixed one."

Puzzle (a : ℕ → ℤ) (apos : ∀ i : ℕ, 0 < a i) (ha : ∀ i : ℕ, a i < a (i + 1)) :
    ∀ i n₀ : ℕ, ∃ n, n₀ ≤ n ∧ ∃ r s j : ℕ,
      a n = r * a i + s * a j ∧ i < j ∧ 0 < r ∧ 0 < s := by
  Hint (hidden := true) "Use the fixed term as a modulus. Infinitely many indices share one remainder, which lets you choose two indices past any prescribed threshold."
  intro i n₀
  have modulus := apos i
  have remainderNonneg (j : ℕ) : 0 ≤ a j % a i := Int.emod_nonneg _ (ne_of_gt modulus)
  let residue (j : ℕ) : Fin (a i).natAbs :=
    ⟨(a j % a i).toNat, by
      have less := Int.emod_lt_of_pos (a j) modulus
      have h₁ := Int.toNat_of_nonneg (remainderNonneg j)
      have h₂ := Int.natAbs_of_nonneg modulus.le
      omega⟩
  obtain ⟨t, infinite⟩ := Finite.exists_infinite_fiber residue
  have unbounded := Set.Infinite.exists_gt (Set.infinite_coe_iff.mp infinite)
  obtain ⟨j, hj, hji⟩ := unbounded (max i n₀)
  obtain ⟨n, hn, hnj⟩ := unbounded j
  have hresJ : residue j = t := hj
  have hresN : residue n = t := hn
  have hmod : a j ≡ a n [ZMOD a i] := by
    have h := congrArg Fin.val (hresJ.trans hresN.symm)
    change (a j % a i).toNat = (a n % a i).toNat at h
    change a j % a i = a n % a i
    have hj₀ := remainderNonneg j
    have hn₀ := remainderNonneg n
    omega
  obtain ⟨q, relation⟩ := Int.modEq_iff_dvd.mp hmod
  have hdiff : 0 < a n - a j := sub_pos.mpr (strictMono_nat_of_lt_succ ha hnj)
  have hq : 0 < q := by
    by_contra! h
    have hp := mul_nonpos_of_nonneg_of_nonpos modulus.le h
    omega
  refine ⟨n, by omega, q.toNat, 1, j, ?_, by omega, by omega, by omega⟩
  simp only [Int.toNat_of_nonneg hq.le, Nat.cast_one, one_mul]
  linarith only [relation]

Conclusion "The difference of the two terms with matching remainders is a positive multiple of the fixed term. Adding back the earlier term gives the required combination."

NewTactic intro «have» «let» omega obtain change by_contra! refine simp linarith
NewTheorem Int.emod_nonneg ne_of_gt Int.emod_lt_of_pos Int.toNat_of_nonneg Int.natAbs_of_nonneg
  Finite.exists_infinite_fiber Set.infinite_coe_iff Set.Infinite.exists_gt
  congrArg Fin.val Int.modEq_iff_dvd sub_pos strictMono_nat_of_lt_succ
  mul_nonpos_of_nonneg_of_nonpos Nat.cast_one one_mul
