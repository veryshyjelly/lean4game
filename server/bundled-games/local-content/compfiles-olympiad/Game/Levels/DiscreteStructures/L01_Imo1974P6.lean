/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kimi K3
Adapted for Lean4Game: original instructions and a sign-independent bound at the least input.
-/
import Game.Puzzle
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum

World "DiscreteStructures"
Level 1

Title "IMO 1974, Problem 6: Integral inputs with square value one"
Introduction "A nonconstant polynomial has integer coefficients. Count the distinct integer inputs at which its value has square one. Prove that there are at most two more such inputs than the degree."

Puzzle (P : Polynomial ℤ) (hP : 0 < P.natDegree) :
    {k : ℤ | P.eval k ^ 2 = 1}.ncard ≤ P.natDegree + 2 := by
  Hint (hidden := true) "Start at the smallest input with a value of either sign. For an input with the opposite value, compare the difference of the inputs to the difference of their polynomial values."
  have valueRoots (v : ℤ) :
      ({k : ℤ | P.eval k = v} : Set ℤ).Finite ∧
        {k : ℤ | P.eval k = v}.ncard ≤ P.natDegree := by
    let Q := P - Polynomial.C v
    have degree : Q.natDegree = P.natDegree := by
      dsimp [Q]
      apply Polynomial.natDegree_sub_eq_left_of_natDegree_lt
      rw [Polynomial.natDegree_C]
      exact hP
    have hQ : Q ≠ 0 := by
      intro h
      rw [← degree, h, Polynomial.natDegree_zero] at hP
      omega
    have rootSet : {k : ℤ | P.eval k = v} = ↑(Q.roots.toFinset) := by
      ext k
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ,
        Polynomial.IsRoot.def, Q, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero]
    rw [rootSet, Set.ncard_coe_finset]
    refine ⟨Finset.finite_toSet _, ?_⟩
    rw [← degree]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' Q)
  let positive : Set ℤ := {k : ℤ | P.eval k = 1}
  let negative : Set ℤ := {k : ℤ | P.eval k = -1}
  have split : {k : ℤ | P.eval k ^ 2 = 1} = positive ∪ negative := by
    ext k
    simp only [positive, negative, Set.mem_union, Set.mem_ofPred_eq, sq_eq_one_iff]
  rw [split]
  by_cases nonempty : (positive ∪ negative).Nonempty
  · have plus := valueRoots 1
    have minus := valueRoots (-1)
    have finite : (positive ∪ negative).Finite := plus.1.union minus.1
    obtain ⟨k₀, hk₀⟩ := nonempty
    obtain ⟨r, hr, least⟩ := Finset.exists_min_image finite.toFinset id
      ⟨k₀, finite.mem_toFinset.mpr hk₀⟩
    have hrSign : P.eval r = 1 ∨ P.eval r = -1 := by
      simpa only [positive, negative, Set.mem_union, Set.mem_ofPred_eq] using
        (finite.mem_toFinset.mp hr)
    have opposite (v : ℤ) (hSign : v = 1 ∨ v = -1) (hv : P.eval r = v) :
        {k : ℤ | P.eval k = -v}.ncard ≤ 2 := by
      have subset : {k : ℤ | P.eval k = -v} ⊆ ({r + 1, r + 2} : Set ℤ) := by
        intro k hk
        change P.eval k = -v at hk
        have kMember : k ∈ positive ∪ negative := by
          rcases hSign with hs | hs <;> simp [positive, negative, hk, hs]
        have hkLower : r ≤ k := least k (finite.mem_toFinset.mpr kMember)
        have hkNe : k ≠ r := by
          intro e
          subst k
          rw [hv] at hk
          rcases hSign with hs | hs <;> rw [hs] at hk <;> norm_num at hk
        have divisibility := Polynomial.sub_dvd_eval_sub k r P
        rw [hk, hv] at divisibility
        have hTwo : k - r ∣ (2 : ℤ) := by
          rcases hSign with hs | hs
          · have difference : -(1 : ℤ) - 1 = -(2 : ℤ) := by norm_num
            rw [hs, difference, dvd_neg] at divisibility
            exact divisibility
          · have difference : -(-1 : ℤ) - (-1) = 2 := by norm_num
            rwa [hs, difference] at divisibility
        have twoPositive : (0 : ℤ) < 2 := by norm_num
        have upper := Int.le_of_dvd twoPositive hTwo
        have pair : k = r + 1 ∨ k = r + 2 := by omega
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using pair
      have bound := Set.ncard_le_ncard subset ((Set.finite_singleton (r + 2)).insert (r + 1))
      rwa [Set.ncard_pair (by omega)] at bound
    rcases hrSign with hrPos | hrNeg
    · have small : negative.ncard ≤ 2 := opposite 1 (Or.inl rfl) hrPos
      exact (Set.ncard_union_le positive negative).trans (Nat.add_le_add plus.2 small)
    · have small : positive.ncard ≤ 2 := by
        simpa only [positive, neg_neg] using opposite (-1) (Or.inr rfl) hrNeg
      have total := (Set.ncard_union_le positive negative).trans (Nat.add_le_add small minus.2)
      simpa only [Nat.add_comm] using total
  · rw [Set.not_nonempty_iff_eq_empty] at nonempty
    rw [nonempty, Set.ncard_empty]
    omega

Conclusion "Every input with the opposite sign lies one or two steps from the least input. The degree bounds the number of inputs that share the least input’s sign."

NewTactic «have» «let» dsimp apply rw exact intro omega ext simp refine simpa by_cases obtain
  change rcases subst norm_num rwa
NewTheorem Polynomial.natDegree_sub_eq_left_of_natDegree_lt Polynomial.natDegree_C Polynomial.natDegree_zero Set.mem_ofPred_eq
  Finset.mem_coe Multiset.mem_toFinset Polynomial.mem_roots Polynomial.IsRoot.def Polynomial.eval_sub Polynomial.eval_C sub_eq_zero
  Set.ncard_coe_finset Finset.finite_toSet Multiset.toFinset_card_le Polynomial.card_roots'
  Set.mem_union sq_eq_one_iff Set.Finite.union Finset.exists_min_image Set.Finite.mem_toFinset
  Polynomial.sub_dvd_eval_sub dvd_neg Int.le_of_dvd Set.mem_insert_iff Set.mem_singleton_iff
  Set.ncard_le_ncard Set.finite_singleton Set.Finite.insert Set.ncard_pair
  Or.inl Or.inr neg_neg Set.ncard_union_le Nat.add_le_add Nat.add_comm
  Set.not_nonempty_iff_eq_empty Set.ncard_empty
