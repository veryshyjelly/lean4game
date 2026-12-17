/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kimi K3
Adapted for Lean4Game: original instructions and a midpoint construction on the scalar evaluation sequence.
-/
import Game.Puzzle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Polynomial
open scoped BigOperators

namespace OlympiadSequencePolynomials

/-- The first constant translates `X`. Each subsequent constant is subtracted after squaring. -/
noncomputable def sequencePolynomial : List ℂ → Polynomial ℂ
  | [] => X
  | z :: zs => zs.foldl (fun P w => P ^ 2 - C w) (X - C z)

World "OlympiadSequences"
Level 2

Title "USA 1992, Problem 5: Merging polynomial evaluations"
Introduction "A complex polynomial `q` has degree 1992 and distinct roots. Find a list of 1992 constants such that `q` divides the polynomial obtained by subtracting the first constant from `X`, then repeatedly squaring and subtracting the next constant."

Puzzle {q : Polynomial ℂ} (hq : q.natDegree = 1992) (hq' : q.roots.Nodup) :
    ∃ zs : List ℂ, zs.length = 1992 ∧ q ∣ sequencePolynomial zs := by
  Hint (hidden := true) "Two distinct values become equal when they are squared after subtracting their midpoint. Use this to reduce the number of values the remaining constants must handle."
  have foldEval (zs : List ℂ) (R : Polynomial ℂ) (z : ℂ) :
      (zs.foldl (fun P w => P ^ 2 - C w) R).eval z =
        zs.foldl (fun u w => u ^ 2 - w) (R.eval z) := by
    induction zs generalizing R with
    | nil => rfl
    | cons w ws ih =>
      simp only [List.foldl_cons, ih, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C]
  have firstStep (c z : ℂ) (zs : List ℂ) (hzs : zs ≠ []) :
      (sequencePolynomial (c :: zs)).eval z = (sequencePolynomial zs).eval ((z - c) ^ 2) := by
    cases zs with
    | nil => exact (hzs rfl).elim
    | cons w ws =>
      simp only [sequencePolynomial, List.foldl_cons, foldEval, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  have vanish (k : ℕ) :
      ∀ S : Finset ℂ, S.Nonempty → S.card ≤ k →
        ∃ zs : List ℂ, zs.length = k ∧ ∀ w ∈ S, (sequencePolynomial zs).eval w = 0 := by
    induction k with
    | zero =>
      intro S hne hle
      have hp := Finset.card_pos.mpr hne
      omega
    | succ k ih =>
      intro S hne hle
      by_cases hk : k = 0
      · subst k
        obtain ⟨w, hw⟩ := hne
        refine ⟨[w], rfl, ?_⟩
        intro z hz
        have hz' := Finset.card_le_one.mp hle z hz w hw
        rw [hz']
        simp [sequencePolynomial]
      · have shrink : ∃ c : ℂ, (S.image (fun z => (z - c)^2)).card ≤ k := by
          by_cases hsmall : S.card ≤ k
          · exact ⟨0, le_trans Finset.card_image_le hsmall⟩
          · have htwo : 1 < S.card := by omega
            obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp htwo
            let c := (a + b) / 2
            have hopposite : a - c = -(b - c) := by dsimp [c]; ring
            have hmerge : (a - c)^2 = (b - c)^2 := by rw [hopposite, neg_sq]
            have hsub : S.image (fun z => (z - c)^2) ⊆
                (S.erase a).image (fun z => (z - c)^2) := by
              intro z hz
              obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
              by_cases hwa : w = a
              · subst w
                exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩, Eq.symm hmerge⟩
              · exact Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨hwa, hw⟩, rfl⟩
            refine ⟨c, ?_⟩
            calc
              _ ≤ ((S.erase a).image (fun z => (z - c)^2)).card := Finset.card_le_card hsub
              _ ≤ (S.erase a).card := Finset.card_image_le
              _ = S.card - 1 := Finset.card_erase_of_mem ha
              _ ≤ k := by omega
        obtain ⟨c, hc⟩ := shrink
        have hImage : (S.image (fun z => (z - c)^2)).Nonempty := hne.image _
        obtain ⟨zs, hlen, hzero⟩ := ih _ hImage hc
        have hzs : zs ≠ [] := by
          intro e
          rw [e, List.length_nil] at hlen
          omega
        refine ⟨c :: zs, by simp [hlen], ?_⟩
        intro w hw
        rw [firstStep c w zs hzs]
        exact hzero ((w - c)^2) (Finset.mem_image.mpr ⟨w, hw, rfl⟩)
  have hq0 : q ≠ 0 := by
    intro e
    rw [e, Polynomial.natDegree_zero] at hq
    norm_num at hq
  have hsplit : q.Splits := IsAlgClosed.splits q
  have hc : q.roots.toFinset.card = 1992 := by
    rw [Multiset.toFinset_card_of_nodup hq', Polynomial.splits_iff_card_roots.mp hsplit, hq]
  have hne : q.roots.toFinset.Nonempty := by
    apply Finset.card_pos.mp
    rw [hc]
    decide
  obtain ⟨zs, hlen, hzero⟩ := vanish 1992 q.roots.toFinset hne (le_of_eq hc)
  have hProduct : (∏ w ∈ q.roots.toFinset, (X - C w : Polynomial ℂ)) ∣ sequencePolynomial zs := by
    apply Finset.prod_dvd_of_coprime
    · intro a _ b _ hab
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))
    · intro a ha
      exact Polynomial.dvd_iff_isRoot.mpr (hzero a ha)
  have hRepeated : (q.roots.map (fun w => X - C w)).prod ∣ sequencePolynomial zs := by
    rw [Finset.prod_multiset_map_count]
    convert hProduct using 1
    apply Finset.prod_congr rfl
    intro w hw
    have hwr : w ∈ q.roots := by simpa using hw
    rw [Multiset.count_eq_one_of_mem hq' hwr, pow_one]
  refine ⟨zs, hlen, ?_⟩
  rw [hsplit.eq_prod_roots]
  exact (IsUnit.mul_left_dvd
    (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hq0)))).mpr
    hRepeated

Conclusion "The midpoint step reduces the set of values whenever its cardinality is too large. The resulting polynomial vanishes on every root of the original polynomial, so its distinct linear factors all divide the constructed polynomial."

NewTactic «have» induction rfl simp cases exact intro omega by_cases subst refine rw obtain
  «let» dsimp ring «calc» norm_num apply decide convert simpa
NewTheorem List.foldl_cons Polynomial.eval_sub Polynomial.eval_pow Polynomial.eval_C Polynomial.eval_X
  Finset.card_pos Finset.card_le_one le_trans Finset.card_image_le Finset.one_lt_card neg_sq
  Finset.mem_image Finset.mem_erase Ne.symm Eq.symm Finset.card_le_card Finset.card_erase_of_mem
  List.length_nil Polynomial.natDegree_zero IsAlgClosed.splits Multiset.toFinset_card_of_nodup
  Polynomial.splits_iff_card_roots le_of_eq Finset.prod_dvd_of_coprime
  Polynomial.isCoprime_X_sub_C_of_isUnit_sub isUnit_iff_ne_zero sub_ne_zero Polynomial.dvd_iff_isRoot
  Finset.prod_multiset_map_count Finset.prod_congr Multiset.count_eq_one_of_mem pow_one
  IsUnit.mul_left_dvd Polynomial.isUnit_C Polynomial.leadingCoeff_ne_zero

end OlympiadSequencePolynomials
