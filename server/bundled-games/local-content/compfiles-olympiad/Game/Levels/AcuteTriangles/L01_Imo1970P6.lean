/-
Copyright (c) 2024 David Renshaw. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Renshaw
Adapted for Lean4Game: original instructions, an inner-product proof for four points,
and two incidence counts.
-/
import Game.Puzzle
import Game.Levels.AcuteTriangles.VectorBalance
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Geometry.Euclidean.Simplex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

open scoped BigOperators EuclideanGeometry Real RealInnerProductSpace
open EuclideanGeometry

/-- Points in the real Euclidean plane. -/
abbrev AcuteTrianglePoint := EuclideanSpace ℝ (Fin 2)

World "AcuteTriangles"
Level 1

Title "IMO 1970, Problem 6: Counting acute triangles"
Introduction "Choose three of the hundred points in the plane, with each three-element subset counted once. No three of the points lie on a line. Prove that at most seven tenths of the resulting triangles have three acute angles."

Puzzle (P : Fin 100 → AcuteTrianglePoint)
    (hP : ∀ a b c : Fin 100,
      List.Nodup [a, b, c] → ¬ Collinear ℝ {P a, P b, P c}) :
    let cardAll := Nat.card {s : Finset (Fin 100) | s.card = 3}
    let cardAcute := Nat.card {s : Finset (Fin 100) | s.card = 3 ∧
      ∃ a b c : Fin 100, s = {a, b, c} ∧
        ∃ t : Affine.Triangle ℝ AcuteTrianglePoint,
          ![P a, P b, P c] = t.points ∧ t.AcuteAngled}
    (cardAcute : ℚ) / cardAll ≤ 7 / 10 := by
  Hint (hidden := true) "First look for a nonacute triangle among any four points. Then compare how many four-point sets and three-point sets fit inside a fixed five-point set."
  classical
  let acute (s : Finset (Fin 100)) := ∃ a b c : Fin 100, s = {a, b, c} ∧
    ∃ t : Affine.Triangle ℝ AcuteTrianglePoint,
      ![P a, P b, P c] = t.points ∧ t.AcuteAngled
  have nc (i j k : Fin 100) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      ¬ Collinear ℝ {P i, P j, P k} := hP i j k (by simp [hij, hik, hjk])
  have dne (i j k : Fin 100) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : P i ≠ P j := by
    intro hsame
    have hc := nc i j k hij hik hjk
    rw [hsame, Set.insert_idem] at hc
    exact hc (collinear_pair ℝ (P j) (P k))
  have positiveInner {u v : AcuteTrianglePoint} (hu : u ≠ 0) (hv : v ≠ 0)
      (ha : InnerProductGeometry.angle u v < π / 2) : 0 < ⟪u, v⟫ := by
    have hc := Real.cos_pos_of_mem_Ioo
      ⟨by linarith only [InnerProductGeometry.angle_nonneg u v, Real.pi_pos], ha⟩
    rw [InnerProductGeometry.cos_angle] at hc
    have hnorm := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
    exact (div_pos_iff_of_pos_right hnorm).mp hc
  have tripleInner (i j k : Fin 100) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (ha : acute {i, j, k}) : 0 < ⟪P j - P i, P k - P i⟫ := by
    obtain ⟨a, b, c, hs, t, ht, hat⟩ := ha
    have labels : ∀ z ∈ ({i, j, k} : Finset (Fin 100)), ∃ q : Fin 3, P z = t.points q := by
      intro z hz
      rw [hs] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      obtain rfl | rfl | rfl := hz
      · exact ⟨0, congrFun ht 0⟩
      · exact ⟨1, congrFun ht 1⟩
      · exact ⟨2, congrFun ht 2⟩
    obtain ⟨r, hr⟩ := labels i (by simp)
    obtain ⟨s, hsb⟩ := labels j (by simp)
    obtain ⟨u, hu⟩ := labels k (by simp)
    have dpij := dne i j k hij hik hjk
    have dpik := dne i k j hik hij (Ne.symm hjk)
    have dpjk := dne j k i hjk (Ne.symm hij) (Ne.symm hik)
    have hrs : r ≠ s := by
      intro h
      rw [h] at hr
      exact dpij (Eq.trans hr (Eq.symm hsb))
    have hru : r ≠ u := by
      intro h
      rw [h] at hr
      exact dpik (Eq.trans hr (Eq.symm hu))
    have hsu : s ≠ u := by
      intro h
      rw [h] at hsb
      exact dpjk (Eq.trans hsb (Eq.symm hu))
    have hangle := hat s r u (Ne.symm hrs) hsu hru
    rw [← hr, ← hsb, ← hu] at hangle
    exact positiveInner (sub_ne_zero.mpr (Ne.symm dpij))
      (sub_ne_zero.mpr (Ne.symm dpik)) hangle
  have independentThree {X Y Z : AcuteTrianglePoint} {a b c : ℝ}
      (hcol : ¬ Collinear ℝ ({X, Y, Z} : Set AcuteTrianglePoint))
      (hs : a + b + c = 0) (hv : a • X + b • Y + c • Z = 0) :
      a = 0 ∧ b = 0 ∧ c = 0 := by
    have hi := affineIndependent_iff_not_collinear_set.mpr hcol
    rw [affineIndependent_iff_of_fintype] at hi
    have hw : ∑ i, ![a, b, c] i = 0 := by
      rw [Fin.sum_univ_three]
      simpa using hs
    have he := hi ![a, b, c] hw (by
      rw [Finset.weightedVSub_eq_linear_combination _ hw, Fin.sum_univ_three]
      simpa using hv)
    exact ⟨he 0, he 1, he 2⟩
  have four (X : Fin 4 → AcuteTrianglePoint)
      (hx : Function.Injective X)
      (noncol : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → ¬ Collinear ℝ {X i, X j, X k})
      (ac : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → 0 < ⟪X j - X i, X k - X i⟫) :
      False := by
    have interior (i j k l : Fin 4) (hi : i ≠ j) (hk : i ≠ k) (hl : i ≠ l)
        (hjk : j ≠ k) (hjl : j ≠ l) {p q r : ℝ}
        (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
        (hv : p • (X j - X i) + q • (X k - X i) + r • (X l - X i) = 0) : False := by
      have he := congrArg (fun v : AcuteTrianglePoint => ⟪X j - X i, v⟫) hv
      simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at he
      have hj := real_inner_self_pos.mpr (sub_ne_zero.mpr (fun h => hi (Eq.symm (hx h))))
      linarith only [he, mul_pos hp hj, mul_pos hq (ac i j k hi hk hjk),
        mul_pos hr (ac i j l hi hl hjl)]
    have pairs (i j k l : Fin 4)
        (hi : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
        {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
        (hm : a + b = c + d) (hv : a • X i + b • X j = c • X k + d • X l) : False := by
      have hi' := congrArg (fun v : AcuteTrianglePoint => ⟪X i, v⟫) hv
      have hj' := congrArg (fun v : AcuteTrianglePoint => ⟪v, X j⟫) hv
      have hk' := congrArg (fun v : AcuteTrianglePoint => ⟪X k, v⟫) hv
      have hl' := congrArg (fun v : AcuteTrianglePoint => ⟪v, X l⟫) hv
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
        at hi' hj' hk' hl'
      have hzero :
          c * ⟪X i - X k, X j - X k⟫ + d * ⟪X i - X l, X j - X l⟫ +
            a * ⟪X k - X i, X l - X i⟫ + b * ⟪X k - X j, X l - X j⟫ = 0 := by
        simp only [inner_sub_left, inner_sub_right]
        linear_combination hi' + hj' - hk' - hl' + (⟪X k, X l⟫ - ⟪X i, X j⟫) * hm
      linarith only [hzero,
        mul_pos hc (ac k i j (Ne.symm hik) (Ne.symm hjk) hi),
        mul_pos hd (ac l i j (Ne.symm hil) (Ne.symm hjl) hi),
        mul_pos ha (ac i k l hik hil hkl), mul_pos hb (ac j k l hjk hjl hkl)]
    have hd : ¬ AffineIndependent ℝ X := by
      intro hi
      have hc := hi.card_le_finrank_succ
      have hf : Module.finrank ℝ ↥(vectorSpan ℝ (Set.range X)) ≤ 2 :=
        le_trans (Submodule.finrank_le _) finrank_euclideanSpace_fin.le
      rw [Fintype.card_fin] at hc
      omega
    rw [affineIndependent_iff_of_fintype] at hd
    push Not at hd
    obtain ⟨w, hs, hv, hn⟩ := hd
    rw [Finset.weightedVSub_eq_linear_combination _ hs, Fin.sum_univ_four] at hv
    rw [Fin.sum_univ_four] at hs
    have hw : ∀ j, w j ≠ 0 := by
      intro j hj
      have hall : w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0 := by
        fin_cases j
        · have hz : w 0 = 0 := hj
          have hs' : w 1 + w 2 + w 3 = 0 := by
            rw [hz, zero_add] at hs
            exact hs
          have hv' : w 1 • X 1 + w 2 • X 2 + w 3 • X 3 = 0 := by
            rw [hz, zero_smul, zero_add] at hv
            exact hv
          have ht := independentThree (noncol 1 2 3 (by decide) (by decide) (by decide)) hs' hv'
          exact ⟨hz, ht⟩
        · have hz : w 1 = 0 := hj
          have hs' : w 0 + w 2 + w 3 = 0 := by
            rw [hz, add_zero] at hs
            exact hs
          have hv' : w 0 • X 0 + w 2 • X 2 + w 3 • X 3 = 0 := by
            rw [hz, zero_smul, add_zero] at hv
            exact hv
          have ht := independentThree (noncol 0 2 3 (by decide) (by decide) (by decide)) hs' hv'
          exact ⟨ht.1, hz, ht.2⟩
        · have hz : w 2 = 0 := hj
          have hs' : w 0 + w 1 + w 3 = 0 := by
            rw [hz, add_zero] at hs
            exact hs
          have hv' : w 0 • X 0 + w 1 • X 1 + w 3 • X 3 = 0 := by
            rw [hz, zero_smul, add_zero] at hv
            exact hv
          have ht := independentThree (noncol 0 1 3 (by decide) (by decide) (by decide)) hs' hv'
          exact ⟨ht.1, ht.2.1, hz, ht.2.2⟩
        · have hz : w 3 = 0 := hj
          have hs' : w 0 + w 1 + w 2 = 0 := by
            rw [hz, add_zero] at hs
            exact hs
          have hv' : w 0 • X 0 + w 1 • X 1 + w 2 • X 2 = 0 := by
            rw [hz, zero_smul, add_zero] at hv
            exact hv
          have ht := independentThree (noncol 0 1 2 (by decide) (by decide) (by decide)) hs' hv'
          exact ⟨ht.1, ht.2.1, ht.2.2, hz⟩
      obtain ⟨i, hi⟩ := hn
      fin_cases i <;> first | exact hi hall.1 | exact hi hall.2.1 |
        exact hi hall.2.2.1 | exact hi hall.2.2.2
    have signed (v : Fin 4 → ℝ) (sv : v 0 + v 1 + v 2 + v 3 = 0)
        (vv : v 0 • X 0 + v 1 • X 1 + v 2 • X 2 + v 3 • X 3 = 0)
        (nv : ∀ j, v j ≠ 0) (p0 : 0 < v 0) : False := by
      obtain s1 | s1 := lt_or_gt_of_ne (nv 1) <;>
        obtain s2 | s2 := lt_or_gt_of_ne (nv 2) <;>
        obtain s3 | s3 := lt_or_gt_of_ne (nv 3)
      · apply interior 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
          (neg_pos.mpr s1) (neg_pos.mpr s2) (neg_pos.mpr s3)
        exact VectorBalance.recentre (a := -v 0) (by linarith only [sv]) (VectorBalance.negate vv)
      · apply pairs 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          p0 s3 (neg_pos.mpr s1) (neg_pos.mpr s2) (by linarith only [sv])
        apply VectorBalance.split
        simpa only [add_assoc, add_left_comm, add_comm] using vv
      · apply pairs 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          p0 s2 (neg_pos.mpr s1) (neg_pos.mpr s3) (by linarith only [sv])
        apply VectorBalance.split
        simpa only [add_assoc, add_left_comm, add_comm] using vv
      · apply interior 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) p0 s2 s3
        apply VectorBalance.recentre (a := v 1)
        · linarith only [sv]
        · simpa only [add_assoc, add_left_comm, add_comm] using vv
      · apply pairs 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          p0 s1 (neg_pos.mpr s2) (neg_pos.mpr s3) (by linarith only [sv])
        exact VectorBalance.split vv
      · apply interior 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) p0 s1 s3
        apply VectorBalance.recentre (a := v 2)
        · linarith only [sv]
        · simpa only [add_assoc, add_left_comm, add_comm] using vv
      · apply interior 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) p0 s1 s2
        apply VectorBalance.recentre (a := v 3)
        · linarith only [sv]
        · simpa only [add_assoc, add_left_comm, add_comm] using vv
      · linarith only [p0, s1, s2, s3, sv]
    obtain h0 | h0 := lt_or_gt_of_ne (hw 0)
    · refine signed (fun i => -w i) (by linarith only [hs]) (VectorBalance.negate hv) ?_ (neg_pos.mpr h0)
      intro i
      simpa using hw i
    · exact signed w hs hv hw h0
  have fourSubset (s : Finset (Fin 100)) (hs : s.card = 4) :
      ∃ w ∈ s.powersetCard 3, ¬ acute w := by
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_four.mp hs
    by_contra hn
    push Not at hn
    let indices : Fin 4 → Fin 100 := ![a, b, c, d]
    have indexIn (i : Fin 4) : indices i ∈ ({a, b, c, d} : Finset (Fin 100)) := by
      fin_cases i
      · exact Finset.mem_insert.mpr (Or.inl rfl)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl rfl)))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr
          (Finset.mem_insert.mpr (Or.inl rfl)))))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr
          (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))))))
    have iInject : Function.Injective indices := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact False.elim (hab hij)
      · exact False.elim (hac hij)
      · exact False.elim (had hij)
      · exact False.elim (hab (Eq.symm hij))
      · rfl
      · exact False.elim (hbc hij)
      · exact False.elim (hbd hij)
      · exact False.elim (hac (Eq.symm hij))
      · exact False.elim (hbc (Eq.symm hij))
      · rfl
      · exact False.elim (hcd hij)
      · exact False.elim (had (Eq.symm hij))
      · exact False.elim (hbd (Eq.symm hij))
      · exact False.elim (hcd (Eq.symm hij))
      · rfl
    let X := P ∘ indices
    have xInject : Function.Injective X := by
      intro i j he
      by_contra hij
      have third : ∀ i j : Fin 4, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k := by decide
      obtain ⟨k, hik, hjk⟩ := third i j hij
      exact dne (indices i) (indices j) (indices k) (Function.Injective.ne iInject hij)
        (Function.Injective.ne iInject hik) (Function.Injective.ne iInject hjk) he
    apply four X xInject
    · intro i j k hij hik hjk
      exact nc (indices i) (indices j) (indices k) (Function.Injective.ne iInject hij)
        (Function.Injective.ne iInject hik) (Function.Injective.ne iInject hjk)
    · intro i j k hij hik hjk
      have ha := Function.Injective.ne iInject hij
      have hb := Function.Injective.ne iInject hik
      have hc := Function.Injective.ne iInject hjk
      have ht : ({indices i, indices j, indices k} : Finset (Fin 100)) ∈
          ({a, b, c, d} : Finset (Fin 100)).powersetCard 3 := by
        apply Finset.mem_powersetCard.mpr
        refine ⟨?_, Finset.card_eq_three.mpr ⟨_, _, _, ha, hb, hc, rfl⟩⟩
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        obtain rfl | rfl | rfl := hq
        · exact indexIn i
        · exact indexIn j
        · exact indexIn k
      exact tripleInner (indices i) (indices j) (indices k) ha hb hc (hn _ ht)
  let bad (s : Finset (Fin 100)) := (s.powersetCard 3).filter (fun w => ¬ acute w)
  have below (s u : Finset (Fin 100)) (hu : u ⊆ s) :
      ((bad s).filter fun w => w ⊆ u) = bad u := by
    ext w
    simp only [bad, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨⟨_, hcard⟩, ha⟩, hsub⟩
      exact ⟨⟨hsub, hcard⟩, ha⟩
    · rintro ⟨⟨hsub, hcard⟩, ha⟩
      exact ⟨⟨⟨hsub.trans hu, hcard⟩, ha⟩, hsub⟩
  have extensions {w s : Finset (Fin 100)} (hsub : w ⊆ s) (k : ℕ) :
      ((s.powersetCard (w.card + k)).filter (fun u => w ⊆ u)).card =
        (s.card - w.card).choose k := by
    rw [← Finset.card_sdiff_of_subset hsub, ← Finset.card_powersetCard k (s \ w)]
    apply Finset.card_bij' (fun u _ => u \ w) (fun v _ => v ∪ w)
    · intro u hu
      obtain ⟨hm, hwu⟩ := Finset.mem_filter.mp hu
      obtain ⟨hus, hc⟩ := Finset.mem_powersetCard.mp hm
      apply Finset.mem_powersetCard.mpr
      refine ⟨Finset.sdiff_subset_sdiff hus (Finset.Subset.refl w), ?_⟩
      rw [Finset.card_sdiff_of_subset hwu, hc]
      omega
    · intro v hv
      obtain ⟨hvs, hc⟩ := Finset.mem_powersetCard.mp hv
      have hdis : Disjoint v w := Finset.disjoint_of_subset_left hvs Finset.sdiff_disjoint
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.union_subset (hvs.trans Finset.sdiff_subset)
          hsub, ?_⟩, Finset.subset_union_right⟩
      rw [Finset.card_union_of_disjoint hdis, hc]
      omega
    · intro u hu
      exact Finset.sdiff_union_of_subset (Finset.mem_filter.mp hu).2
    · intro v hv
      have hvs := (Finset.mem_powersetCard.mp hv).1
      have hdis : Disjoint v w := Finset.disjoint_of_subset_left hvs Finset.sdiff_disjoint
      rw [Finset.union_sdiff_right, hdis.sdiff_eq_left]
  have incidence (K L : Finset (Finset (Fin 100))) (p q : ℕ)
      (hK : ∀ w ∈ K, (L.filter fun u => w ⊆ u).card = q)
      (hL : ∀ u ∈ L, p ≤ (K.filter fun w => w ⊆ u).card) :
      L.card * p ≤ K.card * q := by
    have hcount := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := K) (t := L) (r := fun w u => w ⊆ u)
    change (∑ w ∈ K, (L.filter fun u => w ⊆ u).card) =
      ∑ u ∈ L, (K.filter fun w => w ⊆ u).card at hcount
    calc
      L.card * p = ∑ _u ∈ L, p := Eq.symm (Finset.sum_const_nat (fun _ _ => rfl))
      _ ≤ ∑ u ∈ L, (K.filter fun w => w ⊆ u).card := Finset.sum_le_sum hL
      _ = ∑ w ∈ K, (L.filter fun u => w ⊆ u).card := Eq.symm hcount
      _ = K.card * q := Finset.sum_const_nat hK
  have fiveSubset (s : Finset (Fin 100)) (hs : s.card = 5) : 3 ≤ (bad s).card := by
    have hK : ∀ w ∈ bad s, ((s.powersetCard 4).filter fun u => w ⊆ u).card = 2 := by
      intro w hw
      have ⟨hws, hc⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hw).1
      have hsize : 4 = w.card + 1 := by omega
      rw [hsize, extensions hws 1, hs, hc] <;> decide
    have hL : ∀ u ∈ s.powersetCard 4, 1 ≤ ((bad s).filter fun w => w ⊆ u).card := by
      intro u hu
      obtain ⟨hus, hc⟩ := Finset.mem_powersetCard.mp hu
      rw [below s u hus]
      obtain ⟨w, hw, hn⟩ := fourSubset u hc
      exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hn⟩⟩
    have hi := incidence (bad s) (s.powersetCard 4) 1 2 hK hL
    rw [Finset.card_powersetCard, hs] at hi
    have h5 : (5 : ℕ).choose 4 = 5 := by decide
    rw [h5] at hi
    omega
  let U : Finset (Fin 100) := Finset.univ
  have uCard : U.card = 100 := by simp only [U, Finset.card_univ, Fintype.card_fin]
  have hK : ∀ w ∈ bad U, ((U.powersetCard 5).filter fun u => w ⊆ u).card = 4656 := by
    intro w hw
    have ⟨hws, hc⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hw).1
    have hsize : 5 = w.card + 2 := by omega
    rw [hsize, extensions hws 2, uCard, hc]
    rw [Nat.choose_eq_descFactorial_div_factorial] <;> decide
  have hL : ∀ u ∈ U.powersetCard 5, 3 ≤ ((bad U).filter fun w => w ⊆ u).card := by
    intro u hu
    obtain ⟨hus, hc⟩ := Finset.mem_powersetCard.mp hu
    rw [below U u hus]
    exact fiveSubset u hc
  have hbound := incidence (bad U) (U.powersetCard 5) 3 4656 hK hL
  have fiveCount : (U.powersetCard 5).card = 75287520 := by
    rw [Finset.card_powersetCard, uCard, Nat.choose_eq_descFactorial_div_factorial]
    rfl
  rw [fiveCount] at hbound
  have badBound : 48510 ≤ (bad U).card := by omega
  have threeCount : (U.powersetCard 3).card = 161700 := by
    rw [Finset.card_powersetCard, uCard, Nat.choose_eq_descFactorial_div_factorial]
    rfl
  have allEq : cardAll = 161700 := by
    calc
      cardAll = (U.powersetCard 3).card := by
        exact Nat.subtype_card _ (fun u => by simp [U, Finset.mem_powersetCard])
      _ = _ := threeCount
  have acuteEq : cardAcute = ((U.powersetCard 3).filter acute).card := by
    change Nat.card {s : Finset (Fin 100) | s.card = 3 ∧ acute s} = _
    exact Nat.subtype_card _ (fun u => by
      simp only [U, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Set.mem_ofPred_eq])
  have hsplit := Finset.card_filter_add_card_filter_not (s := U.powersetCard 3) (p := acute)
  change ((U.powersetCard 3).filter acute).card + (bad U).card = _ at hsplit
  have acuteBound : ((U.powersetCard 3).filter acute).card ≤ 113190 := by omega
  have acuteRat : (((U.powersetCard 3).filter acute).card : ℚ) ≤ 113190 := by
    exact_mod_cast acuteBound
  rw [allEq, acuteEq, div_le_iff₀ (by norm_num : (0 : ℚ) < ((161700 : ℕ) : ℚ))]
  linarith only [acuteRat]

Conclusion "Every four-point set contains a nonacute triple. Counting inclusions first inside five-point sets and then across all the points gives at least 48,510 nonacute triples out of 161,700."

NewTactic classical intro «let» «have» simp rw exact linarith obtain decide «calc» by_contra
  simpa fin_cases omega push refine apply linear_combination change ext
  constructor rintro rfl exact_mod_cast norm_num first
NewDefinition AcuteTrianglePoint
NewTheorem Set.insert_idem collinear_pair Real.cos_pos_of_mem_Ioo InnerProductGeometry.angle_nonneg
  Real.pi_pos InnerProductGeometry.cos_angle mul_pos norm_pos_iff div_pos_iff_of_pos_right
  Finset.mem_insert Finset.mem_singleton congrFun Ne.symm Eq.trans Eq.symm sub_ne_zero
  affineIndependent_iff_not_collinear_set affineIndependent_iff_of_fintype Fin.sum_univ_three
  Finset.weightedVSub_eq_linear_combination congrArg inner_add_right real_inner_smul_right
  inner_zero_right real_inner_self_pos inner_add_left real_inner_smul_left inner_sub_left
  inner_sub_right AffineIndependent.card_le_finrank_succ le_trans Submodule.finrank_le
  finrank_euclideanSpace_fin Fintype.card_fin Fin.sum_univ_four lt_or_gt_of_ne neg_pos
  Finset.card_eq_four Function.Injective.ne Finset.mem_powersetCard Finset.card_eq_three
  Finset.mem_filter Finset.Subset.trans Finset.card_sdiff_of_subset Finset.card_powersetCard
  Finset.card_bij' Finset.sdiff_subset_sdiff Finset.Subset.refl Finset.disjoint_of_subset_left
  Finset.sdiff_disjoint Finset.union_subset Finset.sdiff_subset Finset.subset_union_right
  Finset.card_union_of_disjoint Finset.sdiff_union_of_subset Finset.union_sdiff_right
  Disjoint.sdiff_eq_left Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow Finset.sum_const_nat
  Finset.sum_le_sum Finset.card_pos Nat.choose_eq_descFactorial_div_factorial Nat.subtype_card
  Finset.card_filter_add_card_filter_not div_le_iff₀ Finset.card_univ Finset.subset_univ true_and
  Set.mem_ofPred_eq zero_add add_zero zero_smul Or.inl Or.inr False.elim add_assoc add_left_comm add_comm
  VectorBalance.recentre VectorBalance.split VectorBalance.negate
