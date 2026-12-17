/-
Copyright (c) 2024 David Renshaw. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Renshaw, Benpigchu
Adapted for Lean4Game: original instructions and a construction counting neighbors on both sides of a translation.
-/
import Game.Puzzle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Separation.Connected

World "OlympiadMethods"
Level 5

Title "IMO 1971, Problem 5: A prescribed number of unit neighbors"
Introduction "Given any natural number `m`, construct a finite nonempty set of points in the Euclidean plane. Each point should have exactly `m` other points of the set at distance one."

Puzzle (m : ℕ) : ∃ S : Set (EuclideanSpace ℝ (Fin 2)), S.Nonempty ∧ S.Finite ∧
    ∀ s ∈ S, {t ∈ S | dist s t = 1}.encard = m := by
  Hint (hidden := true) "Translate one copy of an existing set by a unit vector. Only finitely many directions would make unrelated points from the two copies coincide or become unit neighbors."
  classical
  have circle : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).Infinite := by
    apply IsPreconnected.infinite_of_nontrivial
    · apply isPreconnected_sphere
      rw [← Module.finrank_eq_rank (R := ℝ) (M := (EuclideanSpace ℝ (Fin 2))), finrank_euclideanSpace_fin]
      norm_num
    · refine ⟨EuclideanSpace.single 0 1, ?_, EuclideanSpace.single 1 1, ?_, ?_⟩
      · simp [Metric.mem_sphere, dist_zero_right, PiLp.norm_single]
      · simp [Metric.mem_sphere, dist_zero_right, PiLp.norm_single]
      · intro he
        have hcoord := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) he
        simp at hcoord
  have intersect (p : EuclideanSpace ℝ (Fin 2)) (hp : p ≠ 0) :
      ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∩ Metric.sphere p 1).Finite := by
    let A : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨0, 1⟩
    let B : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨p, 1⟩
    have hAB : A ≠ B := by
      intro he
      have hc : (0 : EuclideanSpace ℝ (Fin 2)) = p := congrArg EuclideanGeometry.Sphere.center he
      exact hp (Eq.symm hc)
    change ((A : Set (EuclideanSpace ℝ (Fin 2))) ∩ (B : Set (EuclideanSpace ℝ (Fin 2)))).Finite
    by_contra hf
    have hinf : ((A : Set (EuclideanSpace ℝ (Fin 2))) ∩ (B : Set (EuclideanSpace ℝ (Fin 2)))).Infinite := hf
    obtain ⟨a, ha, b, hb, hab⟩ := hinf.nontrivial
    obtain ⟨c, hc, hcn⟩ := (hinf.sdiff (Set.toFinite {a, b})).nonempty
    have hne : c ≠ a ∧ c ≠ b := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hcn
    have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
    rcases EuclideanGeometry.eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
      hd hAB hab ha.1 hb.1 hc.1 ha.2 hb.2 hc.2 with h | h
    · exact hne.1 h
    · exact hne.2 h
  induction m with
  | zero =>
    refine ⟨{0}, Set.singleton_nonempty _, Set.finite_singleton _, ?_⟩
    intro s hs
    rw [Nat.cast_zero, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
    rintro t ⟨ht, hdist⟩
    rw [Set.mem_singleton_iff] at hs ht
    rw [hs, ht, dist_self] at hdist
    norm_num at hdist
  | succ m ih =>
    obtain ⟨S, hSn, hSf, hSm⟩ := ih
    let C := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
    let D := ⋃ s ∈ S, ⋃ t ∈ S, ({s - t} : Set (EuclideanSpace ℝ (Fin 2)))
    let E := fun s t : EuclideanSpace ℝ (Fin 2) => if s = t then (∅ : Set (EuclideanSpace ℝ (Fin 2))) else C ∩ Metric.sphere (s - t) 1
    let F := ⋃ s ∈ S, ⋃ t ∈ S, E s t
    have hD : D.Finite := hSf.biUnion (fun s _ => hSf.biUnion (fun t _ => Set.finite_singleton (s - t)))
    have hF : F.Finite := by
      apply hSf.biUnion
      intro s _
      apply hSf.biUnion
      intro t _
      by_cases h : s = t
      · simp [E, h]
      · simpa [E, h] using intersect (s - t) (sub_ne_zero.mpr h)
    obtain ⟨d, hd, havoid⟩ := (circle.sdiff (hD.union hF)).nonempty
    have hDavoid : ∀ s ∈ S, ∀ t ∈ S, s - t ≠ d := by
      intro s hs t ht he
      apply havoid
      exact Or.inl (Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hs, Set.mem_iUnion.mpr
        ⟨t, Set.mem_iUnion.mpr ⟨ht, Set.mem_singleton_iff.mpr (Eq.symm he)⟩⟩⟩⟩)
    have away (s : EuclideanSpace ℝ (Fin 2)) (hs : s ∈ S) : s + d ∉ S := by
      intro hsd
      exact hDavoid (s + d) hsd s hs (add_sub_cancel_left s d)
    have across (s : EuclideanSpace ℝ (Fin 2)) (hs : s ∈ S) (t : EuclideanSpace ℝ (Fin 2)) (ht : t ∈ S) :
        dist s (t + d) = 1 ↔ s = t := by
      constructor
      · intro hdist
        by_contra hne
        have hmove : dist d (s - t) = dist s (t + d) := by
          rw [dist_eq_norm, dist_eq_norm]
          have hsub : d - (s - t) = -(s - (t + d)) := by abel
          rw [hsub, norm_neg]
        have hm : d ∈ E s t := by
          simp only [E, if_neg hne, Set.mem_inter_iff, Metric.mem_sphere]
          exact ⟨hd, hmove.trans hdist⟩
        exact havoid (Or.inr (Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hs,
          Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨ht, hm⟩⟩⟩⟩))
      · rintro rfl
        rw [dist_eq_norm', add_sub_cancel_left, ← dist_zero_right]
        exact hd
    let shift : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun s => s + d
    let T := shift '' S
    have hShift : Function.Injective shift := add_left_injective d
    refine ⟨S ∪ T, Set.union_nonempty.mpr (Or.inl hSn), hSf.union (hSf.image shift), ?_⟩
    intro s hs
    rcases hs with hs | ⟨s, hs, rfl⟩
    · have hNbr : {t ∈ S ∪ T | dist s t = 1} = {t ∈ S | dist s t = 1} ∪ {shift s} := by
        ext t
        constructor
        · rintro ⟨(ht | ⟨u, hu, rfl⟩), hdist⟩
          · exact Or.inl ⟨ht, hdist⟩
          · exact Or.inr (Set.mem_singleton_iff.mpr (congrArg shift (Eq.symm ((across s hs u hu).mp hdist))))
        · rintro (⟨ht, hdist⟩ | he)
          · exact ⟨Or.inl ht, hdist⟩
          · have he' : t = shift s := Set.mem_singleton_iff.mp he
            subst t
            exact ⟨Or.inr ⟨s, hs, rfl⟩, (across s hs s hs).mpr rfl⟩
      have hDis : Disjoint {t ∈ S | dist s t = 1} {shift s} := by
        rw [Set.disjoint_singleton_right]
        rintro ⟨hsd, _⟩
        exact away s hs hsd
      rw [hNbr, Set.encard_union_eq hDis, Set.encard_singleton, hSm s hs, Nat.cast_succ]
    · have hNbr : {t ∈ S ∪ T | dist (shift s) t = 1} =
          (shift '' {t ∈ S | dist s t = 1}) ∪ {s} := by
        ext t
        constructor
        · rintro ⟨(ht | ⟨u, hu, rfl⟩), hdist⟩
          · have hst : t = s := (across t ht s hs).mp ((dist_comm t (shift s)).trans hdist)
            exact Or.inr (Set.mem_singleton_iff.mpr hst)
          · have hst : dist s u = 1 := by simpa only [shift, dist_add_right] using hdist
            exact Or.inl ⟨u, ⟨hu, hst⟩, rfl⟩
        · rintro (⟨u, ⟨hu, hdist⟩, rfl⟩ | he)
          · exact ⟨Or.inr ⟨u, hu, rfl⟩, by simpa only [shift, dist_add_right] using hdist⟩
          · have he' : t = s := Set.mem_singleton_iff.mp he
            subst t
            exact ⟨Or.inl hs, (dist_comm (shift s) s).trans ((across s hs s hs).mpr rfl)⟩
      have hDis : Disjoint (shift '' {t ∈ S | dist s t = 1}) {s} := by
        rw [Set.disjoint_singleton_right]
        rintro ⟨u, ⟨hu, _⟩, he⟩
        apply away u hu
        change shift u ∈ S
        rw [he]
        exact hs
      rw [hNbr, Set.encard_union_eq hDis, Set.encard_singleton,
        hShift.encard_image, hSm s hs, Nat.cast_succ]

Conclusion "Each point keeps its old neighbors within its copy and gains one new neighbor in the other copy. The choice of translation rules out every other crossing connection."

NewTactic classical «have» apply rw norm_num refine simp intro «let» exact change by_contra obtain simpa
  rcases induction rintro by_cases constructor subst ext abel
NewTheorem IsPreconnected.infinite_of_nontrivial isPreconnected_sphere Module.finrank_eq_rank
  finrank_euclideanSpace_fin Metric.mem_sphere dist_zero_right PiLp.norm_single congrArg Eq.symm
  Set.Infinite.nontrivial Set.Infinite.sdiff Set.Infinite.nonempty Set.toFinite Set.mem_insert_iff
  Set.mem_singleton_iff not_or EuclideanGeometry.eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
  Set.singleton_nonempty Set.finite_singleton Nat.cast_zero Set.encard_eq_zero
  Set.eq_empty_iff_forall_notMem dist_self Set.Finite.biUnion sub_ne_zero Set.Finite.union
  Or.inl Or.inr Set.mem_iUnion add_sub_cancel_left dist_eq_norm norm_neg if_neg Set.mem_inter_iff
  dist_eq_norm' add_left_injective Set.union_nonempty Set.Finite.image
  Set.disjoint_singleton_right Set.encard_union_eq Set.encard_singleton Nat.cast_succ dist_comm dist_add_right
