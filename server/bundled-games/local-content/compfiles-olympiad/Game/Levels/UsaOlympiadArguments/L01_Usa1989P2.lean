/-
Copyright (c) 2026 Kimi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kimi K3
Adapted for Lean4Game: original instructions and an incidence count within the level proof.
-/
import Game.Puzzle
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Sym.Sym2

open scoped BigOperators

World "UsaOlympiadArguments"
Level 1

Title "USA 1989, Problem 2: Six games with twelve players"
Introduction "Twenty players have played fourteen two-player games with no repeated pair, and everyone has played at least once. Prove that six of the games can be chosen so that they involve twelve distinct players."

Puzzle (G : SimpleGraph (Fin 20)) [DecidableRel G.Adj]
    (hcard : G.edgeFinset.card = 14)
    (hdeg : ∀ v : Fin 20, 1 ≤ G.degree v) :
    ∃ s : Finset (Sym2 (Fin 20)), s ⊆ G.edgeFinset ∧ s.card = 6 ∧
      (s.biUnion Sym2.toFinset).card = 12 := by
  Hint (hidden := true) "Each player can mark one incident edge. Count all unmarked incidences and see how many edges can be removed for having at least one."
  have incident (v : Fin 20) : (G.incidenceFinset v).Nonempty := by
    rw [← Finset.card_pos, SimpleGraph.card_incidenceFinset_eq_degree]
    exact hdeg v
  let marked (v : Fin 20) : Sym2 (Fin 20) := (incident v).choose
  let discarded := Finset.univ.biUnion (fun v => (G.incidenceFinset v).erase (marked v))
  have hmarked (v : Fin 20) : marked v ∈ G.incidenceFinset v := (incident v).choose_spec
  have hsub : discarded ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp he
    exact G.incidenceFinset_subset v (Finset.mem_erase.mp hv).2
  have hcount : discarded.card ≤ ∑ v : Fin 20, (G.degree v - 1) := by
    calc
      discarded.card ≤ ∑ v : Fin 20, ((G.incidenceFinset v).erase (marked v)).card :=
        Finset.card_biUnion_le
      _ = ∑ v : Fin 20, (G.degree v - 1) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [Finset.card_erase_of_mem (hmarked v), SimpleGraph.card_incidenceFinset_eq_degree]
  have hsum : (∑ v : Fin 20, (G.degree v - 1)) + 20 = 28 := by
    have hc : (20 : ℕ) = ∑ _v : Fin 20, (1 : ℕ) := by simp
    calc
      _ = ∑ v : Fin 20, ((G.degree v - 1) + 1) := by
        rw [Finset.sum_add_distrib]
        exact congrArg (fun k : ℕ => (∑ v : Fin 20, (G.degree v - 1)) + k) hc
      _ = ∑ v : Fin 20, G.degree v := by
        apply Finset.sum_congr rfl
        intro v _
        exact Nat.sub_add_cancel (hdeg v)
      _ = 28 := by
        rw [SimpleGraph.sum_degrees_eq_twice_card_edges, hcard] <;> decide
  let remaining := G.edgeFinset \ discarded
  have hremain : 6 ≤ remaining.card := by
    change 6 ≤ (G.edgeFinset \ discarded).card
    rw [Finset.card_sdiff_of_subset hsub, hcard]
    omega
  obtain ⟨s, hs, hsc⟩ := Finset.exists_subset_card_eq hremain
  have hsE : s ⊆ G.edgeFinset := hs.trans Finset.sdiff_subset
  have onlyMarked (e : Sym2 (Fin 20)) (he : e ∈ s) (v : Fin 20)
      (hv : v ∈ e.toFinset) : e = marked v := by
    obtain ⟨heE, heD⟩ := Finset.mem_sdiff.mp (hs he)
    by_contra heM
    have hv' := Sym2.mem_toFinset.mp hv
    have heI : e ∈ G.incidenceFinset v :=
      SimpleGraph.mem_incidenceFinset.mpr ⟨SimpleGraph.mem_edgeFinset.mp heE, hv'⟩
    exact heD (Finset.mem_biUnion.mpr
      ⟨v, Finset.mem_univ v, Finset.mem_erase.mpr ⟨heM, heI⟩⟩)
  have hpair : (s : Set (Sym2 (Fin 20))).PairwiseDisjoint Sym2.toFinset := by
    intro e he f hf hef
    apply Finset.disjoint_left.mpr
    intro v hve hvf
    exact hef (Eq.trans (onlyMarked e (Finset.mem_coe.mp he) v hve)
      (Eq.symm (onlyMarked f (Finset.mem_coe.mp hf) v hvf)))
  refine ⟨s, hsE, hsc, ?_⟩
  rw [Finset.card_biUnion hpair]
  calc
    _ = ∑ _e ∈ s, (2 : ℕ) := by
      apply Finset.sum_congr rfl
      intro e he
      exact Sym2.card_toFinset_of_not_isDiag e (SimpleGraph.not_isDiag_of_mem_edgeFinset (hsE he))
    _ = 12 := by simp [hsc]

Conclusion "Every remaining edge must be the marked edge of both its endpoints. These edges have disjoint endpoints, and counting the unmarked incidences guarantees that at least six remain."

NewTactic «have» rw exact «let» intro obtain «calc» apply rfl simp decide change omega by_contra refine
NewTheorem Finset.card_pos SimpleGraph.card_incidenceFinset_eq_degree Finset.mem_biUnion
  SimpleGraph.incidenceFinset_subset Finset.mem_erase Finset.card_biUnion_le Finset.sum_congr
  Finset.card_erase_of_mem Finset.sum_add_distrib congrArg Nat.sub_add_cancel
  SimpleGraph.sum_degrees_eq_twice_card_edges Finset.card_sdiff_of_subset Finset.exists_subset_card_eq
  Finset.sdiff_subset Finset.mem_sdiff Sym2.mem_toFinset SimpleGraph.mem_incidenceFinset
  SimpleGraph.mem_edgeFinset Finset.mem_univ Finset.disjoint_left Eq.trans Eq.symm Finset.mem_coe
  Finset.card_biUnion Sym2.card_toFinset_of_not_isDiag SimpleGraph.not_isDiag_of_mem_edgeFinset
