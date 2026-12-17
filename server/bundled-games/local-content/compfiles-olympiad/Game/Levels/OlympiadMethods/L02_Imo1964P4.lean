/-
Copyright (c) 2023 David Renshaw. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Renshaw
Adapted for Lean4Game: original instructions and a repeated finite-set pigeonhole argument.
-/
import Game.Puzzle
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.Card

World "OlympiadMethods"
Level 2

Title "IMO 1964, Problem 4: A topic shared by three correspondents"
Introduction "Seventeen people each correspond with every other person. Each pair writes about a single topic, chosen from three topics. Show that at least three people all write to each other about the same topic."

Puzzle (Person Topic : Type) [Fintype Person] [DecidableEq Person]
    [Fintype Topic] [DecidableEq Topic]
    (card_person : Fintype.card Person = 17) (card_topic : Fintype.card Topic = 3)
    (discusses : Person → Person → Topic)
    (discussion_sym : ∀ p q, discusses p q = discusses q p) :
    ∃ t : Topic, ∃ s : Finset Person, 2 < s.card ∧
      ∀ p ∈ s, ∀ q ∈ s, p ≠ q → discusses p q = t := by
  Hint (hidden := true) "Start with one person. Among the other sixteen, how many must write to that person about the same topic? If no pair in that group shares the topic, repeat the argument inside the group."
  have triangle (p q r : Person) (t : Topic) (hqp : q ≠ p) (hrp : r ≠ p)
      (hqr : q ≠ r) (hpq : discusses p q = t) (hpr : discusses p r = t)
      (hqr' : discusses q r = t) :
      ∃ t : Topic, ∃ s : Finset Person, 2 < s.card ∧
        ∀ u ∈ s, ∀ v ∈ s, u ≠ v → discusses u v = t := by
    refine ⟨t, {p, q, r}, ?_, ?_⟩
    · have hn : p ∉ ({q, r} : Finset Person) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨Ne.symm hqp, Ne.symm hrp⟩
      rw [Finset.card_insert_of_notMem hn]
      have hq : q ∉ ({r} : Finset Person) := by
        simpa only [Finset.mem_singleton] using hqr
      rw [Finset.card_insert_of_notMem hq, Finset.card_singleton]
      decide
    · intro u hu v hv huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | exact (huv rfl).elim | assumption | rw [discussion_sym]; assumption
  have harvest (s : Finset Person) (colors : Finset Topic) (k : ℕ)
      (hsize : colors.card * k + 1 < s.card)
      (hpalette : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → discusses p q ∈ colors) :
      ∃ p : Person, ∃ t ∈ colors, ∃ neighbors : Finset Person, k < neighbors.card ∧
        ∀ q ∈ neighbors, q ∈ s ∧ q ≠ p ∧ discusses p q = t := by
    have hpos : 0 < s.card := by omega
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    have hmap : ∀ q ∈ s.erase p, discusses p q ∈ colors := by
      intro q hq
      obtain ⟨hqp, hqs⟩ := Finset.mem_erase.mp hq
      exact hpalette p hp q hqs (Ne.symm hqp)
    have hlarge : colors.card * k < (s.erase p).card := by
      rw [Finset.card_erase_of_mem hp]
      omega
    obtain ⟨t, ht, hgroup⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmap hlarge
    refine ⟨p, t, ht, (s.erase p).filter (fun q => discusses p q = t), hgroup, ?_⟩
    intro q hq
    obtain ⟨hq', htopic⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqp, hqs⟩ := Finset.mem_erase.mp hq'
    exact ⟨hqs, hqp, htopic⟩
  have hsize : (Finset.univ : Finset Topic).card * 5 + 1 <
      (Finset.univ : Finset Person).card := by
    rw [Finset.card_univ, Finset.card_univ, card_topic, card_person]
    decide
  obtain ⟨p, t, ht, neighbors, hgroup, htopics⟩ :=
    harvest Finset.univ Finset.univ 5 hsize (fun _ _ _ _ _ => Finset.mem_univ _)
  by_cases hedge : ∃ q ∈ neighbors, ∃ r ∈ neighbors, q ≠ r ∧ discusses q r = t
  · obtain ⟨q, hq, r, hr, hqr, he⟩ := hedge
    exact triangle p q r t (htopics q hq).2.1 (htopics r hr).2.1 hqr
      (htopics q hq).2.2 (htopics r hr).2.2 he
  · let colors := (Finset.univ : Finset Topic).erase t
    have hcolors : colors.card = 2 := by
      dsimp [colors]
      rw [Finset.card_erase_of_mem ht, Finset.card_univ, card_topic]
    have hpalette : ∀ q ∈ neighbors, ∀ r ∈ neighbors, q ≠ r → discusses q r ∈ colors := by
      intro q hq r hr hqr
      exact Finset.mem_erase.mpr ⟨fun he => hedge ⟨q, hq, r, hr, hqr, he⟩, Finset.mem_univ _⟩
    have hsize' : colors.card * 2 + 1 < neighbors.card := by
      rw [hcolors]
      exact hgroup
    obtain ⟨q, u, hu, subgroup, hsubgroup, hsubtopics⟩ := harvest neighbors colors 2 hsize' hpalette
    by_cases hedge' : ∃ r ∈ subgroup, ∃ v ∈ subgroup, r ≠ v ∧ discusses r v = u
    · obtain ⟨r, hr, v, hv, hrv, he⟩ := hedge'
      exact triangle q r v u (hsubtopics r hr).2.1 (hsubtopics v hv).2.1 hrv
        (hsubtopics r hr).2.2 (hsubtopics v hv).2.2 he
    · have hlast : (colors.erase u).card = 1 := by
        rw [Finset.card_erase_of_mem hu, hcolors]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hlast
      refine ⟨w, subgroup, hsubgroup, ?_⟩
      intro r hr v hv hrv
      have hmem : discusses r v ∈ colors.erase u :=
        Finset.mem_erase.mpr ⟨fun he => hedge' ⟨r, hr, v, hv, hrv, he⟩,
          hpalette r (hsubtopics r hr).1 v (hsubtopics v hv).1 hrv⟩
      rwa [hw, Finset.mem_singleton] at hmem

Conclusion "The first group has at least six members. If it uses only two topics internally, the second group has at least three members and every internal pair must use the one remaining topic."

NewTactic «have» refine simp exact rw simpa decide intro rcases first assumption obtain omega
  by_cases «let» dsimp rwa
NewTheorem Finset.mem_insert Finset.mem_singleton not_or Ne.symm Finset.card_insert_of_notMem
  Finset.card_singleton Finset.card_pos Finset.mem_erase Finset.card_erase_of_mem
  Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to Finset.mem_filter Finset.card_univ
  Finset.mem_univ Finset.card_eq_one
