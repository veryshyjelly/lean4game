/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantin Seebach
Adapted for Lean4Game: original instructions and a first-hop proof of the recurrences.
-/
import Game.Puzzle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open SimpleGraph
open scoped BigOperators

World "CompetitionArguments"
Level 2

Title "IMO 1979, Problem 6: First arrivals on an octagon"
Introduction "A frog starts at vertex 0 of an octagon and jumps along one edge each turn. It stops on first reaching the opposite vertex 4. Prove the given formulas for the numbers of walks of odd and even length. A walk may revisit any vertex other than 4."

Puzzle (n : ℕ) (npos : 0 < n) :
    let a := fun k : ℕ => Set.ncard {w : (cycleGraph 8).Walk 0 4 |
      (4 : Fin 8) ∉ w.support.dropLast ∧ w.length = k}
    a (2 * n - 1) = 0 ∧ (a (2 * n) : ℝ) =
      ((2 + Real.sqrt 2) ^ (n - 1) - (2 - Real.sqrt 2) ^ (n - 1)) / Real.sqrt 2 := by
  Hint (hidden := true) "Split a walk at its first step. Reflection exchanges the two routes away from the starting vertex, and two steps return to the even-numbered vertices."
  let G := cycleGraph 8
  let Tail (v : Fin 8) (k : ℕ) := {w : G.Walk v 4 // (4 : Fin 8) ∉ w.support.dropLast ∧ w.length = k}
  let cnt (v : Fin 8) (k : ℕ) := Nat.card (Tail v k)
  have finiteTail (v : Fin 8) (k : ℕ) : Finite (Tail v k) := by
    apply Finite.of_injective (f := fun (w : Tail v k) => (⟨w.1, w.2.2⟩ : {p : G.Walk v 4 // p.length = k}))
    intro p q h
    exact Subtype.ext (congrArg (fun q : {w : G.Walk v 4 // w.length = k} => q.val) h)
  have adj : ∀ u v : Fin 8, G.Adj u v ↔ v = u + 1 ∨ v = u - 1 := by
    change ∀ u v : Fin 8, (cycleGraph 8).Adj u v ↔ v = u + 1 ∨ v = u - 1
    decide
  have adjNe : ∀ u : Fin 8, u + 1 ≠ u - 1 := by decide
  have tailCons (u v : Fin 8) (hu : u ≠ 4) (he : G.Adj u v) (w : G.Walk v 4) :
      (4 : Fin 8) ∉ (Walk.cons he w).support.dropLast ↔ (4 : Fin 8) ∉ w.support.dropLast := by
    rw [Walk.support_cons, List.dropLast_cons_of_ne_nil w.support_ne_nil]
    simp [Ne.symm hu]
  have firstHop (u : Fin 8) (hu : u ≠ 4) (k : ℕ) :
      Tail u (k + 1) ≃ Σ v : {v : Fin 8 // G.Adj u v}, Tail v.val k := by
    let forward : Tail u (k + 1) → Σ v : {v : Fin 8 // G.Adj u v}, Tail v.val k := by
      rintro ⟨w, hterminal, hlen⟩
      cases w with
      | nil => simp at hlen
      | cons he w =>
        exact ⟨⟨_, he⟩, ⟨w, (tailCons u _ hu he w).mp hterminal, Nat.succ.inj hlen⟩⟩
    let backward : (Σ v : {v : Fin 8 // G.Adj u v}, Tail v.val k) → Tail u (k + 1) := by
      rintro ⟨⟨v, he⟩, ⟨w, hterminal, hlen⟩⟩
      exact ⟨Walk.cons he w, (tailCons u v hu he w).mpr hterminal, congrArg Nat.succ hlen⟩
    refine ⟨forward, backward, ?_, ?_⟩
    · rintro ⟨w, hterminal, hlen⟩
      cases w with
      | nil => simp at hlen
      | cons he w => rfl
    · rintro ⟨⟨v, he⟩, ⟨w, hterminal, hlen⟩⟩
      rfl
  have hop (u : Fin 8) (hu : u ≠ 4) (k : ℕ) :
      cnt u (k + 1) = cnt (u + 1) k + cnt (u - 1) k := by
    let N := {v : Fin 8 // G.Adj u v}
    letI : Fintype N := Fintype.ofFinite _
    letI (v : N) : Finite (Tail v.val k) := finiteTail _ _
    have hc := Nat.card_congr (firstHop u hu k)
    rw [Nat.card_sigma] at hc
    change cnt u (k + 1) = ∑ v : N, cnt v.val k at hc
    have hImage : (Finset.univ.image (fun v : N => v.val)) = {u + 1, u - 1} := by
      ext v
      simp [N, adj]
    have hsum : (∑ v : N, cnt v.val k) =
        ∑ v ∈ (Finset.univ.image (fun v : N => v.val)), cnt v k := by
      rw [Finset.sum_image]
      intro v _ w _ he
      exact Subtype.ext he
    rw [hsum, hImage] at hc
    simpa [Finset.sum_insert, adjNe u] using hc
  have stop (k : ℕ) : cnt 4 (k + 1) = 0 := by
    apply Nat.card_eq_zero.mpr
    left
    constructor
    rintro ⟨w, ht, hl⟩
    cases w with
    | nil => simp at hl
    | cons he w =>
      rw [Walk.support_cons, List.dropLast_cons_of_ne_nil w.support_ne_nil] at ht
      exact ht List.mem_cons_self
  have zeroOther (u : Fin 8) (hu : u ≠ 4) : cnt u 0 = 0 := by
    apply Nat.card_eq_zero.mpr
    left
    constructor
    rintro ⟨w, ht, hl⟩
    cases w with
    | nil => exact hu rfl
    | cons he w => simp at hl
  have zeroDest : cnt 4 0 = 1 := by
    letI : Nonempty (Tail 4 0) := ⟨⟨Walk.nil, by simp, rfl⟩⟩
    have nilOnly (w : Tail 4 0) : w.val = Walk.nil := by
      obtain ⟨w, ht, hl⟩ := w
      cases w with
      | nil => rfl
      | cons he w => simp at hl
    letI : Subsingleton (Tail 4 0) := ⟨fun x y => Subtype.ext ((nilOnly x).trans (Eq.symm (nilOnly y)))⟩
    exact Nat.card_unique
  have step0 (k : ℕ) : cnt 0 (k + 1) = cnt 1 k + cnt 7 k := hop 0 (by decide) k
  have step1 (k : ℕ) : cnt 1 (k + 1) = cnt 2 k + cnt 0 k := hop 1 (by decide) k
  have step2 (k : ℕ) : cnt 2 (k + 1) = cnt 3 k + cnt 1 k := hop 2 (by decide) k
  have step3 (k : ℕ) : cnt 3 (k + 1) = cnt 4 k + cnt 2 k := hop 3 (by decide) k
  have step5 (k : ℕ) : cnt 5 (k + 1) = cnt 6 k + cnt 4 k := hop 5 (by decide) k
  have step6 (k : ℕ) : cnt 6 (k + 1) = cnt 7 k + cnt 5 k := hop 6 (by decide) k
  have step7 (k : ℕ) : cnt 7 (k + 1) = cnt 0 k + cnt 6 k := hop 7 (by decide) k
  have mirror (k : ℕ) : cnt 1 k = cnt 7 k ∧ cnt 2 k = cnt 6 k ∧ cnt 3 k = cnt 5 k := by
    induction k with
    | zero =>
      rw [zeroOther 1 (by decide), zeroOther 7 (by decide), zeroOther 2 (by decide),
        zeroOther 6 (by decide), zeroOther 3 (by decide), zeroOther 5 (by decide)]
      exact ⟨rfl, rfl, rfl⟩
    | succ k ih =>
      have one := step1 k
      have two := step2 k
      have three := step3 k
      have five := step5 k
      have six := step6 k
      have seven := step7 k
      exact ⟨by omega, by omega, by omega⟩
  have recA (k : ℕ) : cnt 0 (k + 2) = 2 * cnt 0 k + 2 * cnt 2 k := by
    have h0 : cnt 0 (k + 2) = cnt 1 (k + 1) + cnt 7 (k + 1) := step0 (k + 1)
    rw [h0, step1 k, step7 k, ← (mirror k).2.1]
    omega
  have recB (k : ℕ) (hk : 0 < k) : cnt 2 (k + 2) = cnt 0 k + 2 * cnt 2 k := by
    have h2 : cnt 2 (k + 2) = cnt 3 (k + 1) + cnt 1 (k + 1) := step2 (k + 1)
    have h4 : cnt 4 k = 0 := by
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      exact stop l
    rw [h2, step3 k, step1 k, h4]
    omega
  have baseA : cnt 0 2 = 0 := by
    have h := recA 0
    rw [zeroOther 0 (by decide), zeroOther 2 (by decide)] at h
    exact h
  have baseB : cnt 2 2 = 1 := by
    have h2 : cnt 2 2 = cnt 3 1 + cnt 1 1 := step2 1
    rw [h2, step3 0, step1 0, zeroDest, zeroOther 0 (by decide), zeroOther 2 (by decide)] <;> decide
  let t := Real.sqrt 2
  have ht : t ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq : t ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv : (1 : ℝ) / t = t / 2 := by
    apply (div_eq_div_iff ht (by norm_num)).mpr
    nlinarith only [hsq]
  have updateA (x y : ℝ) :
      2 * ((x - y) / t) + 2 * ((x + y) / 2) = ((2 + t) * x - (2 - t) * y) / t := by
    field_simp [ht] <;> ring
  have updateB (x y : ℝ) :
      (x - y) / t + 2 * ((x + y) / 2) = ((2 + t) * x + (2 - t) * y) / 2 := by
    calc
      (x - y) / t + 2 * ((x + y) / 2) = (x - y) * (1 / t) + (x + y) := by ring
      _ = ((2 + t) * x + (2 - t) * y) / 2 := by rw [hinv]; ring
  have closed (k : ℕ) :
      (cnt 0 (2 * (k + 1)) : ℝ) = ((2 + t) ^ k - (2 - t) ^ k) / t ∧
      (cnt 2 (2 * (k + 1)) : ℝ) = ((2 + t) ^ k + (2 - t) ^ k) / 2 := by
    induction k with
    | zero => norm_num [baseA, baseB]
    | succ k ih =>
      have hk : 2 * (k + 1) > 0 := by omega
      have he : 2 * (k + 1 + 1) = 2 * (k + 1) + 2 := by omega
      constructor
      · rw [he, recA, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ih.1, ih.2, pow_succ, pow_succ]
        simpa only [Nat.cast_ofNat, mul_comm] using updateA ((2 + t) ^ k) ((2 - t) ^ k)
      · rw [he, recB _ hk, Nat.cast_add, Nat.cast_mul, ih.1, ih.2, pow_succ, pow_succ]
        simpa only [Nat.cast_ofNat, mul_comm] using updateB ((2 + t) ^ k) ((2 - t) ^ k)
  have edgeParity : ∀ u v : Fin 8, v = u + 1 ∨ v = u - 1 →
      (u.val + v.val) % 2 = 1 := by decide
  have parity {u v : Fin 8} (w : G.Walk u v) :
      w.length % 2 = (u.val + v.val) % 2 := by
    induction w with
    | nil =>
      simp only [Walk.length_nil]
      omega
    | @cons u x v he w ih =>
      have hEdge := edgeParity u x ((adj u x).mp he)
      simp only [Walk.length_cons]
      omega
  change cnt 0 (2 * n - 1) = 0 ∧ (cnt 0 (2 * n) : ℝ) = ((2 + t) ^ (n - 1) - (2 - t) ^ (n - 1)) / t
  constructor
  · apply Nat.card_eq_zero.mpr
    left
    constructor
    intro w
    have hEven := parity w.val
    change w.val.length % 2 = 0 at hEven
    have hl := w.2.2
    change w.val.length = 2 * n - 1 at hl
    omega
  · have h := (closed (n - 1)).1
    have he : n - 1 + 1 = n := by omega
    rw [he] at h
    exact h

Conclusion "The first hop gives two possible origins for the rest of a walk. Pairing reflected vertices yields two coupled recurrences for even lengths. The cycle alternates between even and odd vertices, so an odd-length walk cannot reach the opposite vertex."

NewTactic «let» «have» apply intro exact change decide rw simp rintro cases refine rfl «letI» ext
  simpa left constructor obtain induction omega norm_num nlinarith field_simp ring «calc»
NewTheorem Finite.of_injective Subtype.ext congrArg SimpleGraph.Walk.support_cons List.dropLast_cons_of_ne_nil
  SimpleGraph.Walk.support_ne_nil SimpleGraph.Walk.length_nil SimpleGraph.Walk.length_cons Ne.symm Nat.succ.inj Nat.card_congr Nat.card_sigma Finset.sum_image
  Finset.sum_insert Nat.card_eq_zero List.mem_cons_self Eq.symm Nat.card_unique
  Nat.exists_eq_succ_of_ne_zero Nat.ne_of_gt Real.sqrt_ne_zero' Real.sq_sqrt div_eq_div_iff
  Nat.cast_add Nat.cast_mul Nat.cast_ofNat pow_succ mul_comm
