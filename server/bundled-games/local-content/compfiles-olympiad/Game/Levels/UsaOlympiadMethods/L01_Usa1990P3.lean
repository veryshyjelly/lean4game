/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kimi K3
Adapted for Lean4Game: original instructions, generic interval constructions, and
finite checks of the two offset patterns.
-/
import Game.Puzzle
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime

/-- A circular arrangement has coprime entries across each cyclic edge. -/
def usaCoprimeCircle {k : ℕ} [NeZero k] (a : Fin k → ℕ) : Prop :=
  ∀ i : Fin k, Nat.Coprime (a i) (a (i + 1))

World "UsaOlympiadMethods"
Level 1

Title "USA 1990, Problem 3: Two coprime circles"
Introduction "Start with 33 consecutive natural numbers, the first of which is positive and odd. Use each number exactly once to make circles of sizes 14 and 19. Prove that the two neighbors across every cyclic edge can be made relatively prime."

Puzzle (n : ℕ) (hn : Odd n) (_hn0 : 0 < n) :
    ∃ a : Fin 14 → ℕ, ∃ b : Fin 19 → ℕ,
      Function.Injective a ∧ Function.Injective b ∧
      Disjoint (Finset.univ.image a) (Finset.univ.image b) ∧
      Finset.univ.image a ∪ Finset.univ.image b = Finset.Icc n (n + 32) ∧
      usaCoprimeCircle a ∧ usaCoprimeCircle b := by
  Hint (hidden := true) "Start with two blocks of consecutive numbers and focus on closing each block into a circle. A small swap near one end can replace a problematic closing edge."
  have block (k s : ℕ) (hk : 0 < k) (offset : Fin k → ℕ)
      (hinj : Function.Injective offset) (hrange : ∀ i, offset i < k) :
      Function.Injective (fun i => s + offset i) ∧
        Finset.univ.image (fun i => s + offset i) = Finset.Icc s (s + (k - 1)) := by
    have inj : Function.Injective (fun i => s + offset i) := by
      intro i j h
      exact hinj (Nat.add_left_cancel h)
    refine ⟨inj, ?_⟩
    have hs : Finset.univ.image (fun i => s + offset i) ⊆ Finset.Icc s (s + (k - 1)) := by
      intro y hy
      obtain ⟨i, _, heq⟩ := Finset.mem_image.mp hy
      have hi := hrange i
      rw [← heq]
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hc : (Finset.univ.image (fun i => s + offset i)).card = k := by
      rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
    have hr : (Finset.Icc s (s + (k - 1))).card = k := by
      rw [Nat.card_Icc]
      omega
    exact Finset.eq_of_subset_of_card_le hs (by omega)
  have primeGap (p x : ℕ) (hp : p.Prime) (h : ¬ p ∣ x) :
      Nat.Coprime x (x + p) := by
    rw [Nat.coprime_self_add_right, Nat.coprime_comm]
    exact (Nat.Prime.coprime_iff_not_dvd hp).mpr h
  have translatedGap (p s x y : ℕ) (e : y = x + p) (hp : p.Prime) (h : ¬ p ∣ s + x) :
      Nat.Coprime (s + x) (s + y) := by
    rw [e, ← Nat.add_assoc]
    exact primeGap p (s + x) hp h
  have close (s x y : ℕ) (h : y = x + 1 ∨ x = y + 1) :
      Nat.Coprime (s + x) (s + y) := by
    obtain hx | hy := h
    · rw [hx, ← Nat.add_assoc, Nat.coprime_self_add_right]
      exact Nat.coprime_one_right _
    · apply Nat.Coprime.symm
      rw [hy, ← Nat.add_assoc, Nat.coprime_self_add_right]
      exact Nat.coprime_one_right _
  have prime13 : Nat.Prime 13 := by norm_num
  have prime17 : Nat.Prime 17 := by norm_num
  have circle14 (s : ℕ) (hs : ¬ 13 ∣ s) :
      ∃ a : Fin 14 → ℕ, Function.Injective a ∧
        Finset.univ.image a = Finset.Icc s (s + 13) ∧ usaCoprimeCircle a := by
    have shift (i : Fin 14) :
        (i + 1).val = i.val + 1 ∨ ((i + 1).val = 0 ∧ i.val = 13) :=
      (by decide : ∀ i : Fin 14,
        (i + 1).val = i.val + 1 ∨ ((i + 1).val = 0 ∧ i.val = 13)) i
    obtain ⟨hinj, hmem⟩ := block 14 s (by decide) Fin.val
      (fun _ _ h => Fin.ext h) (fun i => i.isLt)
    refine ⟨fun i => s + i.val, hinj, hmem, ?_⟩
    intro i
    change Nat.Coprime (s + i.val) (s + (i + 1).val)
    obtain hi | ⟨h₀, h₁₃⟩ := shift i
    · exact close s _ _ (Or.inl hi)
    · rw [h₀, h₁₃, Nat.add_zero]
      exact Nat.Coprime.symm (primeGap 13 s prime13 hs)
  let front (i : Fin 19) : ℕ :=
    if i.val = 0 then 1 else if i.val = 1 then 0 else i.val
  let back (i : Fin 19) : ℕ :=
    if i.val = 17 then 18 else if i.val = 18 then 17 else i.val
  have frontInject : Function.Injective front := by
    dsimp only [front]
    decide
  have backInject : Function.Injective back := by
    dsimp only [back]
    decide
  have frontRange : ∀ i, front i < 19 := by
    dsimp only [front]
    decide
  have backRange : ∀ i, back i < 19 := by
    dsimp only [back]
    decide
  have frontEdges : ∀ i : Fin 19,
      (front (i + 1) = front i + 1 ∨ front i = front (i + 1) + 1) ∨
        (front i = 0 ∧ front (i + 1) = 2) ∨
        (front i = 18 ∧ front (i + 1) = 1) := by
    dsimp only [front]
    decide
  have backEdges : ∀ i : Fin 19,
      (back (i + 1) = back i + 1 ∨ back i = back (i + 1) + 1) ∨
        (back i = 16 ∧ back (i + 1) = 18) ∨
        (back i = 17 ∧ back (i + 1) = 0) := by
    dsimp only [back]
    decide
  have circle19 (s : ℕ) (hs : Odd s) :
      ∃ b : Fin 19 → ℕ, Function.Injective b ∧
        Finset.univ.image b = Finset.Icc s (s + 18) ∧ usaCoprimeCircle b := by
    have oddShift (c : ℕ) (hc : c % 2 = 0) : ¬ 2 ∣ s + c := by
      intro hd
      have hmod := Nat.mod_eq_zero_of_dvd hd
      obtain ⟨k, hk⟩ := hs
      omega
    by_cases h17 : s % 17 = 16
    · obtain ⟨hi, hmem⟩ := block 19 s (by decide) back backInject backRange
      refine ⟨fun i => s + back i, hi, hmem, ?_⟩
      intro i
      change Nat.Coprime (s + back i) (s + back (i + 1))
      obtain he | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := backEdges i
      · exact close s _ _ he
      · rw [h₁, h₂]
        exact translatedGap 2 s 16 18 rfl Nat.prime_two (oddShift 16 (by decide))
      · rw [h₁, h₂, Nat.add_zero]
        have hp : ¬ 17 ∣ s := by
          intro hd
          have hmod := Nat.mod_eq_zero_of_dvd hd
          omega
        exact Nat.Coprime.symm (primeGap 17 s prime17 hp)
    · obtain ⟨hi, hmem⟩ := block 19 s (by decide) front frontInject frontRange
      refine ⟨fun i => s + front i, hi, hmem, ?_⟩
      intro i
      change Nat.Coprime (s + front i) (s + front (i + 1))
      obtain he | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := frontEdges i
      · exact close s _ _ he
      · rw [h₁, h₂]
        exact translatedGap 2 s 0 2 rfl Nat.prime_two (oddShift 0 (by decide))
      · rw [h₁, h₂]
        have hp : ¬ 17 ∣ s + 1 := by
          intro hd
          have hmod := Nat.mod_eq_zero_of_dvd hd
          omega
        exact Nat.Coprime.symm (translatedGap 17 s 1 18 rfl prime17 hp)
  have partition (s k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
      Disjoint (Finset.Icc s (s + (k - 1))) (Finset.Icc (s + k) (s + k + (l - 1))) ∧
        Finset.Icc s (s + (k - 1)) ∪ Finset.Icc (s + k) (s + k + (l - 1)) =
          Finset.Icc s (s + (k + l - 1)) := by
    constructor
    · apply Finset.disjoint_left.mpr
      intro z hz₁ hz₂
      have h₁ := Finset.mem_Icc.mp hz₁
      have h₂ := Finset.mem_Icc.mp hz₂
      omega
    · ext z
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
  by_cases hn13 : 13 ∣ n
  · have hshift : ¬ 13 ∣ n + 19 := by
      intro hd
      have h₁ := Nat.mod_eq_zero_of_dvd hn13
      have h₂ := Nat.mod_eq_zero_of_dvd hd
      omega
    obtain ⟨a, ia, ra, ca⟩ := circle14 (n + 19) hshift
    obtain ⟨b, ib, rb, cb⟩ := circle19 n hn
    have ranges := partition n 19 14 (by decide) (by decide)
    refine ⟨a, b, ia, ib, ?_, ?_, ca, cb⟩
    · rw [ra, rb]
      exact Disjoint.symm ranges.1
    · rw [ra, rb, Finset.union_comm]
      exact ranges.2
  · have hodd : Odd (n + 14) := by
      obtain ⟨k, hk⟩ := hn
      exact ⟨k + 7, by omega⟩
    obtain ⟨a, ia, ra, ca⟩ := circle14 n hn13
    obtain ⟨b, ib, rb, cb⟩ := circle19 (n + 14) hodd
    have ranges := partition n 14 19 (by decide) (by decide)
    refine ⟨a, b, ia, ib, ?_, ?_, ca, cb⟩
    · rw [ra, rb]
      exact ranges.1
    · rw [ra, rb]
      exact ranges.2

Conclusion "Each circle is an interval with a possible swap at one end. Selecting the positions of the intervals and the swap keeps each endpoint of a nonconsecutive edge from being a multiple of the prime difference."

NewTactic «have» intro exact refine obtain rw omega norm_num decide change dsimp «let» by_cases
  apply constructor ext simp rfl
NewDefinition usaCoprimeCircle
NewTheorem Nat.add_left_cancel Finset.mem_image Finset.mem_Icc Finset.card_image_of_injective
  Finset.card_univ Fintype.card_fin Nat.card_Icc Finset.eq_of_subset_of_card_le
  Nat.coprime_self_add_right Nat.coprime_comm Nat.Prime.coprime_iff_not_dvd Nat.add_assoc
  Nat.coprime_one_right Nat.Coprime.symm Fin.ext Or.inl Nat.add_zero Nat.mod_eq_zero_of_dvd
  Nat.prime_two Finset.disjoint_left Finset.mem_union Disjoint.symm Finset.union_comm
