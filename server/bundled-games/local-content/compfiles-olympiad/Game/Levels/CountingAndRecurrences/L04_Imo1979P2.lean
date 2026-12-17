/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kimi K3
Adapted for Lean4Game: original instructions and an adjacent-pair proof.
-/
import Game.Puzzle
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Basic

World "CountingAndRecurrences"
Level 4

Title "IMO 1979, Problem 2: Coloring a pentagonal prism"
Introduction "Color each side of the two pentagons and every cross edge with one of two colors. The arrays `a` and `b` give the side colors in cyclic order. The entry `c i j` gives the edge between vertex `i` of the first pentagon and vertex `j` of the second. Every triangle of colored edges uses both colors. Show that the ten pentagon sides all share a color."

Puzzle (a b : Fin 5 → Bool) (c : Fin 5 → Fin 5 → Bool)
    (ha : ∀ i j : Fin 5, ¬ (a i = c i j ∧ c i j = c (i + 1) j))
    (hb : ∀ i j : Fin 5, ¬ (b j = c i j ∧ c i j = c i (j + 1))) :
    ∃ col : Bool, (∀ i : Fin 5, a i = col) ∧ (∀ i : Fin 5, b i = col) := by
  Hint (hidden := true) "Along the five cross edges out of one vertex, look for two consecutive edges of the same color. Consider the two triangles on the resulting side of the opposite pentagon."
  have sameOther : ∀ x y z : Bool, x ≠ z → y ≠ z → x = y := by decide
  have chooseColor : ∀ x y z : Bool, x ≠ y → z = x ∨ z = y := by decide
  have adjacent : ∀ row : Fin 5 → Bool, ∃ j, row j = row (j + 1) := by decide
  have constantCycle : ∀ edges : Fin 5 → Bool,
      (∀ i, edges i = edges (i + 1)) → ∀ i, edges i = edges 0 := by decide
  have overlap : ∀ color (u v : Fin 5 → Bool),
      (∀ j, ¬ (color = u j ∧ u j = u (j + 1))) →
      (∀ j, ¬ (color = v j ∧ v j = v (j + 1))) →
      ∃ j, u j ≠ color ∧ v j ≠ color := by decide
  have oneFace (e g : Fin 5 → Bool) (d : Fin 5 → Fin 5 → Bool)
      (he : ∀ i j, ¬ (e i = d i j ∧ d i j = d (i + 1) j))
      (hg : ∀ i j, ¬ (g j = d i j ∧ d i j = d i (j + 1))) :
      ∀ i, e i = e 0 := by
    apply constantCycle
    intro i
    by_contra hdiff
    let v := i + 1
    obtain ⟨j, hj⟩ := adjacent (d v)
    let col := d v j
    have hbase : g j ≠ col := fun h => hg v j ⟨h, hj⟩
    have avoidPair (w : Fin 5) (h₁ : d w j ≠ col) (h₂ : d w (j + 1) ≠ col) :
        False := hg w j ⟨sameOther _ _ _ hbase h₁, sameOther _ _ _ h₁ h₂⟩
    obtain h | h := chooseColor (e i) (e v) col hdiff
    · apply avoidPair i
      · intro h₁
        exact he i j ⟨Eq.trans (Eq.symm h) (Eq.symm h₁), h₁⟩
      · intro h₂
        exact he i (j + 1) ⟨Eq.trans (Eq.symm h) (Eq.symm h₂), Eq.trans h₂ hj⟩
    · apply avoidPair (v + 1)
      · intro h₁
        exact he v j ⟨Eq.symm h, Eq.symm h₁⟩
      · intro h₂
        exact he v (j + 1) ⟨Eq.trans (Eq.symm h) hj, Eq.trans (Eq.symm hj) (Eq.symm h₂)⟩
  have hA := oneFace a b c ha hb
  have hB := oneFace b a (fun i j => c j i) (fun i j => hb j i) (fun i j => ha j i)
  have hAB : a 0 = b 0 := by
    by_contra hdiff
    have valid (i j : Fin 5) : ¬ (b 0 = c i j ∧ c i j = c i (j + 1)) := by
      rw [← hB j]
      exact hb i j
    obtain ⟨j, h₁, h₂⟩ := overlap (b 0) (c 0) (c 1) (valid 0) (valid 1)
    have hc₁ := sameOther (a 0) (c 0 j) (b 0) hdiff h₁
    exact ha 0 j ⟨hc₁, sameOther _ _ _ h₁ h₂⟩
  exact ⟨a 0, hA, fun i => Eq.trans (hB i) (Eq.symm hAB)⟩

Conclusion "The two sides incident to a vertex must match. Once each face has a single color, the cross edges between two adjacent vertices and the opposite face force the two face colors to agree."

NewTactic «have» decide apply intro by_contra «let» obtain exact rw
NewTheorem Eq.trans Eq.symm
