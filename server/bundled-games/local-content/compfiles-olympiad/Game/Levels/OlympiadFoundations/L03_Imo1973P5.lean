/-
Copyright (c) 2024 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InternLM-MATH LEAN Formalizer v0.1, Shahar Blumentzvaig
Adapted for Lean4Game: original instructions and a proof that avoids computing the inverse.
-/
import Game.Puzzle
import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "OlympiadFoundations"
Level 3

Title "IMO 1973, Problem 5: A common fixed point"
Introduction "Every function in `G` has the form `x ↦ a * x + b` with nonzero slope. The family is closed under composition and inverses, and each member has some fixed point. Show that a single real number is fixed by every member."

Puzzle (G : Set (ℝ → ℝ))
    (haffine : ∀ f ∈ G, ∃ a b : ℝ, a ≠ 0 ∧ ∀ x : ℝ, f x = a * x + b)
    (hcomp : ∀ f ∈ G, ∀ g ∈ G, g ∘ f ∈ G)
    (hinv : ∀ f ∈ G, Function.invFun f ∈ G)
    (hfix : ∀ f ∈ G, ∃ x, f x = x) :
    ∃ k : ℝ, ∀ f ∈ G, f k = k := by
  Hint (hidden := true) "The compositions in the two orders have the same slope. Use the fixed-point assumption on the composition of one order with the inverse of the other."
  classical
  have hsurj (f : ℝ → ℝ) (hf : f ∈ G) : Function.Surjective f := by
    obtain ⟨a, b, ha, hform⟩ := haffine f hf
    intro y
    refine ⟨(y - b) / a, ?_⟩
    rw [hform]
    field_simp [ha] <;> ring
  by_cases hnon : ∃ f ∈ G, f ≠ id
  · obtain ⟨f, hf, hfid⟩ := hnon
    obtain ⟨x, hx⟩ := hfix f hf
    obtain ⟨a, b, ha, hf'⟩ := haffine f hf
    have ha1 : a ≠ 1 := by
      intro h
      have hb : b = 0 := by
        rw [hf', h] at hx
        linarith only [hx]
      apply hfid
      funext t
      simp only [hf', h, hb, one_mul, add_zero, id]
    have hunique (y : ℝ) (hy : f y = y) : y = x := by
      have hzero : (a - 1) * (y - x) = 0 := by
        calc
          _ = (a * y + b - y) - (a * x + b - x) := by ring
          _ = 0 := by simp only [← hf' y, ← hf' x, hy, hx, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr ha1))
    refine ⟨x, ?_⟩
    intro g hg
    obtain ⟨c, d, hc, hg'⟩ := haffine g hg
    let u := g ∘ f
    let v := f ∘ g
    have hu : u ∈ G := hcomp f hf g hg
    have hv : v ∈ G := hcomp g hg f hf
    have huv : v ∘ Function.invFun u ∈ G := hcomp _ (hinv _ hu) _ hv
    obtain ⟨z, hz⟩ := hfix _ huv
    let y := Function.invFun u z
    have hzy : v y = z := hz
    have huz : u y = z := Function.rightInverse_invFun ((hsurj g hg).comp (hsurj f hf)) z
    have hagree : f (g y) = g (f y) := hzy.trans huz.symm
    have hdiff (t : ℝ) : f (g t) - g (f t) = a * d + b - (c * b + d) := by
      rw [hg' t, hf' t, hf', hg']
      ring
    have hconst := hdiff y
    rw [hagree, sub_self] at hconst
    have hcomm := sub_eq_zero.mp ((hdiff x).trans hconst.symm)
    rw [hx] at hcomm
    exact hunique (g x) hcomm
  refine ⟨0, ?_⟩
  intro f hf
  have hfid : f = id := by
    by_contra hne
    exact hnon ⟨f, hf, hne⟩
  exact congrFun hfid 0

Conclusion "The two compositions differ by a constant, and the fixed point of their composition with an inverse makes that constant zero. Commutativity then forces every function to preserve the unique fixed point of a chosen nonidentity member."

NewTactic classical «have» obtain intro refine rw field_simp ring by_cases linarith apply funext
  simp «calc» exact «let» by_contra
NewTheorem one_mul add_zero sub_self sub_eq_zero mul_eq_zero Or.resolve_left sub_ne_zero
  Function.rightInverse_invFun Function.Surjective.comp Eq.trans Eq.symm congrFun
