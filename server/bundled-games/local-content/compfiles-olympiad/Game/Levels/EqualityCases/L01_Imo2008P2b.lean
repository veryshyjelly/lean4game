/-
Copyright (c) 2021 Manuel Candales. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manuel Candales
Adapted for Lean4Game: original instructions and a direct injection using the pinned parametrization.
-/
import Game.Puzzle
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

World "EqualityCases"
Level 1

Title "IMO 2008, Problem 2b: Infinitely many rational equality cases"
Introduction "In part (a) the sum of the three squared ratios was at least one. Now prove that infinitely many rational triples attain equality, with product one and no coordinate equal to one. You do not need to classify every equality case."

Puzzle : Set.Infinite {s : ℚ × ℚ × ℚ | ∃ x y z : ℚ,
    s = (x, y, z) ∧ x ≠ 1 ∧ y ≠ 1 ∧ z ≠ 1 ∧ x * y * z = 1 ∧
      x ^ 2 / (x - 1) ^ 2 + y ^ 2 / (y - 1) ^ 2 + z ^ 2 / (z - 1) ^ 2 = 1} := by
  Hint (hidden := true) "Try an injective family indexed by positive integers. Choose one coordinate first; then use the product condition to express another coordinate and look for a common denominator in the sum."
  let t (n : ℕ) : ℚ := (n : ℚ) + 1
  let f (n : ℕ) : ℚ × ℚ × ℚ :=
    (-(t n + 1) / (t n)^2, t n / (t n + 1)^2, -(t n * (t n + 1)))
  have ht (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have hf : Function.Injective f := by
    intro m n h
    have he := congrArg (fun s : ℚ × ℚ × ℚ => s.2.2) h
    change -(t m * (t m + 1)) = -(t n * (t n + 1)) at he
    have hfactor : (t m - t n) * (t m + t n + 1) = 0 := by linarith only [he]
    have hpos : 0 < t m + t n + 1 := by linarith only [ht m, ht n]
    have hd := (mul_eq_zero.mp hfactor).resolve_right (ne_of_gt hpos)
    have hcast : (m : ℚ) = (n : ℚ) := by dsimp [t] at hd; linarith only [hd]
    exact_mod_cast hcast
  apply Set.infinite_of_injective_forall_mem hf
  intro n
  let u := t n
  have hu : 0 < u := ht n
  let x := -(u + 1) / u^2
  let y := u / (u + 1)^2
  let z := -(u * (u + 1))
  have h1 : 0 < u + 1 := by positivity
  have hx : x ≠ 1 := by
    have hxneg : x < 0 := by
      dsimp [x]
      rw [neg_div]
      exact neg_lt_zero.mpr (by positivity)
    exact ne_of_lt (lt_trans hxneg (by positivity))
  have hy : y ≠ 1 := by
    apply ne_of_lt
    dsimp [y]
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith only [hu, sq_nonneg u]
  have hz : z ≠ 1 := by
    have hzneg : z < 0 := by dsimp [z]; exact neg_lt_zero.mpr (by positivity)
    exact ne_of_lt (lt_trans hzneg (by positivity))
  refine ⟨x, y, z, rfl, hx, hy, hz, ?_, ?_⟩
  · dsimp [x, y, z]
    field_simp
    <;> ring
  · have hx0 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
    have hy0 : y - 1 ≠ 0 := sub_ne_zero.mpr hy
    have hz0 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
    field_simp
    dsimp [x, y, z]
    field_simp
    <;> ring

Conclusion "The third coordinate distinguishes the members of the family, and each triple satisfies all the defining conditions of the set."

NewTactic «let» «have» dsimp positivity intro change linarith exact_mod_cast apply rw exact
  nlinarith refine field_simp ring
NewTheorem congrArg mul_eq_zero Or.resolve_right Set.infinite_of_injective_forall_mem ne_of_lt div_lt_iff₀
  sub_ne_zero neg_div neg_lt_zero lt_trans ne_of_gt sq_nonneg
