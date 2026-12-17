/-
Copyright (c) 2024 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Maar
Adapted for Lean4Game: original instructions and a proof by summing completed squares.
-/
import Game.Puzzle
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

/-- The recurrence indexed from zero through `n`, with a zero tail. -/
def olympiadQuadraticCycles (n : ℕ) (a b c : ℝ) : Set (ℕ → ℝ) := {x |
  (∀ i < n, a * (x i)^2 + b * x i + c = x (i + 1)) ∧
  (a * (x n)^2 + b * x n + c = x 0) ∧
  (∀ i > n, x i = 0)}

World "OlympiadFoundations"
Level 2

Title "IMO 1968, Problem 3: Counting quadratic cycles"
Introduction "Apply the same quadratic at each entry in a cycle, with entry zero following entry `n`. A solution is recorded as a sequence with zeros after `n`, so each distinct cycle assignment has one representation. Prove the three possible counts from the discriminant of the quadratic's fixed-point equation."

Puzzle (n : ℕ) (a b c : ℝ) (ha : a ≠ 0) :
    (discrim a (b - 1) c < 0 → Cardinal.mk ↥(olympiadQuadraticCycles n a b c) = 0) ∧
    (discrim a (b - 1) c = 0 → Cardinal.mk ↥(olympiadQuadraticCycles n a b c) = 1) ∧
    (discrim a (b - 1) c > 0 → Cardinal.mk ↥(olympiadQuadraticCycles n a b c) > 1) := by
  Hint (hidden := true) "Subtract each entry from its successor and sum around the cycle. Completing the square in the resulting quadratic may turn the vanishing sum into a sum of squares."
  let f (z : ℝ) := a * z^2 + (b - 1) * z + c
  have hsum (x : ℕ → ℝ) (hx : x ∈ olympiadQuadraticCycles n a b c) :
      ∑ i ∈ Finset.range (n + 1), f (x i) = 0 := by
    have hrotate :
        (∑ i ∈ Finset.range (n + 1), (a * (x i)^2 + b * x i + c)) =
          ∑ i ∈ Finset.range (n + 1), x i := by
      calc
        _ = (∑ i ∈ Finset.range n, (a * (x i)^2 + b * x i + c)) + x 0 := by
          rw [Finset.sum_range_succ, hx.2.1]
        _ = (∑ i ∈ Finset.range n, x (i + 1)) + x 0 := by
          congr 1
          exact Finset.sum_congr rfl fun i hi => hx.1 i (Finset.mem_range.mp hi)
        _ = _ := Eq.symm (Finset.sum_range_succ' x n)
    have hdiff (z : ℝ) : f z = (a * z^2 + b * z + c) - z := by
      dsimp [f]
      ring
    simp_rw [hdiff]
    rw [Finset.sum_sub_distrib, hrotate, sub_self]
  have hidentity (z : ℝ) :
      (2 * a * z + (b - 1))^2 = 4 * a * f z + discrim a (b - 1) c := by
    dsimp [f, discrim]
    ring
  have hsquares (x : ℕ → ℝ) (hx : x ∈ olympiadQuadraticCycles n a b c) :
      (∑ i ∈ Finset.range (n + 1), (2 * a * x i + (b - 1))^2) =
        ∑ _i ∈ Finset.range (n + 1), discrim a (b - 1) c := by
    simp_rw [hidentity]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum x hx] <;> simp
  let center (s : ℝ) := (s - (b - 1)) / (2 * a)
  have hcenter (s : ℝ) : 2 * a * center s + (b - 1) = s := by
    dsimp [center]
    field_simp [ha] <;> ring
  have hroot (s : ℝ) (hs : s^2 = discrim a (b - 1) c) : f (center s) = 0 := by
    have h := hidentity (center s)
    rw [hcenter, hs] at h
    have hmul : 4 * a * f (center s) = 0 := by linarith only [h]
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) ha)
  let point (z : ℝ) : ℕ → ℝ := fun i => if i ≤ n then z else 0
  have hpoint (z : ℝ) (hz : f z = 0) : point z ∈ olympiadQuadraticCycles n a b c := by
    have hfixed : a * z^2 + b * z + c = z := by
      dsimp [f] at hz
      linarith only [hz]
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have hnext : i + 1 ≤ n := by omega
      simp only [point, if_pos (le_of_lt hi), if_pos hnext, hfixed]
    · simp only [point, if_pos le_rfl, if_pos (Nat.zero_le n), hfixed]
    · intro i hi
      exact if_neg (not_le.mpr hi)
  constructor
  · intro hd
    apply Cardinal.mk_set_eq_zero_iff.mpr
    apply Set.subset_empty_iff.mp
    intro x hx
    have hneg : (∑ _i ∈ Finset.range (n + 1), discrim a (b - 1) c) <
        ∑ _i ∈ Finset.range (n + 1), (0 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.nonempty_range_add_one fun _ _ => hd
    rw [← hsquares x hx, Finset.sum_const_zero] at hneg
    exfalso
    exact (not_lt_of_ge (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hneg
  constructor
  · intro hd
    have hz : point (center 0) ∈ olympiadQuadraticCycles n a b c :=
      hpoint _ (hroot 0 (by norm_num [hd]))
    have hunique (x : ℕ → ℝ) (hx : x ∈ olympiadQuadraticCycles n a b c) :
        x = point (center 0) := by
      have hs : ∑ i ∈ Finset.range (n + 1), (2 * a * x i + (b - 1))^2 = 0 := by
        simpa only [hd, Finset.sum_const_zero] using hsquares x hx
      funext i
      by_cases hi : i ≤ n
      · have hm : i ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
        have hle := Finset.single_le_sum (fun j (_ : j ∈ Finset.range (n + 1)) =>
          sq_nonneg (2 * a * x j + (b - 1))) hm
        rw [hs] at hle
        have hz' := le_antisymm hle (sq_nonneg (2 * a * x i + (b - 1)))
        rw [pow_two] at hz'
        have hxzero := mul_self_eq_zero.mp hz'
        have heq : (2 * a) * (x i - center 0) = 0 := by
          calc
            _ = (2 * a * x i + (b - 1)) - (2 * a * center 0 + (b - 1)) := by ring
            _ = 0 := by rw [hxzero, hcenter, sub_self]
        have hdif := (mul_eq_zero.mp heq).resolve_left (mul_ne_zero (by norm_num) ha)
        simpa only [point, if_pos hi] using sub_eq_zero.mp hdif
      · simpa only [point, if_neg hi] using hx.2.2 i (lt_of_not_ge hi)
    apply Cardinal.eq_one_iff_unique.mpr
    refine ⟨⟨?_⟩, ⟨⟨_, hz⟩⟩⟩
    intro x y
    exact Subtype.ext (Eq.trans (hunique x.1 x.2) (Eq.symm (hunique y.1 y.2)))
  intro hd
  let s := Real.sqrt (discrim a (b - 1) c)
  have hs : s^2 = discrim a (b - 1) c := Real.sq_sqrt hd.le
  have hspos : 0 < s := Real.sqrt_pos.2 hd
  have hneg : (-s)^2 = discrim a (b - 1) c := by rw [neg_sq, hs]
  apply Cardinal.one_lt_iff_nontrivial.mpr
  refine ⟨⟨⟨_, hpoint _ (hroot s hs)⟩, ⟨_, hpoint _ (hroot (-s) hneg)⟩, ?_⟩⟩
  intro heq
  have hv := congrArg (fun x : ↥(olympiadQuadraticCycles n a b c) => x.1 0) heq
  change point (center s) 0 = point (center (-s)) 0 at hv
  simp only [point, if_pos (Nat.zero_le n)] at hv
  have hp := hcenter s
  rw [hv] at hp
  linarith only [hp, hcenter (-s), hspos]

Conclusion "The cyclic sum makes the negative case impossible and forces every entry to be the repeated root in the zero case. Two different fixed points supply two distinct constant cycles in the positive case."

NewDefinition olympiadQuadraticCycles discrim
NewTactic «let» «have» «calc» rw congr exact dsimp ring simp_rw field_simp linarith norm_num
  refine intro omega simp constructor apply funext by_cases simpa change exfalso rfl
NewTheorem Finset.sum_range_succ Finset.sum_range_succ' Finset.sum_congr Finset.mem_range
  Finset.sum_sub_distrib sub_self Finset.sum_add_distrib Finset.mul_sum
  mul_eq_zero Or.resolve_left mul_ne_zero le_of_lt Nat.zero_le le_rfl not_le if_pos if_neg
  Cardinal.mk_set_eq_zero_iff Set.subset_empty_iff Finset.sum_lt_sum_of_nonempty
  Finset.nonempty_range_add_one Finset.sum_const_zero not_lt_of_ge Finset.sum_nonneg sq_nonneg
  Finset.single_le_sum le_antisymm pow_two mul_self_eq_zero sub_eq_zero lt_of_not_ge
  Cardinal.eq_one_iff_unique Subtype.ext Eq.trans Eq.symm Real.sq_sqrt Real.sqrt_pos neg_sq
  Cardinal.one_lt_iff_nontrivial congrArg
