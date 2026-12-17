/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantin Seebach
Adapted for Lean4Game: original instructions and a construction of the roots using cosine.
-/
import Game.Puzzle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Polynomial

noncomputable def imo1976Iterate : ℕ → Polynomial ℝ
  | 0 => 0
  | 1 => Polynomial.X ^ 2 - 2
  | k + 2 => (Polynomial.X ^ 2 - 2 : Polynomial ℝ).comp (imo1976Iterate (k + 1))

World "RootsAndCongruences"
Level 2

Title "IMO 1976, Problem 2: All fixed points are real and simple"
Introduction "Start with the polynomial `X ^ 2 - 2` and compose it with itself to obtain its successive iterates. For each positive iteration count, prove that all complex roots of the iterate minus `X` are real and that the roots have no repetitions."

Puzzle (n : ℕ) (npos : 0 < n) :
    (∀ r : ℂ, r ∈ (imo1976Iterate n - Polynomial.X).aroots ℂ → r.im = 0) ∧
      ((imo1976Iterate n - Polynomial.X).aroots ℂ).Nodup := by
  Hint (hidden := true) "Evaluate an iterate at twice the cosine of an angle. The double-angle formula converts composition into multiplication of the angle, so look for fixed points through cosine periodicity."
  classical
  have firstDegree : ((Polynomial.X ^ 2 - 2 : Polynomial ℝ)).natDegree = 2 := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · simp [Polynomial.natDegree_pow, Polynomial.natDegree_X]
    · norm_num [Polynomial.natDegree_pow, Polynomial.natDegree_X, ← Polynomial.C_ofNat,
        Polynomial.natDegree_C]
  have iterateDegree (k : ℕ) : (imo1976Iterate (k + 1)).natDegree = 2 ^ (k + 1) := by
    induction k with
    | zero =>
      change ((Polynomial.X ^ 2 - 2 : Polynomial ℝ)).natDegree = 2 ^ 1
      simpa only [pow_one] using firstDegree
    | succ k ih =>
      change (((Polynomial.X ^ 2 - 2 : Polynomial ℝ)).comp (imo1976Iterate (k + 1))).natDegree = 2 ^ (k + 2)
      rw [Polynomial.natDegree_comp, firstDegree, ih, pow_succ' (2 : ℕ) (k + 1)]
  have iterateValue (k : ℕ) (θ : ℝ) :
      (imo1976Iterate (k + 1)).eval (2 * Real.cos θ) =
        2 * Real.cos ((2 : ℝ) ^ (k + 1) * θ) := by
    induction k with
    | zero =>
      change ((Polynomial.X ^ 2 - 2 : Polynomial ℝ)).eval (2 * Real.cos θ) =
        2 * Real.cos ((2 : ℝ) ^ 1 * θ)
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_ofNat, pow_one, Real.cos_two_mul]
      ring
    | succ k ih =>
      change (((Polynomial.X ^ 2 - 2 : Polynomial ℝ)).comp (imo1976Iterate (k + 1))).eval
        (2 * Real.cos θ) = 2 * Real.cos ((2 : ℝ) ^ (k + 2) * θ)
      rw [Polynomial.eval_comp, ih]
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_ofNat]
      rw [pow_succ' (2 : ℝ) (k + 1), mul_assoc, Real.cos_two_mul]
      ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt npos)
  let m : ℕ := 2 ^ k
  let d : ℝ := 2 * (m : ℝ)
  have mpos : 0 < m := pow_pos (by decide) k
  have mone : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast mpos
  have minusPos : 0 < d - 1 := by dsimp [d]; linarith only [mone]
  have plusPos : 0 < d + 1 := by dsimp [d]; linarith only [mone]
  have twoPi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  let lo (i : Fin m) := 2 * Real.pi * (i.val : ℝ) / (d - 1)
  let hi (i : Fin m) := 2 * Real.pi * ((i.val : ℝ) + 1) / (d + 1)
  have indexBound (i : Fin m) : (i.val : ℝ) + 1 ≤ m := by
    exact_mod_cast Nat.succ_le_of_lt i.isLt
  have loLt : StrictMono lo := by
    intro i j h
    have hcast : (i.val : ℝ) < j.val := Nat.cast_lt.mpr h
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hcast twoPi) minusPos
  have hiLt : StrictMono hi := by
    intro i j h
    have hcast : (i.val : ℝ) < j.val := Nat.cast_lt.mpr h
    have shifted : (i.val : ℝ) + 1 < (j.val : ℝ) + 1 := by linarith only [hcast]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left shifted twoPi) plusPos
  have loBeforeHi (i : Fin m) : lo i < hi i := by
    have gap : 2 * (i.val : ℝ) < d - 1 := by
      dsimp [d]
      linarith only [indexBound i]
    have cross : (i.val : ℝ) * (d + 1) < ((i.val : ℝ) + 1) * (d - 1) := by
      linarith only [gap]
    apply (div_lt_div_iff₀ minusPos plusPos).mpr
    linarith only [mul_lt_mul_of_pos_left cross twoPi]
  have different (i j : Fin m) : lo i ≠ hi j := by
    rcases le_or_gt i j with h | h
    · exact (lt_of_le_of_lt (loLt.monotone h) (loBeforeHi j)).ne
    · have index : (j.val : ℝ) + 1 ≤ i.val := by
        exact_mod_cast Nat.succ_le_of_lt h
      have positive : 0 < 2 * Real.pi * ((j.val : ℝ) + 1) := by
        apply mul_pos twoPi
        linarith only [Nat.cast_nonneg (α := ℝ) j.val]
      have denominators : d - 1 < d + 1 := by linarith
      have first : hi j < 2 * Real.pi * ((j.val : ℝ) + 1) / (d - 1) :=
        div_lt_div_of_pos_left positive minusPos denominators
      have second : 2 * Real.pi * ((j.val : ℝ) + 1) / (d - 1) ≤ lo i :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left index twoPi.le) minusPos.le
      exact ne_of_gt (lt_of_lt_of_le first second)
  have loMem (i : Fin m) : lo i ∈ Set.Icc 0 Real.pi := by
    refine ⟨div_nonneg (mul_nonneg twoPi.le (Nat.cast_nonneg _)) minusPos.le, ?_⟩
    apply (div_le_iff₀ minusPos).mpr
    have h : 2 * (i.val : ℝ) ≤ d - 1 := by
      dsimp [d]
      linarith only [indexBound i]
    linarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le]
  have hiMem (i : Fin m) : hi i ∈ Set.Icc 0 Real.pi := by
    have nonnegative : 0 ≤ (i.val : ℝ) + 1 := by
      linarith only [Nat.cast_nonneg (α := ℝ) i.val]
    refine ⟨div_nonneg (mul_nonneg twoPi.le nonnegative) plusPos.le, ?_⟩
    apply (div_le_iff₀ plusPos).mpr
    have h : 2 * ((i.val : ℝ) + 1) ≤ d + 1 := by
      dsimp [d]
      linarith only [indexBound i]
    linarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le]
  have loPeriodic (i : Fin m) : Real.cos (d * lo i) = Real.cos (lo i) := by
    have argument : d * lo i = lo i + (i.val : ℝ) * (2 * Real.pi) := by
      dsimp [lo]
      field_simp [minusPos.ne'] <;> ring
    rw [argument, Real.cos_add_nat_mul_two_pi]
  have hiPeriodic (i : Fin m) : Real.cos (d * hi i) = Real.cos (hi i) := by
    have argument : d * hi i = -hi i + ((i.val + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      dsimp [hi]
      push_cast
      field_simp [plusPos.ne'] <;> ring
    rw [argument, Real.cos_add_nat_mul_two_pi, Real.cos_neg]
  let θ (x : Fin m × Bool) := cond x.2 (hi x.1) (lo x.1)
  have θmem (x : Fin m × Bool) : θ x ∈ Set.Icc 0 Real.pi := by
    obtain ⟨i, b⟩ := x
    cases b with
    | false => exact loMem i
    | true => exact hiMem i
  have θperiod (x : Fin m × Bool) : Real.cos (d * θ x) = Real.cos (θ x) := by
    obtain ⟨i, b⟩ := x
    cases b with
    | false => exact loPeriodic i
    | true => exact hiPeriodic i
  have θinjective : Function.Injective θ := by
    intro x y eq
    obtain ⟨i, b⟩ := x
    obtain ⟨j, c⟩ := y
    cases b <;> cases c
    · have same : i = j := loLt.injective eq
      rw [same]
    · exact (different i j eq).elim
    · exact (different j i eq.symm).elim
    · have same : i = j := hiLt.injective eq
      rw [same]
  let Q := imo1976Iterate (k + 1) - Polynomial.X
  have degree : Q.natDegree = 2 ^ (k + 1) := by
    dsimp [Q]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact iterateDegree k
    · rw [Polynomial.natDegree_X, iterateDegree k, pow_succ']
      omega
  have qNe : Q ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero, pow_succ'] at degree
    omega
  have dEq : (2 : ℝ) ^ (k + 1) = d := by
    dsimp [d, m]
    push_cast
    rw [pow_succ']
  let realRoot (x : Fin m × Bool) := 2 * Real.cos (θ x)
  have realInj : Function.Injective realRoot := by
    intro x y eq
    apply θinjective
    apply Real.strictAntiOn_cos.injOn (θmem x) (θmem y)
    dsimp [realRoot] at eq
    linarith only [eq]
  have realIsRoot (x : Fin m × Bool) : Q.IsRoot (realRoot x) := by
    rw [Polynomial.IsRoot.def]
    dsimp [Q, realRoot]
    rw [Polynomial.eval_sub, Polynomial.eval_X, iterateValue k, dEq, θperiod, sub_self]
  let complexRoot (x : Fin m × Bool) : ℂ := (realRoot x : ℂ)
  have complexInj : Function.Injective complexRoot :=
    fun _ _ h => realInj (Complex.ofReal_injective h)
  let R := Finset.univ.image complexRoot
  have count : R.card = 2 ^ (k + 1) := by
    dsimp [R]
    rw [Finset.card_image_of_injective _ complexInj, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, pow_succ']
    exact Nat.mul_comm _ _
  have fromR (z : ℂ) (hz : z ∈ R.val) : ∃ x, z = complexRoot x := by
    rw [Finset.mem_val] at hz
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hz
    exact ⟨x, hx.symm⟩
  have contained : R.val ≤ Q.aroots ℂ := by
    rw [Multiset.le_iff_subset (Finset.nodup R)]
    intro z hz
    obtain ⟨x, rfl⟩ := fromR z hz
    apply Polynomial.mem_aroots.mpr
    refine ⟨qNe, ?_⟩
    dsimp [complexRoot]
    rw [← Complex.coe_algebraMap, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
    have h := realIsRoot x
    rw [Polynomial.IsRoot.def] at h
    rw [h, map_zero]
  have oppositeCount : (Q.aroots ℂ).card ≤ R.val.card := by
    rw [IsAlgClosed.card_aroots_eq_natDegree, degree, Finset.card_val, count]
  have roots : R.val = Q.aroots ℂ := Multiset.eq_of_le_of_card_le contained oppositeCount
  change (∀ r : ℂ, r ∈ Q.aroots ℂ → r.im = 0) ∧ (Q.aroots ℂ).Nodup
  rw [← roots]
  refine ⟨?_, Finset.nodup R⟩
  intro z hz
  obtain ⟨x, rfl⟩ := fromR z hz
  exact Complex.ofReal_im _

Conclusion "The two angle lists produce distinct roots and together account for the whole degree. The multiset of complex roots therefore consists exactly of the real roots constructed from those angles."

NewTactic classical «have» rw simp norm_num induction change simpa ring obtain «let» decide exact
  exact_mod_cast dsimp linarith intro apply rcases refine field_simp push_cast cases omega
NewTheorem Polynomial.natDegree_sub_eq_left_of_natDegree_lt Polynomial.natDegree_pow
  Polynomial.natDegree_X Polynomial.C_ofNat Polynomial.natDegree_C pow_one Polynomial.natDegree_comp
  pow_succ' Polynomial.eval_sub Polynomial.eval_pow Polynomial.eval_X Polynomial.eval_ofNat
  Real.cos_two_mul Polynomial.eval_comp mul_assoc Nat.exists_eq_succ_of_ne_zero
  pow_pos mul_pos two_pos Real.pi_pos Nat.succ_le_of_lt Nat.cast_lt div_lt_div_of_pos_right
  mul_lt_mul_of_pos_left div_lt_div_iff₀ le_or_gt lt_of_le_of_lt
  StrictMono.monotone Nat.cast_nonneg div_lt_div_of_pos_left div_le_div_of_nonneg_right
  mul_le_mul_of_nonneg_left ne_of_gt lt_of_lt_of_le div_nonneg mul_nonneg div_le_iff₀
  Real.cos_add_nat_mul_two_pi Real.cos_neg StrictMono.injective Eq.symm False.elim
  Polynomial.natDegree_zero Real.strictAntiOn_cos StrictAntiOn.injOn Polynomial.IsRoot.def
  sub_self Complex.ofReal_injective Finset.card_image_of_injective Finset.card_univ
  Fintype.card_prod Fintype.card_fin Fintype.card_bool Nat.mul_comm Finset.mem_val Finset.mem_image
  Multiset.le_iff_subset Finset.nodup Polynomial.mem_aroots Complex.coe_algebraMap
  Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval map_zero
  IsAlgClosed.card_aroots_eq_natDegree Finset.card_val Multiset.eq_of_le_of_card_le Complex.ofReal_im
