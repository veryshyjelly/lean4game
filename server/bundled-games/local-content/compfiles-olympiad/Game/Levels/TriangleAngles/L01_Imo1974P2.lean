/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Hirtz, Farzad Jafarrahmani, Abdelmouksit Sagueni
Adapted for Lean4Game: original instructions and a proof through a side-length inequality.
-/
import Game.Puzzle
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Affine EuclideanGeometry Module
open scoped EuclideanGeometry InnerProductSpace Real

variable {V Pt : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
variable [NormedAddTorsor V Pt] [Fact (finrank ℝ V = 2)]

World "TriangleAngles"
Level 1

Title "IMO 1974, Problem 2: A geometric mean on a triangle side"
Introduction "In a nondegenerate triangle, seek a point on the side joining `A` and `B` whose distance to `C` is the geometric mean of its distances to the two ends. Prove that such a point exists exactly under the displayed inequality involving the three angles."

Puzzle (A B C : Pt) (affineIndependent_ABC : AffineIndependent ℝ ![A, B, C]) :
    (∃ D : Pt, Wbtw ℝ A D B ∧ dist C D = Real.sqrt (dist A D * dist D B)) ↔
      Real.sin (∠ B A C) * Real.sin (∠ A B C) ≤ Real.sin (∠ A C B / 2) ^ 2 := by
  Hint (hidden := true) "Parameterize a point on the side by a real number between zero and one. After squaring the geometric-mean condition, look for a square plus a multiple of a side-length expression."
  let a := dist B C
  let b := dist A C
  let c := dist A B
  have abc : ¬Collinear ℝ ({A, B, C} : Set Pt) :=
    affineIndependent_iff_not_collinear_set.mp affineIndependent_ABC
  have aPos : 0 < a := dist_pos.mpr (ne₂₃_of_not_collinear abc)
  have bPos : 0 < b := dist_pos.mpr (ne₁₃_of_not_collinear abc)
  have cPos : 0 < c := dist_pos.mpr (ne₁₂_of_not_collinear abc)
  have distanceFormula (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      dist C (AffineMap.lineMap A B t) ^ 2 =
        (1 - t) * b ^ 2 + t * a ^ 2 - t * (1 - t) * c ^ 2 := by
    let u : V := A -ᵥ C
    let v : V := B -ᵥ C
    have first : ‖u‖ = b := Eq.symm (dist_eq_norm_vsub V A C)
    have second : ‖v‖ = a := Eq.symm (dist_eq_norm_vsub V B C)
    have diffVector : u - v = A -ᵥ B := vsub_sub_vsub_cancel_right A B C
    have difference : ‖u - v‖ = c := by
      rw [diffVector, ← dist_eq_norm_vsub V A B]
    have inner : 2 * ⟪u, v⟫_ℝ = b ^ 2 + a ^ 2 - c ^ 2 := by
      have h := norm_sub_sq_real u v
      rw [first, second, difference] at h
      linarith only [h]
    have cross : 2 * (t * ((1 - t) * ⟪u, v⟫_ℝ)) =
        (1 - t) * t * (b ^ 2 + a ^ 2 - c ^ 2) := by
      calc
        _ = (1 - t) * t * (2 * ⟪u, v⟫_ℝ) := by ring
        _ = _ := by rw [inner]
    rw [dist_comm C, dist_eq_norm_vsub V, AffineMap.lineMap_vsub, AffineMap.lineMap_apply_module]
    change ‖(1 - t) • u + t • v‖ ^ 2 = _
    simp only [norm_add_sq_real, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2), first, second]
    rw [cross]
    ring
  let F (t : ℝ) := ((1 - t) * b - t * a) ^ 2 +
    t * (1 - t) * ((a + b) ^ 2 - 2 * c ^ 2)
  have pointCondition (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      dist C (AffineMap.lineMap A B t) =
        Real.sqrt (dist A (AffineMap.lineMap A B t) * dist (AffineMap.lineMap A B t) B) ↔
        F t = 0 := by
    let D := AffineMap.lineMap A B t
    change dist C D = Real.sqrt (dist A D * dist D B) ↔ F t = 0
    have along : dist A D = t * c := by
      dsimp [D]
      rw [dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have remaining : dist D B = (1 - t) * c := by
      dsimp [D]
      rw [dist_lineMap_right, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    have formula : dist C D ^ 2 - dist A D * dist D B = F t := by
      rw [distanceFormula t ht, along, remaining]
      dsimp [F]
      ring
    have nonnegative : 0 ≤ dist A D * dist D B := mul_nonneg dist_nonneg dist_nonneg
    constructor
    · intro h
      have square : dist C D ^ 2 = dist A D * dist D B := by
        rw [h, Real.sq_sqrt nonnegative]
      linarith only [formula, square]
    · intro h
      have square : dist C D ^ 2 = dist A D * dist D B := by linarith only [formula, h]
      rw [← square, Real.sqrt_sq_eq_abs, abs_of_nonneg dist_nonneg]
  have pointThreshold :
      (∃ D : Pt, Wbtw ℝ A D B ∧ dist C D = Real.sqrt (dist A D * dist D B)) ↔
        (a + b) ^ 2 ≤ 2 * c ^ 2 := by
    constructor
    · rintro ⟨D, betw, condition⟩
      obtain ⟨t, ht, rfl⟩ := betw
      have zero := (pointCondition t ht).mp condition
      have tPos : 0 < t := by
        by_contra! h
        have eq : t = 0 := le_antisymm h ht.1
        rw [eq] at zero
        dsimp [F] at zero
        linarith only [zero, pow_pos bPos 2]
      have tLt : t < 1 := by
        by_contra! h
        have eq : t = 1 := le_antisymm ht.2 h
        rw [eq] at zero
        dsimp [F] at zero
        linarith only [zero, pow_pos aPos 2]
      by_contra! tooLong
      have coefficient : 0 < (a + b) ^ 2 - 2 * c ^ 2 := sub_pos.mpr tooLong
      have positive := mul_pos (mul_pos tPos (sub_pos.mpr tLt)) coefficient
      have nonnegative := sq_nonneg ((1 - t) * b - t * a)
      dsimp [F] at zero
      linarith only [zero, positive, nonnegative]
    · intro bound
      have sumPos : 0 < a + b := add_pos aPos bPos
      let u := b / (a + b)
      have uPos : 0 < u := div_pos bPos sumPos
      have bLt : b < a + b := by linarith only [aPos]
      have uLt : u < 1 := (div_lt_one sumPos).mpr bLt
      have vanish : (1 - u) * b - u * a = 0 := by
        dsimp [u]
        field_simp [sumPos.ne'] <;> ring
      have sign : F u ≤ 0 := by
        have coefficient : (a + b) ^ 2 - 2 * c ^ 2 ≤ 0 := sub_nonpos.mpr bound
        have nonnegative := mul_nonneg uPos.le (sub_nonneg.mpr uLt.le)
        have term := mul_nonpos_of_nonneg_of_nonpos nonnegative coefficient
        dsimp [F]
        rw [vanish]
        linarith only [term]
      have zeroSign : 0 ≤ F 0 := by
        dsimp [F]
        linarith only [sq_nonneg b]
      have continuous : Continuous F := by
        dsimp [F]
        fun_prop
      have image : (0 : ℝ) ∈ Set.Icc (F u) (F 0) := ⟨sign, zeroSign⟩
      obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc' uPos.le continuous.continuousOn image
      have inSide : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, le_trans ht.2 uLt.le⟩
      exact ⟨AffineMap.lineMap A B t, ⟨t, inSide, rfl⟩, (pointCondition t inSide).mpr hzero⟩
  let γ := ∠ A C B
  let s := Real.sin (γ / 2)
  let k := Real.cos (γ / 2)
  let sa := Real.sin (∠ B A C)
  let sb := Real.sin (∠ A B C)
  have acb : ¬Collinear ℝ ({A, C, B} : Set Pt) := by
    rw [Set.pair_comm C B]
    exact abc
  have γPos : 0 < γ := EuclideanGeometry.angle_pos_of_not_collinear acb
  have γLe : γ ≤ Real.pi := EuclideanGeometry.angle_le_pi A C B
  have halfPos : 0 < γ / 2 := by linarith only [γPos]
  have halfLt : γ / 2 < Real.pi := by linarith only [γLe, Real.pi_pos]
  have sineSqPos : 0 < s ^ 2 := pow_pos (Real.sin_pos_of_pos_of_lt_pi halfPos halfLt) 2
  have double : 2 * (γ / 2) = γ := by ring
  have sineDouble : Real.sin γ = 2 * s * k := by
    have h := Real.sin_two_mul (γ / 2)
    rw [double] at h
    exact h
  have cosineDouble : Real.cos γ = 2 * k ^ 2 - 1 := by
    have h := Real.cos_two_mul (γ / 2)
    rw [double] at h
    exact h
  have sineA : sa * c = Real.sin γ * a := by
    have h := EuclideanGeometry.sin_angle_mul_dist_eq_sin_angle_mul_dist C A B
    rwa [EuclideanGeometry.angle_comm C A B, EuclideanGeometry.angle_comm B C A] at h
  have sineB : sb * c = Real.sin γ * b := by
    have h := EuclideanGeometry.sin_angle_mul_dist_eq_sin_angle_mul_dist B C A
    rw [EuclideanGeometry.angle_comm B C A, dist_comm C A] at h
    exact Eq.symm h
  have product : (sa * sb) * c ^ 2 = s ^ 2 * (4 * a * b * k ^ 2) := by
    calc
      _ = (sa * c) * (sb * c) := by ring
      _ = _ := by
        rw [sineA, sineB, sineDouble]
        ring
  have aligned : 4 * a * b * k ^ 2 = (a + b) ^ 2 - c ^ 2 := by
    have h :=
      EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle A C B
    change c * c = b * b + a * a - 2 * b * a * Real.cos γ at h
    rw [cosineDouble] at h
    linarith only [h]
  have angleThreshold : (a + b) ^ 2 ≤ 2 * c ^ 2 ↔ sa * sb ≤ s ^ 2 := by
    constructor
    · intro side
      have bound : 4 * a * b * k ^ 2 ≤ c ^ 2 := by linarith only [side, aligned]
      have scaled := mul_le_mul_of_nonneg_left bound sineSqPos.le
      rw [← product] at scaled
      exact (mul_le_mul_iff_left₀ (pow_pos cPos 2)).mp scaled
    · intro angle
      have scaled := mul_le_mul_of_nonneg_right angle (pow_pos cPos 2).le
      rw [product] at scaled
      have bound := (mul_le_mul_iff_right₀ sineSqPos).mp scaled
      linarith only [bound, aligned]
  exact pointThreshold.trans angleThreshold

Conclusion "The point exists precisely when the sum of the two other side lengths has square at most twice the square of the base. The sine and cosine rules give that same bound from the angle inequality."

NewTactic «let» «have» rw linarith «calc» ring change simp constructor intro rintro obtain by_contra!
  dsimp field_simp fun_prop exact rwa
NewTheorem affineIndependent_iff_not_collinear_set dist_pos ne₂₃_of_not_collinear
  ne₁₃_of_not_collinear ne₁₂_of_not_collinear dist_eq_norm_vsub vsub_sub_vsub_cancel_right
  norm_sub_sq_real dist_comm AffineMap.lineMap_vsub AffineMap.lineMap_apply_module
  norm_add_sq_real norm_smul real_inner_smul_left real_inner_smul_right Real.norm_eq_abs
  abs_of_nonneg sub_nonneg dist_left_lineMap dist_lineMap_right mul_nonneg dist_nonneg
  Real.sq_sqrt Real.sqrt_sq_eq_abs le_antisymm pow_pos sub_pos mul_pos sq_nonneg
  add_pos div_pos div_lt_one sub_nonpos mul_nonpos_of_nonneg_of_nonpos Continuous.continuousOn
  intermediate_value_Icc' le_trans Set.pair_comm EuclideanGeometry.angle_pos_of_not_collinear
  EuclideanGeometry.angle_le_pi Real.pi_pos
  Real.sin_pos_of_pos_of_lt_pi Real.sin_two_mul Real.cos_two_mul
  EuclideanGeometry.sin_angle_mul_dist_eq_sin_angle_mul_dist EuclideanGeometry.angle_comm
  Eq.symm EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
  mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right mul_le_mul_iff_left₀ mul_le_mul_iff_right₀ Iff.trans
