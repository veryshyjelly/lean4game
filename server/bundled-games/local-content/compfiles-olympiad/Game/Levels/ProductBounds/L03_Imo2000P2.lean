/-
Copyright (c) 2024 David Renshaw. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Renshaw
Adapted for Lean4Game with original instructions and a proof by ordering three auxiliary variables.
-/
import Game.Levels.ProductBounds.L02_Imo2008P2a

World "ProductBounds"
Level 3

Title "IMO 2000, Problem 2: Ratios around a cycle"
Introduction "Let `a`, `b`, and `c` be positive real numbers with product one. Show that the product of the three displayed expressions is at most one."

Puzzle (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a*b*c = 1) :
    (a - 1 + 1/b) * (b - 1 + 1/c) * (c - 1 + 1/a) ≤ 1 := by
  Hint (hidden := true) "Write the three variables as successive ratios. After clearing denominators, the product becomes symmetric in the new variables."
  have bound (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
      (x-y+z)*(y-z+x)*(z-x+y) ≤ x*y*z := by
    wlog hyz : z ≤ y generalizing x y z with swap
    · linarith only [swap x z y hx hz hy (le_of_not_ge hyz)]
    wlog hxy : y ≤ x generalizing x y z with swap
    · obtain hzx | hxz := le_total z x
      · linarith only [swap y x z hy hx hz hzx (le_of_not_ge hxy)]
      · linarith only [swap y z x hy hz hx hxz hyz]
    have h₁ : 0 ≤ (x-y)*(x*(x-y)+(x-y)*(y-z)) := by
      have e₁ : 0 ≤ x-y := sub_nonneg.mpr hxy
      have e₂ : 0 ≤ y-z := sub_nonneg.mpr hyz
      positivity
    have h₂ : 0 ≤ z*(x-z)*(y-z) := by
      have e₁ : 0 ≤ x-z := sub_nonneg.mpr (le_trans hyz hxy)
      have e₂ : 0 ≤ y-z := sub_nonneg.mpr hyz
      positivity
    linarith only [h₁, h₂]
  have hca : 1/c = a*b := (div_eq_iff (ne_of_gt hc)).2 (Eq.symm habc)
  have hc' : c = 1/(a*b) := (eq_div_iff (by positivity)).2 (by linarith only [habc])
  rw [hca, hc']
  have he : (a-1+1/b)*(b-1+a*b)*(1/(a*b)-1+1/a) =
      (a*b-b+1)*(b-1+a*b)*(1-a*b+b)/(a*b*b) := by
    field_simp <;> ring
  rw [he]
  apply (div_le_iff₀ (by positivity)).2
  linarith only [bound (a*b) b 1 (by positivity) hb (by positivity)]

Conclusion "The substitution leaves an ordered polynomial inequality. It follows by writing the gap as a sum of nonnegative terms."

NewTactic wlog obtain
NewTheorem le_of_not_ge le_total sub_nonneg le_trans div_eq_iff eq_div_iff ne_of_gt Eq.symm div_le_iff₀
