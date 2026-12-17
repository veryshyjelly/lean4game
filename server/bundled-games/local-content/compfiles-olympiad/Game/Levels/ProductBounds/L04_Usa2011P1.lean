/-
Copyright (c) 2025 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evan Chen
Adapted for Lean4Game with original instructions and a sum-of-squares proof of the mean inequality.
-/
import Game.Levels.ProductBounds.L03_Imo2000P2

World "ProductBounds"
Level 4

Title "USA 2011, Problem 1: Balancing pair sums"
Introduction "Three positive real numbers satisfy the stated quadratic bound. Prove that the three ratios made from their pair sums and pair products add up to at least three."

Puzzle {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a^2 + b^2 + c^2 + (a+b+c)^2 ≤ 4) :
    3 ≤ (a*b+1)/(a+b)^2 + (b*c+1)/(b+c)^2 + (c*a+1)/(c+a)^2 := by
  Hint (hidden := true) "Use the quadratic constraint to replace the constant in each numerator. For the resulting sum, try a common denominator built from all three pair sums."
  have bound (x y z : ℝ) (hx : 0 < x) (hy : 0 < y)
      (hz : x^2+y^2+z^2+(x+y+z)^2 ≤ 4) :
      1/2 * (1 + (y+z)*(z+x)/(x+y)^2) ≤ (x*y+1)/(x+y)^2 := by
    field_simp
    linarith only [hz]
  have mean (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
      3 ≤ y*z/x^2 + z*x/y^2 + x*y/z^2 := by
    have cubes (u v w : ℝ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
        3*u*v*w ≤ u^3+v^3+w^3 := by
      have hs : 0 ≤ (u+v+w)*((u-v)^2+(v-w)^2+(w-u)^2) := by positivity
      linarith only [hs]
    field_simp
    linarith only [cubes (y*z) (z*x) (x*y) (by positivity) (by positivity) (by positivity)]
  have h₁ := bound a b c ha hb h
  have h₂ := bound b c a hb hc (by linarith only [h])
  have h₃ := bound c a b hc ha (by linarith only [h])
  have hm := mean (a+b) (b+c) (c+a) (by positivity) (by positivity) (by positivity)
  linarith only [h₁, h₂, h₃, hm]

Conclusion "The quadratic constraint gives a lower bound for each ratio. Their sum is controlled by the arithmetic–geometric mean inequality for three cubes."
