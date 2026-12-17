/-
Copyright (c) 2025 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evan Chen
Adapted for Lean4Game: original instructions and a local proof of the cyclic bound.
-/
import Game.Levels.CyclicBounds.L01_Usa1980P5

World "CyclicBounds"
Level 2

Title "USA 2003, Problem 5: Three squared ratios"
Introduction "For three positive real numbers, form the displayed ratio for each cyclic ordering. Prove that the three ratios add up to at most eight."

Puzzle {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (2*a+b+c)^2/(2*a^2+(b+c)^2) + (2*b+c+a)^2/(2*b^2+(c+a)^2) +
      (2*c+a+b)^2/(2*c^2+(a+b)^2) ≤ 8 := by
  Hint (hidden := true) "Look for a bound on each ratio involving the share of the total contributed by its first variable."
  have bound (u v w : ℝ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
      (2*u+v+w)^2/(2*u^2+(v+w)^2) ≤ (4*u + (4/3)*(u+v+w))/(u+v+w) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hs : 0 ≤ (2*u-v-w)^2 * (5*u+v+w) := by positivity
    linarith only [hs]
  have ba := bound a b c ha hb hc
  have bb := bound b c a hb hc ha
  have bc := bound c a b hc ha hb
  have es : b + c + a = a + b + c := by ring
  have et : c + a + b = a + b + c := by ring
  rw [es] at bb
  rw [et] at bc
  have hsum :
      (4*a + (4/3)*(a+b+c))/(a+b+c) + (4*b + (4/3)*(a+b+c))/(a+b+c) +
        (4*c + (4/3)*(a+b+c))/(a+b+c) = 8 := by
    have hpos : 0 < a + b + c := by positivity
    field_simp
    <;> ring
  linarith only [ba, bb, bc, hsum]

Conclusion "The termwise bounds share a denominator, and their numerators add up to eight times that denominator."

NewTactic apply field_simp ring
NewTheorem div_le_div_iff₀
