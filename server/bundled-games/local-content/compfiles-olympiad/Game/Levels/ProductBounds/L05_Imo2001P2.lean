/-
Copyright (c) 2021 Tian Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tian Chen
Adapted for Lean4Game with original instructions and a local square-based bound for each radical.
-/
import Game.Levels.ProductBounds.L04_Usa2011P1
import Mathlib.Analysis.Real.Sqrt

World "ProductBounds"
Level 5

Title "IMO 2001, Problem 2: Bounding three radicals"
Introduction "For three positive real numbers, each denominator is a square root involving the square of one variable and the product of the other two. Show that the three fractions add up to at least one."

Puzzle {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    1 ≤ a / Real.sqrt (a^2+8*b*c) + b / Real.sqrt (b^2+8*c*a) +
      c / Real.sqrt (c^2+8*a*b) := by
  Hint (hidden := true) "Use the sum of the three inputs as a common scale. A square measuring the gap between a denominator and that scale can provide a bound without radicals."
  have bound (s x t : ℝ) (hs : 0 < s) (hx : 0 < x) (ht : 0 < t) :
      x*(3*s^2-t)/(2*s^3) ≤ x/Real.sqrt t := by
    have hd : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
    apply (div_le_div_iff₀ (by positivity) hd).2
    have he : Real.sqrt t ^ 2 = t := Real.sq_sqrt (le_of_lt ht)
    have hsq : 0 ≤ x*(Real.sqrt t-s)^2*(Real.sqrt t+2*s) := by positivity
    have he' : x*Real.sqrt t * (Real.sqrt t ^ 2) = x*Real.sqrt t*t := by rw [he]
    linarith only [hsq, he']
  let s : ℝ := a+b+c
  have hs : 0 < s := by positivity
  have h₁ := bound s a (a^2+8*b*c) hs ha (by positivity)
  have h₂ := bound s b (b^2+8*c*a) hs hb (by positivity)
  have h₃ := bound s c (c^2+8*a*b) hs hc (by positivity)
  have sumBound : 1 ≤ a*(3*s^2-(a^2+8*b*c))/(2*s^3) +
      b*(3*s^2-(b^2+8*c*a))/(2*s^3) + c*(3*s^2-(c^2+8*a*b))/(2*s^3) := by
    field_simp
    dsimp only [s]
    have hgap : 0 ≤ a*(b-c)^2 + b*(c-a)^2 + c*(a-b)^2 := by positivity
    linarith only [hgap]
  linarith only [sumBound, h₁, h₂, h₃]

Conclusion "The radical bounds share a positive denominator. Once it is cleared, the remaining gap is a weighted sum of squares."

NewTactic «let» dsimp
NewTheorem Real.sqrt_pos Real.sq_sqrt le_of_lt
