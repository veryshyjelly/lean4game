/-
Copyright (c) 2021 Sara Díaz Real. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sara Díaz Real
Adapted for Lean4Game: reused the warm-up lemma and added teaching material.
-/
import Game.Levels.NumberTheory.L01_Divisibility
import Mathlib.Algebra.Ring.Associated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

DvdProduct olympiad2001_dvd_product

World "NumberTheory"
Level 2

Title "IMO 2001, Problem 6"
Introduction "Four positive integers come in decreasing order and satisfy the equation from the warm-up. Show that the first pair's product plus the last pair's product cannot be prime. The plan is to turn the warm-up's divisibility into two cases, then rule out each case by size."

/-- `intro h` assumes the proposition `h` when the goal is an implication or a negation. -/
TacticDoc intro

/-- `omega` proves linear arithmetic facts about integers and natural numbers. -/
TacticDoc omega

/-- `positivity` proves that expressions built from positive or nonnegative terms have the required sign. -/
TacticDoc positivity

/-- `nlinarith only [h₁, h₂, …]` uses the listed facts to prove polynomial comparisons or contradictions. -/
TacticDoc nlinarith

/-- If `p` is prime and `x ∣ p * y`, then either `p ∣ x` or `x ∣ y`. -/
TheoremDoc Prime.left_dvd_or_dvd_right_of_dvd_mul as "Prime.left_dvd_or_dvd_right_of_dvd_mul"

/-- If `x ∣ y` and `y` is a positive integer, then `x ≤ y`. -/
TheoremDoc Int.le_of_dvd as "Int.le_of_dvd"

/-- The contest equation makes `a * c + b * d` divide the product of the other two pairwise sums. -/
TheoremDoc olympiad2001_dvd_product as "olympiad2001_dvd_product"

Puzzle (a b c d : ℤ) (hd : 0 < d) (hdc : d < c)
    (hcb : c < b) (hba : b < a)
    (h : a * c + b * d = (a + b - c + d) * (-a + b + c + d)) :
    ¬ Prime (a * b + c * d) := by
  Hint (hidden := true) (strict := true) "Start with `intro hp` to assume `a * b + c * d` is prime and aim for a contradiction."
  intro hp
  Hint (hidden := true) (strict := true) "Recover the divisibility from the warm-up: try `have hdiv := olympiad2001_dvd_product a b c d {h}`."
  have hdiv := olympiad2001_dvd_product a b c d h
  Hint (hidden := true) (strict := true) "Try `have ha : 0 < a := by omega`. The ordering gives positivity, which you will need to bound divisors."
  have ha : 0 < a := by omega
  Hint (hidden := true) (strict := true) "Get the next sign with `have hb : 0 < b := by omega`."
  have hb : 0 < b := by omega
  Hint (hidden := true) (strict := true) "Get the last missing sign with `have hc : 0 < c := by omega`."
  have hc : 0 < c := by omega
  Hint (hidden := true) (strict := true) "Split the prime-divisor alternatives with `rcases {hp}.left_dvd_or_dvd_right_of_dvd_mul {hdiv} with hleft | hright`."
  rcases hp.left_dvd_or_dvd_right_of_dvd_mul hdiv with hleft | hright
  · Hint (hidden := true) (strict := true) "To bound the divisor in `{hleft}`, show its dividend is positive: `have hpos : 0 < a * c + b * d := by positivity`."
    have hpos : 0 < a * c + b * d := by positivity
    Hint (hidden := true) (strict := true) "Use `have hle := Int.le_of_dvd {hpos} {hleft}` to bound `a * b + c * d` from above."
    have hle := Int.le_of_dvd hpos hleft
    Hint (hidden := true) (strict := true) "The bound goes the wrong way: the difference is `(a - d) * (b - c)`. Try `nlinarith only [{hba}, {hcb}, {hdc}, {h}, {hle}]`."
    nlinarith only [hba, hcb, hdc, h, hle]
  · Hint (hidden := true) (strict := true) "To bound the divisor in `{hright}`, show its dividend is positive: `have hpos : 0 < a * d + b * c := by positivity`."
    have hpos : 0 < a * d + b * c := by positivity
    Hint (hidden := true) (strict := true) "Use `have hle := Int.le_of_dvd {hpos} {hright}` to bound `a * c + b * d` from above."
    have hle := Int.le_of_dvd hpos hright
    Hint (hidden := true) (strict := true) "The bound goes the wrong way: the difference is `(a - b) * (c - d)`. Try `nlinarith only [{hba}, {hdc}, {h}, {hle}]`."
    nlinarith only [hba, hdc, h, hle]

Conclusion "The warm-up gave a divisor of a product. Primality then forced one of two divisibilities, and in each case the would-be divisor was larger than the positive dividend."

NewTactic intro omega positivity nlinarith
NewTheorem olympiad2001_dvd_product Prime.left_dvd_or_dvd_right_of_dvd_mul Int.le_of_dvd
