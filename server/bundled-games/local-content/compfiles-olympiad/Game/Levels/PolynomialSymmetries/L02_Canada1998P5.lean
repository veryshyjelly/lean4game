/-
Copyright (c) 2023 David Renshaw. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Renshaw, Kimi K3
Adapted for Lean4Game: original instructions and separate local arguments for descent and invariance.
-/
import Game.Puzzle
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-- Consecutive terms are obtained by the prescribed integral recurrence. -/
def canadaIntegerSequence (m : ℕ) : ℕ → ℤ
  | 0 => 0
  | 1 => (m : ℤ)
  | n + 2 => (m : ℤ)^2 * canadaIntegerSequence m (n + 1) - canadaIntegerSequence m n

World "PolynomialSymmetries"
Level 2

Title "Canada 1998, Problem 5: Consecutive terms from a quadratic relation"
Introduction "Fix a positive natural number `m`. Start the integer sequence at zero and `m`, and obtain each next term by multiplying the previous term by `m²` and subtracting the term before that. Prove that a pair of natural numbers in nondecreasing order satisfies the displayed equation exactly when it occurs consecutively in this sequence."

Puzzle (m : ℕ) (hm : 0 < m) (a b : ℕ) (hab : a ≤ b) :
    a^2 + b^2 = m^2 * (a * b + 1) ↔
      ∃ n : ℕ, (a : ℤ) = canadaIntegerSequence m n ∧
        (b : ℤ) = canadaIntegerSequence m (n + 1) := by
  Hint (hidden := true) "View the equation as a quadratic in the larger coordinate. The other root can give a smaller solution, and the recurrence reverses that descent."
  have invariant : ∀ n : ℕ, (canadaIntegerSequence m n)^2 + (canadaIntegerSequence m (n + 1))^2 =
      (m : ℤ)^2 * (canadaIntegerSequence m n * canadaIntegerSequence m (n + 1) + 1) := by
    intro n
    induction n with
    | zero => simp [canadaIntegerSequence] <;> ring
    | succ n ih =>
      have next : canadaIntegerSequence m (n + 1 + 1) =
          (m : ℤ)^2 * canadaIntegerSequence m (n + 1) - canadaIntegerSequence m n := rfl
      rw [next]
      linear_combination ih
  have descent : ∀ x y : ℕ, x ≤ y → x^2 + y^2 = m^2 * (x * y + 1) →
      ∃ n : ℕ, (x : ℤ) = canadaIntegerSequence m n ∧
        (y : ℤ) = canadaIntegerSequence m (n + 1) := by
    intro x
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      intro y hxy h
      by_cases hx : x = 0
      · subst x
        have hsq : y^2 = m^2 := by simpa using h
        have hsqZ : (y : ℤ)^2 = (m : ℤ)^2 := by exact_mod_cast hsq
        have hym : y = m := by
          have hyNonneg : 0 ≤ (y : ℤ) := by positivity
          have hmNonneg : 0 ≤ (m : ℤ) := by positivity
          have hz := (sq_eq_sq₀ hyNonneg hmNonneg).mp hsqZ
          exact_mod_cast hz
        subst y
        exact ⟨0, rfl, rfl⟩
      have hxN : 0 < x := Nat.pos_of_ne_zero hx
      have hxZ : 0 < (x : ℤ) := by exact_mod_cast hxN
      have hyZ : 0 ≤ (y : ℤ) := by positivity
      have hxyZ : (x : ℤ) ≤ y := by exact_mod_cast hxy
      have hmZ : 0 < (m : ℤ) := by exact_mod_cast hm
      have equation : (x : ℤ)^2 + (y : ℤ)^2 = (m : ℤ)^2 * ((x : ℤ) * (y : ℤ) + 1) := by
        exact_mod_cast h
      let w := (m : ℤ)^2 * (x : ℤ) - y
      have jump : w^2 + (x : ℤ)^2 = (m : ℤ)^2 * (w * (x : ℤ) + 1) := by
        dsimp [w]
        linear_combination equation
      have product : (y : ℤ) * w = (x : ℤ)^2 - (m : ℤ)^2 := by
        dsimp [w]
        linear_combination -equation
      have hnonneg : 0 ≤ w := by
        by_contra hw
        have hw1 : w ≤ -1 := by omega
        have hmul := mul_le_mul_of_nonneg_right hw1 (le_of_lt hxZ)
        have hxOne : (1 : ℤ) ≤ (x : ℤ) := by omega
        have hterm : w * (x : ℤ) + 1 ≤ 0 := by nlinarith only [hxOne, hmul]
        have hnonpos := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (m : ℤ)) hterm
        have hpositive : 0 < (x : ℤ)^2 := sq_pos_of_ne_zero (ne_of_gt hxZ)
        nlinarith only [jump, hnonpos, sq_nonneg w, hpositive]
      have hlt : w < (x : ℤ) := by
        have hmpositive : 0 < (m : ℤ)^2 := sq_pos_of_ne_zero (ne_of_gt hmZ)
        have hmul := mul_le_mul_of_nonneg_left hxyZ (le_of_lt hxZ)
        have hprodLt : (y : ℤ) * w < (y : ℤ) * (x : ℤ) := by
          rw [product]
          nlinarith only [hmul, hmpositive]
        exact lt_of_mul_lt_mul_left hprodLt hyZ
      obtain ⟨z, hw⟩ := Int.eq_ofNat_of_zero_le hnonneg
      have hzx : z < x := by rw [hw] at hlt; exact_mod_cast hlt
      have equation' : z^2 + x^2 = m^2 * (z * x + 1) := by
        rw [hw] at jump
        exact_mod_cast jump
      obtain ⟨k, hz, hxs⟩ := ih z hzx x (le_of_lt hzx) equation'
      refine ⟨k + 1, hxs, ?_⟩
      change (y : ℤ) = (m : ℤ)^2 * canadaIntegerSequence m (k + 1) - canadaIntegerSequence m k
      rw [← hxs, ← hz, ← hw]
      dsimp [w]
      ring
  constructor
  · intro h
    exact descent a b hab h
  · rintro ⟨n, ha, hb⟩
    have h : (a : ℤ)^2 + (b : ℤ)^2 = (m : ℤ)^2 * ((a : ℤ) * (b : ℤ) + 1) := by
      rw [ha, hb]
      exact invariant n
    exact_mod_cast h

Conclusion "The quadratic relation is invariant under the recurrence step. At a positive smaller coordinate, switching to the other root decreases that coordinate until the pair is zero and m."

NewTactic «have» intro induction simp ring rfl rw linear_combination by_cases subst simpa
  exact_mod_cast positivity exact «let» dsimp by_contra omega nlinarith obtain refine change
  constructor rintro
NewDefinition canadaIntegerSequence
NewTheorem Nat.strong_induction_on sq_eq_sq₀ Nat.pos_of_ne_zero mul_le_mul_of_nonneg_right
  le_of_lt mul_nonpos_of_nonneg_of_nonpos sq_nonneg sq_pos_of_ne_zero ne_of_gt
  mul_le_mul_of_nonneg_left lt_of_mul_lt_mul_left Int.eq_ofNat_of_zero_le
