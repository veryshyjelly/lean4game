/-
Copyright (c) 2023 David Renshaw. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Renshaw
Adapted for Lean4Game: original instructions and a proof with commuting recurrence operators.
-/
import Game.Puzzle
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Ring

/-- The recurrence defined by shifting the second input. -/
def bulgariaPolynomialShift {R : Type} [CommRing R] : ℕ → R → R → R
  | 0, _, _ => 1
  | n + 1, x, y =>
      (x + y - 1) * (y + 1) * bulgariaPolynomialShift n x (y + 2) +
        (y - y^2) * bulgariaPolynomialShift n x y

World "PolynomialSymmetries"
Level 1

Title "Bulgaria 1998, Problem 8: Symmetry in a polynomial recurrence"
Introduction "Start with the constant polynomial one. The recurrence uses the preceding polynomial at `(x, y)` and at `(x, y + 2)`. Show that every term is invariant under exchanging the two inputs, in any commutative ring."

Puzzle {R : Type} [CommRing R] (n : ℕ) (x y : R) :
    bulgariaPolynomialShift n x y = bulgariaPolynomialShift n y x := by
  Hint (hidden := true) "Form the analogous recurrence step that shifts the first input. Compare applying the two kinds of step in opposite orders."
  let shiftX (f : R → R → R) (x y : R) :=
    (x + y - 1) * (x + 1) * f (x + 2) y + (x - x^2) * f x y
  let shiftY (f : R → R → R) (x y : R) :=
    (x + y - 1) * (y + 1) * f x (y + 2) + (y - y^2) * f x y
  have hY (k : ℕ) : bulgariaPolynomialShift (k + 1) = shiftY (bulgariaPolynomialShift k) := rfl
  have hcommute (f : R → R → R) : shiftX (shiftY f) = shiftY (shiftX f) := by
    funext u v
    dsimp [shiftX, shiftY]
    ring
  have hX : ∀ k, shiftX (bulgariaPolynomialShift k) = bulgariaPolynomialShift (k + 1) := by
    intro k
    induction k with
    | zero =>
      funext u v
      dsimp [shiftX, bulgariaPolynomialShift]
      ring
    | succ k ih =>
      calc
        _ = shiftX (shiftY (bulgariaPolynomialShift k)) := by rw [hY k]
        _ = shiftY (shiftX (bulgariaPolynomialShift k)) := hcommute _
        _ = _ := by rw [ih, ← hY (k + 1)]
  have hswap : ∀ k (u v : R), bulgariaPolynomialShift k u v = bulgariaPolynomialShift k v u := by
    intro k
    induction k with
    | zero => intro u v; rfl
    | succ k ih =>
      intro u v
      calc
        _ = shiftY (bulgariaPolynomialShift k) u v := rfl
        _ = shiftX (bulgariaPolynomialShift k) v u := by
          dsimp [shiftX, shiftY]
          rw [ih u (v + 2), ih u v]
          ring
        _ = _ := congrFun (congrFun (hX k) v) u
  exact hswap n x y

Conclusion "The two recurrence steps commute and agree on the constant starting polynomial. This makes them agree at each stage, which lets the input exchange pass through the recurrence."

NewTactic «let» «have» rfl funext dsimp ring intro induction «calc» rw exact
NewDefinition bulgariaPolynomialShift
NewTheorem congrFun Eq.refl
