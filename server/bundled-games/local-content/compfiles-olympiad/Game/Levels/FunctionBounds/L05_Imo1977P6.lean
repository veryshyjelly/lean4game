/-
Copyright (c) 2021 Tian Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tian Chen
Adapted for Lean4Game: original instructions and a lower-bound induction directly on positive inputs.
-/
import Game.Levels.FunctionBounds.L04_Usa2000P1
import Mathlib.Data.PNat.Basic

World "FunctionBounds"
Level 5
Title "IMO 1977, Problem 6: The only possible function"

Introduction "A function on positive natural numbers always gives a smaller value when applied twice at `n` than when applied once at `n + 1`. Show that it fixes every input."

Puzzle (f : ℕ+ → ℕ+) (h : ∀ n, f (f n) < f (n + 1)) : ∀ n, f n = n := by
  Hint (hidden := true) "First show that any natural lower bound on the input is also a lower bound on its image. For the induction step, use the lower bound twice at the predecessor."
  have bound (k : ℕ) (n : ℕ+) (hn : k ≤ (n : ℕ)) : k ≤ (f n : ℕ) := by
    induction k generalizing n with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      by_cases small : (n : ℕ) ≤ 1
      · have fpos : 0 < (f n : ℕ) := (f n).property
        omega
      have hpos : 0 < (n : ℕ) - 1 := by omega
      let m : ℕ+ := ⟨(n : ℕ) - 1, hpos⟩
      have hm : k ≤ (m : ℕ) := by
        change k ≤ (n : ℕ) - 1
        omega
      have hmn : m + 1 = n := by
        apply Subtype.ext
        change (n : ℕ) - 1 + 1 = (n : ℕ)
        omega
      have hh := h m
      rw [hmn] at hh
      have hhh : (f (f m) : ℕ) < (f n : ℕ) := hh
      have hb := ih (f m) (ih m hm)
      omega
  have lower (n : ℕ+) : n ≤ f n := bound n n (by omega)
  have step (i : ℕ) : f i.succPNat < f (i + 1).succPNat := by
    exact lt_of_le_of_lt (lower (f i.succPNat)) (h i.succPNat)
  have mono : StrictMono (fun i : ℕ => f i.succPNat) := strictMono_nat_of_lt_succ step
  have mono' : Monotone f := by
    intro x y hxy
    have hb : x.natPred ≤ y.natPred := PNat.natPred_monotone hxy
    have hc := mono.monotone hb
    simpa only [PNat.succPNat_natPred] using hc
  intro n
  apply le_antisymm _ (lower n)
  by_contra hne
  have hp : n < f n := lt_of_not_ge hne
  have hk : (n : ℕ) < (f n : ℕ) := hp
  have hs : n + 1 ≤ f n := by
    change (n : ℕ) + 1 ≤ (f n : ℕ)
    omega
  exact (not_lt_of_ge (mono' hs)) (h n)

Conclusion "The lower bound forces the function to increase. If it ever moved an input up by at least one, monotonicity would contradict the required comparison at that input."

NewTactic intro «have» induction exact by_cases by_contra omega «let» change apply rw simpa
NewTheorem Nat.zero_le Subtype.ext lt_of_le_of_lt
  strictMono_nat_of_lt_succ PNat.natPred_monotone StrictMono.monotone PNat.succPNat_natPred
  le_antisymm lt_of_not_ge not_lt_of_ge
