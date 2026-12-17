/-
Copyright (c) 2026 Constantin Seebach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantin Seebach
Adapted for Lean4Game: original instructions and a direct insertion bijection.
-/
import Game.Puzzle
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open scoped BigOperators

World "CompetitionArguments"
Level 1

Title "IMO 1981, Problem 2: The average of subset minima"
Introduction "Choose each `r`-element subset of the integers from 1 through `n` once, with `1 ≤ r ≤ n`. Prove that the mean of their smallest elements is `(n + 1) / (r + 1)`. The multiset of minima keeps repeated values, and the mean is taken in the rationals."

Puzzle (n r : ℕ) (rpos : 1 ≤ r) (hrn : r ≤ n) :
    let minima : Multiset ℕ := ((Finset.Icc 1 n).powersetCard r).val.map (fun s => s.min.getD 0)
    (minima.sum : ℚ) / minima.card = ((n : ℚ) + 1) / ((r : ℚ) + 1) := by
  Hint (hidden := true) "For every subset, count all nonnegative integers below its minimum. Inserting any one of them produces a larger subset with a recognizable new least element."
  let S := (Finset.Icc 1 n).powersetCard r
  let T := (Finset.Icc 0 n).powersetCard (r + 1)
  let pairs := S.sigma (fun s => Finset.range (s.min.getD 0))
  have minFacts (s : Finset ℕ) (hs : s ∈ S) :
      s.min.getD 0 ∈ s ∧ ∀ x ∈ s, s.min.getD 0 ≤ x := by
    have hc := (Finset.mem_powersetCard.mp hs).2
    have hp : 0 < s.card := by omega
    obtain ⟨m, hm⟩ := Finset.min_of_nonempty (Finset.card_pos.mp hp)
    have hval : s.min.getD 0 = m := by
      rw [hm] <;> rfl
    rw [hval]
    exact ⟨Finset.mem_of_min hm, fun x hx => Finset.min_le_of_eq hx hm⟩
  have outside (s : Finset ℕ) (hs : s ∈ S) (x : ℕ) (hx : x < s.min.getD 0) :
      x ∉ s := by
    intro hxs
    exact (not_lt_of_ge ((minFacts s hs).2 x hxs)) hx
  have lower (s : Finset ℕ) (hs : s ∈ S) (x y : ℕ) (hx : x < s.min.getD 0)
      (hy : y ∈ insert x s) : x ≤ y := by
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact le_rfl
    · exact le_trans (le_of_lt hx) ((minFacts s hs).2 y hy)
  have hCard : pairs.card = T.card := by
    apply Finset.card_bij (fun p _ => insert p.2 p.1)
    · intro p hp
      obtain ⟨s, x⟩ := p
      obtain ⟨hs, hx⟩ := Finset.mem_sigma.mp hp
      have hxl : x < s.min.getD 0 := Finset.mem_range.mp hx
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
      have hminn : s.min.getD 0 ≤ n := (Finset.mem_Icc.mp (hsub (minFacts s hs).1)).2
      have hxle : x ≤ n := le_trans (le_of_lt hxl) hminn
      apply Finset.mem_powersetCard.mpr
      refine ⟨?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, hxle⟩
        · exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp (hsub hy)).2⟩
      · rw [Finset.card_insert_of_notMem (outside s hs x hxl), hcard]
    · intro p hp q hq he
      obtain ⟨s, x⟩ := p
      obtain ⟨t, y⟩ := q
      obtain ⟨hs, hx⟩ := Finset.mem_sigma.mp hp
      obtain ⟨ht, hy⟩ := Finset.mem_sigma.mp hq
      have hxl : x < s.min.getD 0 := Finset.mem_range.mp hx
      have hyl : y < t.min.getD 0 := Finset.mem_range.mp hy
      change insert x s = insert y t at he
      have hxy : x ≤ y := lower s hs x y hxl (by rw [he]; exact Finset.mem_insert_self _ _)
      have hyx : y ≤ x := lower t ht y x hyl (by rw [← he]; exact Finset.mem_insert_self _ _)
      have heq : x = y := le_antisymm hxy hyx
      subst y
      have hsErase := Finset.erase_insert (outside s hs x hxl)
      have htErase := Finset.erase_insert (outside t ht x hyl)
      have hst : s = t := by rw [← hsErase, he, htErase]
      subst t
      rfl
    · intro u hu
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hu
      have hp : 0 < u.card := by omega
      have hne := Finset.card_pos.mp hp
      let z := u.min' hne
      have hz : z ∈ u := Finset.min'_mem u hne
      let s := u.erase z
      have hs : s ∈ S := by
        apply Finset.mem_powersetCard.mpr
        refine ⟨?_, ?_⟩
        · intro y hy
          have hyu := (Finset.mem_erase.mp hy).2
          have hzy : z < y := Finset.min'_lt_of_mem_erase_min' u hne hy
          exact Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp (hsub hyu)).2⟩
        · change (u.erase z).card = r
          rw [Finset.card_erase_of_mem hz, hcard]
          omega
      have hzlt : z < s.min.getD 0 := Finset.min'_lt_of_mem_erase_min' u hne (minFacts s hs).1
      exact ⟨⟨s, z⟩, Finset.mem_sigma.mpr ⟨hs, Finset.mem_range.mpr hzlt⟩, Finset.insert_erase hz⟩
  have hsum : ∑ s ∈ S, s.min.getD 0 = (n + 1).choose (r + 1) := by
    simpa only [pairs, T, Finset.card_sigma, Finset.card_range, Finset.card_powersetCard,
      Nat.card_Icc, Nat.sub_zero] using hCard
  have hden : S.card = n.choose r := by simp [S, Finset.card_powersetCard]
  have hnz : ((n.choose r : ℕ) : ℚ) ≠ 0 := by
    have hne := Nat.ne_of_gt (Nat.choose_pos hrn)
    exact_mod_cast hne
  have hrnz : (r : ℚ) + 1 ≠ 0 := by positivity
  have hbinom := Eq.symm (Nat.add_one_mul_choose_eq n r)
  change ((∑ s ∈ S, s.min.getD 0 : ℕ) : ℚ) /
      (S.val.map (fun s => s.min.getD 0)).card = ((n : ℚ) + 1) / ((r : ℚ) + 1)
  rw [Multiset.card_map]
  change ((∑ s ∈ S, s.min.getD 0 : ℕ) : ℚ) / S.card = ((n : ℚ) + 1) / ((r : ℚ) + 1)
  rw [hsum, hden]
  apply (div_eq_div_iff hnz hrnz).mpr
  exact_mod_cast hbinom

Conclusion "Every subset of size `r + 1` in the enlarged interval has one decomposition into its least element and the remaining subset. This turns the sum of minima into a binomial coefficient, and the adjacent binomial coefficients give the mean."

NewTactic «let» «have» omega obtain rw exact intro rcases apply refine change subst rfl simpa simp
  exact_mod_cast positivity
NewTheorem Finset.mem_powersetCard Finset.min_of_nonempty Finset.card_pos Finset.mem_of_min
  Finset.min_le_of_eq not_lt_of_ge Finset.mem_insert le_rfl le_trans le_of_lt Finset.card_bij
  Finset.mem_sigma Finset.mem_range Finset.mem_Icc Nat.zero_le Finset.card_insert_of_notMem
  Finset.mem_insert_self le_antisymm Finset.erase_insert Finset.min'_mem Finset.mem_erase
  Finset.min'_lt_of_mem_erase_min' Finset.card_erase_of_mem Finset.insert_erase Finset.card_sigma
  Finset.card_range Finset.card_powersetCard Nat.card_Icc Nat.sub_zero Nat.choose_pos Nat.ne_of_gt Eq.symm
  Nat.add_one_mul_choose_eq Multiset.card_map div_eq_div_iff
