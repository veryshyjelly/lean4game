/-
Copyright (c) 2023 David Renshaw. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Renshaw, Kimi K3
Adapted for Lean4Game: original instructions and a descent on right triangles of square area.
-/
import Game.Puzzle
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

World "InfiniteDescent"
Level 1

Title "Bulgaria 1998, Problem 6: Descent from a quadratic equation"
Introduction "Assume that three positive integers `x`, `y`, and `z` satisfy `x^2 * y^2 = z^2 * (z^2 - x^2 - y^2)`. Derive a contradiction."

Puzzle (x y z : ℤ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x ^ 2 * y ^ 2 = z ^ 2 * (z ^ 2 - x ^ 2 - y ^ 2)) : False := by
  Hint (hidden := true) "View the relation as a quadratic in the square of the third variable. Look for three squares in arithmetic progression, then turn their common difference into the area of a right triangle."
  have squareFactor (a b w : ℤ) (hab : IsCoprime a b) (ha : 0 < a)
      (he : a * b = w ^ 2) : ∃ q : ℤ, 0 ≤ q ∧ a = q ^ 2 := by
    obtain ⟨q, hq | hq⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hab) he
    · exact ⟨|q|, abs_nonneg q, by rwa [sq_abs]⟩
    · nlinarith only [hq, ha, sq_nonneg q]
  have noTriangle (bound : ℕ) :
      ∀ (a b c d : ℤ), 0 < a → 0 < b → 0 < c → c.natAbs = bound →
        a ^ 2 + b ^ 2 = c ^ 2 → a * b = 2 * d ^ 2 → False := by
    induction bound using Nat.strong_induction_on with
    | ind bound smaller =>
      intro a b c d ha hb hc hbound hpy harea
      have htriple : PythagoreanTriple a b c := by
        simpa only [PythagoreanTriple, pow_two] using hpy
      have hg : 0 < Int.gcd a b := by
        apply Nat.pos_of_ne_zero
        intro h0
        exact (ne_of_gt ha) (Int.gcd_eq_zero_iff.mp h0).1
      obtain ⟨k, a0, b0, hk, hab0, hea, heb⟩ := Int.exists_gcd_one' hg
      have hgk : Int.gcd a b = k := by
        rw [hea, heb, Int.gcd_mul_right, hab0, Int.natAbs_natCast, one_mul]
      have hcdvd := htriple.gcd_dvd
      rw [hgk] at hcdvd
      obtain ⟨c0, hec⟩ := hcdvd
      have hk0 : 0 < (k : ℤ) := by exact_mod_cast hk
      have hak : 0 < a0 * (k : ℤ) := by rwa [← hea]
      have hbk : 0 < b0 * (k : ℤ) := by rwa [← heb]
      have hck : 0 < (k : ℤ) * c0 := by rwa [← hec]
      have ha0 := (mul_pos_iff_of_pos_right hk0).mp hak
      have hb0 := (mul_pos_iff_of_pos_right hk0).mp hbk
      have hc0 := (mul_pos_iff_of_pos_left hk0).mp hck
      have hkne : (k : ℤ)^2 ≠ 0 := by positivity
      have hnorm : a0 ^ 2 + b0 ^ 2 = c0 ^ 2 := by
        apply (mul_right_inj' hkne).mp
        rw [hea, heb, hec] at hpy
        linear_combination hpy
      have hprim : PythagoreanTriple a0 b0 c0 := by
        simpa only [PythagoreanTriple, pow_two] using hnorm
      have hparams :
          ∃ m n : ℤ, a0 * b0 = (m ^ 2 - n ^ 2) * (2 * m * n) ∧
            c0 = m ^ 2 + n ^ 2 ∧ Int.gcd m n = 1 ∧ (m + n) % 2 = 1 ∧
            0 ≤ m ∧ 0 < m ^ 2 - n ^ 2 ∧ 0 < 2 * m * n := by
        rcases hprim.even_odd_of_coprime hab0 with hEven | hOdd
        · have hflip : PythagoreanTriple b0 a0 c0 := hprim.symm
          have hcop : Int.gcd b0 a0 = 1 := by rwa [Int.gcd_comm]
          obtain ⟨m, n, hm, hn, hcn, hgcd, hpar, hm0⟩ :=
            hflip.coprime_classification' hcop hEven.2 hc0
          have hparity : (m + n) % 2 = 1 := by rcases hpar with hpar | hpar <;> omega
          refine ⟨m, n, ?_, hcn, hgcd, hparity, hm0, ?_, ?_⟩
          · rw [hm, hn]
            ring
          · rwa [← hm]
          · rwa [← hn]
        · obtain ⟨m, n, hm, hn, hcn, hgcd, hpar, hm0⟩ :=
            hprim.coprime_classification' hab0 hOdd.1 hc0
          have hparity : (m + n) % 2 = 1 := by rcases hpar with hpar | hpar <;> omega
          exact ⟨m, n, by rw [hm, hn], hcn, hgcd, hparity, hm0, by rwa [← hm], by rwa [← hn]⟩
      obtain ⟨m, n, hp, hcn, hcop, hparity, hm0, hdiff, hprod⟩ := hparams
      have hm : 0 < m := by
        by_contra hh
        have he : m = 0 := by omega
        rw [he] at hprod
        norm_num at hprod
      have hn : 0 < n := (mul_pos_iff_of_pos_left (by omega : 0 < 2 * m)).mp hprod
      have hnm : n < m := by
        by_contra hnlt
        have hle : m ≤ n := by omega
        have hs := pow_le_pow_left₀ hm0 hle 2
        omega
      have hdScale : d ^ 2 = (k : ℤ)^2 * (m * n * ((m + n) * (m - n))) := by
        apply (mul_right_inj' (by decide : (2 : ℤ) ≠ 0)).mp
        have hfact : a * b = (k : ℤ)^2 * (a0 * b0) := by
          rw [hea, heb]
          ring
        rw [hfact, hp] at harea
        linear_combination -harea
      have hdvd : (k : ℤ) ^ 2 ∣ d ^ 2 := ⟨_, hdScale⟩
      obtain ⟨e, he⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp hdvd
      have hSquare : m * n * ((m + n) * (m - n)) = e ^ 2 := by
        apply (mul_right_inj' hkne).mp
        rw [he] at hdScale
        linear_combination -hdScale
      have hmn : IsCoprime m n := Int.isCoprime_iff_gcd_eq_one.mpr hcop
      have hBezout := hmn
      obtain ⟨u, v, huv⟩ := hBezout
      have hmp : IsCoprime m (m + n) :=
        ⟨u - v, v, by linear_combination huv⟩
      have hmm : IsCoprime m (m - n) :=
        ⟨u + v, -v, by linear_combination huv⟩
      have hnp : IsCoprime n (m + n) :=
        ⟨v - u, u, by linear_combination huv⟩
      have hnm' : IsCoprime n (m - n) :=
        ⟨u + v, u, by linear_combination huv⟩
      have hodd : IsCoprime (m + n) 2 :=
        ⟨1, -((m + n) / 2), by omega⟩
      have hcopSides : IsCoprime (m + n) (m - n) := by
        obtain ⟨s, t, hst⟩ := hodd.mul_right hmp.symm
        exact ⟨s + t, t, by linear_combination hst⟩
      obtain ⟨q, hq0, hq⟩ := squareFactor m (n * ((m + n) * (m - n))) e
        (hmn.mul_right (hmp.mul_right hmm)) hm (by linear_combination hSquare)
      obtain ⟨r, hr0, hr⟩ := squareFactor n (m * ((m + n) * (m - n))) e
        (hmn.symm.mul_right (hnp.mul_right hnm')) hn (by linear_combination hSquare)
      obtain ⟨p, hp0, hpsq⟩ := squareFactor (m + n) (m * n * (m - n)) e
        ((hmp.symm.mul_right hnp.symm).mul_right hcopSides) (by omega)
        (by linear_combination hSquare)
      obtain ⟨s, hs0, hssq⟩ := squareFactor (m - n) (m * n * (m + n)) e
        ((hmm.symm.mul_right hnm'.symm).mul_right hcopSides.symm) (by omega)
        (by linear_combination hSquare)
      have hqpos : 0 < q := by
        by_contra hqnot
        have hzq : q = 0 := by omega
        rw [hzq] at hq
        norm_num at hq
        omega
      have hq2 : 2 ≤ q := by
        by_contra hqnot
        have hqo : q = 1 := by omega
        rw [hqo] at hq
        norm_num at hq
        omega
      have hsp : s < p := by
        by_contra hnot
        have hle : p ≤ s := by omega
        have hsquare := pow_le_pow_left₀ hp0 hle 2
        omega
      have hsmall : 2 * q < c := by
        have hqle : 2 * q ≤ m := by
          have hval := mul_nonneg hq0 (by omega : 0 ≤ q - 2)
          nlinarith only [hval, hq]
        have hmc : m < c0 := by
          have hval := mul_pos hm (by omega : 0 < m - 1)
          nlinarith only [hval, hcn, sq_nonneg n]
        have hcc : c0 ≤ c := by
          have hval := mul_nonneg (by omega : 0 ≤ (k : ℤ) - 1) (le_of_lt hc0)
          nlinarith only [hval, hec]
        omega
      have hnat : (2 * q).natAbs < bound := by
        have hcabs : (c.natAbs : ℤ) = c := Int.natAbs_of_nonneg (le_of_lt hc)
        have hqabs : ((2 * q).natAbs : ℤ) = 2 * q := Int.natAbs_of_nonneg (by omega)
        have hh : ((2 * q).natAbs : ℤ) < (c.natAbs : ℤ) := by
          rwa [hqabs, hcabs]
        rw [← hbound]
        exact_mod_cast hh
      have hnext : (p + s) ^ 2 + (p - s) ^ 2 = (2 * q) ^ 2 := by
        linear_combination -2 * hpsq - 2 * hssq + 4 * hq
      have hnextArea : (p + s) * (p - s) = 2 * r ^ 2 := by
        linear_combination -hpsq + hssq + 2 * hr
      exact smaller _ hnat (p + s) (p - s) (2 * q) r
        (by omega) (by omega) (by omega) rfl hnext hnextArea
  let a := x ^ 2 + y ^ 2
  let b := 2 * x * y
  let c := 2 * z ^ 2 - a
  let d := x ^ 2 - y ^ 2
  have hx2 : 0 < x ^ 2 := by positivity
  have hy2 : 0 < y ^ 2 := by positivity
  have hp : 0 < z ^ 2 * (z ^ 2 - x ^ 2 - y ^ 2) := by
    rw [← h]
    positivity
  have hgap := (mul_pos_iff_of_pos_left (by positivity : 0 < z ^ 2)).mp hp
  have hcl : 0 < c + d := by
    dsimp [c, a, d]
    linarith only [hgap, hx2]
  have hcr : 0 < c - d := by
    dsimp [c, a, d]
    linarith only [hgap, hy2]
  have ha : 0 < 2 * a := by dsimp [a]; positivity
  have hcsq : c ^ 2 = a ^ 2 + b ^ 2 := by
    dsimp [c, a, b]
    linear_combination -4 * h
  have hdsq : d ^ 2 = a ^ 2 - b ^ 2 := by
    dsimp [d, a, b]
    ring
  have hTriangle : (c + d) ^ 2 + (c - d) ^ 2 = (2 * a) ^ 2 := by
    linear_combination 2 * hcsq + 2 * hdsq
  have hArea : (c + d) * (c - d) = 2 * b ^ 2 := by
    linear_combination hcsq - hdsq
  exact noTriangle (2 * a).natAbs (c + d) (c - d) (2 * a) b
    hcl hcr ha rfl hTriangle hArea

Conclusion "The equation gives a right triangle whose area is a nonzero square. Factoring the area of a primitive right triangle produces four coprime squares, which construct a second right triangle of square area with a smaller hypotenuse."

NewTactic «have» obtain exact rwa linarith nlinarith induction intro simpa apply rw exact_mod_cast positivity
  linear_combination rcases omega refine ring by_contra norm_num decide «let» dsimp
NewTheorem Int.sq_of_gcd_eq_one Int.isCoprime_iff_gcd_eq_one abs_nonneg sq_abs sq_nonneg
  Nat.strong_induction_on PythagoreanTriple pow_two Nat.pos_of_ne_zero ne_of_gt
  Int.gcd_eq_zero_iff Int.exists_gcd_one' Int.gcd_mul_right Int.natAbs_natCast one_mul
  PythagoreanTriple.gcd_dvd mul_pos_iff_of_pos_right mul_pos_iff_of_pos_left mul_right_inj'
  PythagoreanTriple.even_odd_of_coprime PythagoreanTriple.symm Int.gcd_comm
  PythagoreanTriple.coprime_classification' pow_le_pow_left₀ Int.pow_dvd_pow_iff two_ne_zero
  IsCoprime.mul_right IsCoprime.symm mul_nonneg mul_pos le_of_lt Int.natAbs_of_nonneg
