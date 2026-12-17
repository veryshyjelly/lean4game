const quotient = 'use b ^ 2 + b * d + d ^ 2'

/** @type {Record<string, { title: string, warmup: string[], challenge: [string, RegExp][] }>} */
export const proofs = {
  Inequalities: {
    title: 'IMO 1964, Problem 2',
    warmup: ['ring'],
    challenge: [
      ['wlog ordered : c ≤ b generalizing a b c with swap', /Start with `wlog/],
      ['have flipped : b ≤ c := le_of_not_ge ordered', /`le_of_not_ge ordered`/],
      [
        'linarith only [swap a c b ha hc hb flipped]',
        /Apply `swap` to the order `a, c, b`.*`flipped`/,
      ],
      [
        'wlog descending : b ≤ a generalizing a b c with permute',
        /Now try `wlog/,
      ],
      [
        'have middle : a ≤ b := le_of_not_ge descending',
        /`le_of_not_ge descending`/,
      ],
      ['rcases le_total c a with below | above', /Use `rcases le_total c a`/],
      [
        'linarith only [permute b a c hb ha hc below middle]',
        /Apply `permute` to the order `b, a, c`.*`below`.*`middle`/,
      ],
      [
        'linarith only [permute b c a hb hc ha above ordered]',
        /Apply `permute` to the order `b, c, a`.*`above`.*`ordered`/,
      ],
      ['apply sub_nonneg.mp', /Use `apply sub_nonneg\.mp`/],
      ['rw [olympiad_gap]', /Use `rw \[olympiad_gap\]`/],
      [
        'have sum_nonneg : 0 ≤ a + b - c := by linarith',
        /show `0 ≤ a \+ b - c` with `linarith`/,
      ],
      [
        'have smallest : c ≤ a := le_trans ordered descending',
        /`le_trans ordered descending`/,
      ],
      [
        'exact add_nonneg (mul_nonneg (sq_nonneg _) sum_nonneg)\n  (mul_nonneg (mul_nonneg hc (sub_nonneg.mpr smallest)) (sub_nonneg.mpr ordered))',
        /`add_nonneg`.*`sum_nonneg`.*`smallest`.*`ordered`/,
      ],
    ],
  },
  NumberTheory: {
    title: 'IMO 2001, Problem 6',
    warmup: [quotient, 'linear_combination b * d * h'],
    challenge: [
      ['intro assumedPrime', /Start with `intro hp`/],
      [
        'have dividesProduct := olympiad2001_dvd_product a b c d h',
        /olympiad2001_dvd_product a b c d h/,
      ],
      ['have positiveA : 0 < a := by omega', /`have ha : 0 < a := by omega`/],
      ['have positiveB : 0 < b := by omega', /`have hb : 0 < b := by omega`/],
      ['have positiveC : 0 < c := by omega', /`have hc : 0 < c := by omega`/],
      [
        'rcases assumedPrime.left_dvd_or_dvd_right_of_dvd_mul dividesProduct with dividesLeft | dividesRight',
        /`rcases assumedPrime\.left_dvd_or_dvd_right_of_dvd_mul dividesProduct with/,
      ],
      [
        'have leftPositive : 0 < a * c + b * d := by positivity',
        /`dividesLeft`.*`have hpos : 0 < a \* c \+ b \* d := by positivity`/,
      ],
      [
        'have leftBound := Int.le_of_dvd leftPositive dividesLeft',
        /`have hle := Int\.le_of_dvd leftPositive dividesLeft`/,
      ],
      [
        'nlinarith only [hba, hcb, hdc, h, leftBound]',
        /`nlinarith only \[hba, hcb, hdc, h, leftBound\]`/,
      ],
      [
        'have rightPositive : 0 < a * d + b * c := by positivity',
        /`dividesRight`.*`have hpos : 0 < a \* d \+ b \* c := by positivity`/,
      ],
      [
        'have rightBound := Int.le_of_dvd rightPositive dividesRight',
        /`have hle := Int\.le_of_dvd rightPositive dividesRight`/,
      ],
      [
        'nlinarith only [hba, hdc, h, rightBound]',
        /`nlinarith only \[hba, hdc, h, rightBound\]`/,
      ],
    ],
  },
}

const floorResidues = [
  'let a : ℤ := ⌊5*x⌋ - 5 * ⌊x⌋',
  'let b : ℤ := ⌊5*y⌋ - 5 * ⌊y⌋',
  'let c : ℤ := ⌊3*x+y⌋ - 3 * ⌊x⌋ - ⌊y⌋',
  'let d : ℤ := ⌊3*y+x⌋ - 3 * ⌊y⌋ - ⌊x⌋',
  `have bounds (z : ℝ) : 0 ≤ ⌊5*z⌋ - 5 * ⌊z⌋ ∧ ⌊5*z⌋ - 5 * ⌊z⌋ < 5 := by
  constructor
  · have hz : 5 * ⌊z⌋ ≤ ⌊5*z⌋ := by
      apply Int.le_floor.mpr
      push_cast
      linarith [Int.floor_le z]
    omega
  · have hz : ⌊5*z⌋ ≤ 5 * ⌊z⌋ + 4 := by
      apply Int.floor_le_iff.mpr
      push_cast
      linarith [Int.lt_floor_add_one z]
    omega`,
  'obtain ⟨ha0, ha5⟩ := bounds x',
  'obtain ⟨hb0, hb5⟩ := bounds y',
  'change 0 ≤ a at ha0',
  'change a < 5 at ha5',
  'change 0 ≤ b at hb0',
  'change b < 5 at hb5',
  `have hc : 5 * c < 3 * a + b + 4 := by
  apply (Int.cast_lt (R := ℝ)).mp
  dsimp [a, b, c]
  push_cast
  linarith [Int.floor_le (3*x+y), Int.lt_floor_add_one (5*x), Int.lt_floor_add_one (5*y)]`,
  `have hd : 5 * d < 3 * b + a + 4 := by
  apply (Int.cast_lt (R := ℝ)).mp
  dsimp [a, b, d]
  push_cast
  linarith [Int.floor_le (3*y+x), Int.lt_floor_add_one (5*y), Int.lt_floor_add_one (5*x)]`,
  'have hab : c + d ≤ a + b := by interval_cases a <;> interval_cases b <;> omega',
  'dsimp [a, b, c, d] at hab',
]

export const challengeBatches = {
  UsaOlympiadProofs: [
    {
      level: 1,
      title: 'USA 1988, Problem 1: The denominator of a repeating decimal',
      upstream: 'Usa1988P1.usa1988_p1',
      hint: /Cross-multiply/,
      tactics: [
        'let N := a * (10 ^ s - 1) + b',
        'let D := 10 ^ r * (10 ^ s - 1)',
        `have largePower : (10 : ℕ) ≤ 10 ^ s := by
  calc
    10 = 10 ^ 1 := Eq.symm (pow_one 10)
    _ ≤ 10 ^ s := Nat.pow_le_pow_right (by norm_num) hs`,
        'have gap : 0 < 10 ^ s - 1 := by omega',
        'have dPos : 0 < D := Nat.mul_pos (pow_pos (by norm_num) r) gap',
        'have nNe : (n : ℚ) ≠ 0 := by exact_mod_cast hn',
        "have dNe : (D : ℚ) ≠ 0 := by exact_mod_cast dPos.ne'",
        'have crossRat : (m : ℚ) * (D : ℚ) = (N : ℚ) * (n : ℚ) := (div_eq_div_iff nNe dNe).mp h',
        'have cross : m * D = N * n := by exact_mod_cast crossRat',
        `have tenPower (k : ℕ) (hk : 1 ≤ k) : (10 : ℕ) ∣ 10 ^ k :=
  dvd_pow_self 10 (Nat.one_le_iff_ne_zero.mp hk)`,
        'have tenD : 10 ∣ D := dvd_mul_of_dvd_left (tenPower r hr) _',
        `have tenProduct : 10 ∣ N * n := by
  rw [← cross]
  exact dvd_mul_of_dvd_right tenD m`,
        'by_cases hn2 : 2 ∣ n',
        '· exact Or.inl hn2',
        'by_cases hn5 : 5 ∣ n',
        '· exact Or.inr hn5',
        'exfalso',
        'have pTwo : (2 : ℕ) ∣ 10 := by decide',
        'have pFive : (5 : ℕ) ∣ 10 := by decide',
        'have twoN : 2 ∣ N := (Nat.prime_two.dvd_mul.mp (dvd_trans pTwo tenProduct)).resolve_right hn2',
        'have fiveN : 5 ∣ N := (Nat.prime_five.dvd_mul.mp (dvd_trans pFive tenProduct)).resolve_right hn5',
        'have coprime : Nat.Coprime 2 5 := by decide',
        'have tenN : 10 ∣ N := coprime.mul_dvd_of_dvd_of_dvd twoN fiveN',
        `have shifted : N + a = a * 10 ^ s + b := by
  have before : 10 ^ s - 1 + 1 = 10 ^ s := Nat.sub_add_cancel (le_trans (by decide) largePower)
  calc
    N + a = a * (10 ^ s - 1 + 1) + b := by
      dsimp [N]
      ring
    _ = _ := by rw [before]`,
        'have tenShifted : 10 ∣ a * 10 ^ s := dvd_mul_of_dvd_right (tenPower s hs) a',
        `have fromA : (N + a) % 10 = a % 10 := by
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd tenN, Nat.zero_add, Nat.mod_mod]`,
        `have fromB : (N + a) % 10 = b % 10 := by
  rw [shifted, Nat.add_mod, Nat.mod_eq_zero_of_dvd tenShifted, Nat.zero_add, Nat.mod_mod]`,
        'exact hab (Eq.trans (Eq.symm fromA) fromB)',
      ],
    },
    {
      level: 2,
      title: 'USA 1988, Problem 3: A set avoiding every prediction',
      upstream: 'Usa1988P3.usa1988_p3',
      hint: /adjoin its predicted number/,
      tactics: [
        'by_contra! missing',
        'let ground := Finset.Icc 1 20',
        'let small := ground.powersetCard 9',
        'let large := ground.powersetCard 10',
        'let extend (X : Finset ℕ) := insert (f X) X',
        `have covered : large ⊆ small.image extend := by
  intro Y hY
  have setup : Y ⊆ ground ∧ Y.card = 10 := Finset.mem_powersetCard.mp hY
  obtain ⟨k, hk, prediction⟩ := missing Y setup.1 setup.2
  have reduced : (Y.erase k).card = 9 := by
    rw [Finset.card_erase_of_mem hk, setup.2]
  have member : Y.erase k ∈ small :=
    Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset k Y).trans setup.1, reduced⟩
  apply Finset.mem_image.mpr
  refine ⟨Y.erase k, member, ?_⟩
  dsimp [extend]
  rw [prediction, Finset.insert_erase hk]`,
        `have count : large.card ≤ small.card :=
  le_trans (Finset.card_le_card covered) Finset.card_image_le`,
        `have largeCount : large.card = Nat.choose 20 10 := by
  dsimp [large, ground]
  rw [Finset.card_powersetCard, Nat.card_Icc]`,
        `have smallCount : small.card = Nat.choose 20 9 := by
  dsimp [small, ground]
  rw [Finset.card_powersetCard, Nat.card_Icc]`,
        'rw [largeCount, smallCount] at count',
        'have impossible : ¬ Nat.choose 20 10 ≤ Nat.choose 20 9 := by decide',
        'exact impossible count',
      ],
    },
  ],
  UsaOlympiadArguments: [
    {
      level: 1,
      title: 'USA 1989, Problem 2: Six games with twelve players',
      upstream: 'Usa1989P2.usa1989_p2',
      hint: /mark one incident edge/,
      tactics: [
        `have incident (v : Fin 20) : (G.incidenceFinset v).Nonempty := by
  rw [← Finset.card_pos, SimpleGraph.card_incidenceFinset_eq_degree]
  exact hdeg v`,
        'let marked (v : Fin 20) : Sym2 (Fin 20) := (incident v).choose',
        'let discarded := Finset.univ.biUnion (fun v => (G.incidenceFinset v).erase (marked v))',
        'have hmarked (v : Fin 20) : marked v ∈ G.incidenceFinset v := (incident v).choose_spec',
        `have hsub : discarded ⊆ G.edgeFinset := by
  intro e he
  obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp he
  exact G.incidenceFinset_subset v (Finset.mem_erase.mp hv).2`,
        `have hcount : discarded.card ≤ ∑ v : Fin 20, (G.degree v - 1) := by
  calc
    discarded.card ≤ ∑ v : Fin 20, ((G.incidenceFinset v).erase (marked v)).card :=
      Finset.card_biUnion_le
    _ = ∑ v : Fin 20, (G.degree v - 1) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.card_erase_of_mem (hmarked v), SimpleGraph.card_incidenceFinset_eq_degree]`,
        `have hsum : (∑ v : Fin 20, (G.degree v - 1)) + 20 = 28 := by
  have hc : (20 : ℕ) = ∑ _v : Fin 20, (1 : ℕ) := by simp
  calc
    _ = ∑ v : Fin 20, ((G.degree v - 1) + 1) := by
      rw [Finset.sum_add_distrib]
      exact congrArg (fun k : ℕ => (∑ v : Fin 20, (G.degree v - 1)) + k) hc
    _ = ∑ v : Fin 20, G.degree v := by
      apply Finset.sum_congr rfl
      intro v _
      exact Nat.sub_add_cancel (hdeg v)
    _ = 28 := by
      rw [SimpleGraph.sum_degrees_eq_twice_card_edges, hcard] <;> decide`,
        'let remaining := G.edgeFinset \\ discarded',
        `have hremain : 6 ≤ remaining.card := by
  change 6 ≤ (G.edgeFinset \\ discarded).card
  rw [Finset.card_sdiff_of_subset hsub, hcard]
  omega`,
        'obtain ⟨s, hs, hsc⟩ := Finset.exists_subset_card_eq hremain',
        'have hsE : s ⊆ G.edgeFinset := hs.trans Finset.sdiff_subset',
        `have onlyMarked (e : Sym2 (Fin 20)) (he : e ∈ s) (v : Fin 20)
    (hv : v ∈ e.toFinset) : e = marked v := by
  obtain ⟨heE, heD⟩ := Finset.mem_sdiff.mp (hs he)
  by_contra heM
  have hv' := Sym2.mem_toFinset.mp hv
  have heI : e ∈ G.incidenceFinset v :=
    SimpleGraph.mem_incidenceFinset.mpr ⟨SimpleGraph.mem_edgeFinset.mp heE, hv'⟩
  exact heD (Finset.mem_biUnion.mpr
    ⟨v, Finset.mem_univ v, Finset.mem_erase.mpr ⟨heM, heI⟩⟩)`,
        `have hpair : (s : Set (Sym2 (Fin 20))).PairwiseDisjoint Sym2.toFinset := by
  intro e he f hf hef
  apply Finset.disjoint_left.mpr
  intro v hve hvf
  exact hef (Eq.trans (onlyMarked e (Finset.mem_coe.mp he) v hve)
    (Eq.symm (onlyMarked f (Finset.mem_coe.mp hf) v hvf)))`,
        'refine ⟨s, hsE, hsc, ?_⟩',
        'rw [Finset.card_biUnion hpair]',
        `calc
  _ = ∑ _e ∈ s, (2 : ℕ) := by
    apply Finset.sum_congr rfl
    intro e he
    exact Sym2.card_toFinset_of_not_isDiag e (SimpleGraph.not_isDiag_of_mem_edgeFinset (hsE he))
  _ = 12 := by simp [hsc]`,
      ],
    },
    {
      level: 2,
      title: 'USA 1989, Problem 3: A root near the imaginary axis',
      upstream: 'Usa1989P3.usa1989_p3',
      hint: /Pair the evaluation/,
      tactics: [
        'have hsplit : P.Splits := Complex.isAlgClosed.splits P',
        'have hnonzero : P ≠ 0 := hmonic.ne_zero',
        `have evalConj (z : ℂ) :
    (starRingEnd ℂ) (P.eval z) = P.eval ((starRingEnd ℂ) z) := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul, map_pow]
  have hk : (starRingEnd ℂ) (P.coeff k) = P.coeff k :=
    Complex.conj_eq_iff_im.mpr (hreal k)
  rw [hk]`,
        `have heval : P.eval (-Complex.I) = star (P.eval Complex.I) := by
  simpa [Complex.star_def, Complex.conj_I] using Eq.symm (evalConj Complex.I)`,
        `have product (z : ℂ) :
    (P.roots.map (fun r => Complex.normSq (z - r))).prod = Complex.normSq (P.eval z) := by
  rw [hsplit.eval_eq_prod_roots_of_monic hmonic, map_multiset_prod, Multiset.map_map] <;> rfl`,
        `have distance (r : ℂ) :
    Complex.normSq (Complex.I - r) * Complex.normSq (-Complex.I - r) =
      (r.re ^ 2 + r.im ^ 2 + 1) ^ 2 - 4 * r.im ^ 2 := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im]
  ring`,
        `have hproduct :
    (P.roots.map (fun r => Complex.normSq (Complex.I - r) * Complex.normSq (-Complex.I - r))).prod =
      Complex.normSq (P.eval Complex.I) ^ 2 := by
  rw [Multiset.prod_map_mul, product Complex.I, product (-Complex.I), heval,
    Complex.star_def, Complex.normSq_conj, pow_two]`,
        `have hsmall : Complex.normSq (P.eval Complex.I) < 1 := by
  rw [Complex.normSq_eq_norm_sq]
  have hn := norm_nonneg (P.eval Complex.I)
  have hp := mul_pos (sub_pos.mpr hP) (by linarith : 0 < 1 + ‖P.eval Complex.I‖)
  nlinarith only [hp]`,
        'by_contra hnone',
        `have factors (r : ℂ) (hr : r ∈ P.roots) :
    1 ≤ Complex.normSq (Complex.I - r) * Complex.normSq (-Complex.I - r) := by
  have hz : P.eval r = 0 := (Polynomial.mem_roots hnonzero).mp hr
  have hz' : P.eval ((r.re : ℂ) + (r.im : ℂ) * Complex.I) = 0 := by
    rwa [Complex.re_add_im]
  have hge : 4 * r.im ^ 2 + 1 ≤ (r.re ^ 2 + r.im ^ 2 + 1) ^ 2 := by
    apply le_of_not_gt
    intro hlt
    exact hnone ⟨r.re, r.im, hz', hlt⟩
  rw [distance]
  linarith only [hge]`,
        'have hn := Multiset.one_le_prod_map factors',
        'rw [hproduct] at hn',
        'have hnorm : 0 ≤ Complex.normSq (P.eval Complex.I) := Complex.normSq_nonneg _',
        'have hp := mul_pos (sub_pos.mpr hsmall) (by linarith : 0 < 1 + Complex.normSq (P.eval Complex.I))',
        'nlinarith only [hp, hn]',
      ],
    },
  ],
  UsaOlympiadMethods: [
    {
      level: 1,
      title: 'USA 1990, Problem 3: Two coprime circles',
      upstream: 'Usa1990P3.usa1990_p3',
      hint: /closing each block/,
      tactics: [
        `have block (k s : ℕ) (hk : 0 < k) (offset : Fin k → ℕ)
    (hinj : Function.Injective offset) (hrange : ∀ i, offset i < k) :
    Function.Injective (fun i => s + offset i) ∧
      Finset.univ.image (fun i => s + offset i) = Finset.Icc s (s + (k - 1)) := by
  have inj : Function.Injective (fun i => s + offset i) := by
    intro i j h
    exact hinj (Nat.add_left_cancel h)
  refine ⟨inj, ?_⟩
  have hs : Finset.univ.image (fun i => s + offset i) ⊆ Finset.Icc s (s + (k - 1)) := by
    intro y hy
    obtain ⟨i, _, heq⟩ := Finset.mem_image.mp hy
    have hi := hrange i
    rw [← heq]
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hc : (Finset.univ.image (fun i => s + offset i)).card = k := by
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
  have hr : (Finset.Icc s (s + (k - 1))).card = k := by
    rw [Nat.card_Icc]
    omega
  exact Finset.eq_of_subset_of_card_le hs (by omega)`,
        `have primeGap (p x : ℕ) (hp : p.Prime) (h : ¬ p ∣ x) :
    Nat.Coprime x (x + p) := by
  rw [Nat.coprime_self_add_right, Nat.coprime_comm]
  exact (Nat.Prime.coprime_iff_not_dvd hp).mpr h`,
        `have translatedGap (p s x y : ℕ) (e : y = x + p) (hp : p.Prime) (h : ¬ p ∣ s + x) :
    Nat.Coprime (s + x) (s + y) := by
  rw [e, ← Nat.add_assoc]
  exact primeGap p (s + x) hp h`,
        `have close (s x y : ℕ) (h : y = x + 1 ∨ x = y + 1) :
    Nat.Coprime (s + x) (s + y) := by
  obtain hx | hy := h
  · rw [hx, ← Nat.add_assoc, Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  · apply Nat.Coprime.symm
    rw [hy, ← Nat.add_assoc, Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _`,
        'have prime13 : Nat.Prime 13 := by norm_num',
        'have prime17 : Nat.Prime 17 := by norm_num',
        `have circle14 (s : ℕ) (hs : ¬ 13 ∣ s) :
    ∃ a : Fin 14 → ℕ, Function.Injective a ∧
      Finset.univ.image a = Finset.Icc s (s + 13) ∧ usaCoprimeCircle a := by
  have shift (i : Fin 14) :
      (i + 1).val = i.val + 1 ∨ ((i + 1).val = 0 ∧ i.val = 13) :=
    (by decide : ∀ i : Fin 14,
      (i + 1).val = i.val + 1 ∨ ((i + 1).val = 0 ∧ i.val = 13)) i
  obtain ⟨hinj, hmem⟩ := block 14 s (by decide) Fin.val
    (fun _ _ h => Fin.ext h) (fun i => i.isLt)
  refine ⟨fun i => s + i.val, hinj, hmem, ?_⟩
  intro i
  change Nat.Coprime (s + i.val) (s + (i + 1).val)
  obtain hi | ⟨h₀, h₁₃⟩ := shift i
  · exact close s _ _ (Or.inl hi)
  · rw [h₀, h₁₃, Nat.add_zero]
    exact Nat.Coprime.symm (primeGap 13 s prime13 hs)`,
        `let front (i : Fin 19) : ℕ :=
  if i.val = 0 then 1 else if i.val = 1 then 0 else i.val`,
        `let back (i : Fin 19) : ℕ :=
  if i.val = 17 then 18 else if i.val = 18 then 17 else i.val`,
        `have frontInject : Function.Injective front := by
  dsimp only [front]
  decide`,
        `have backInject : Function.Injective back := by
  dsimp only [back]
  decide`,
        `have frontRange : ∀ i, front i < 19 := by
  dsimp only [front]
  decide`,
        `have backRange : ∀ i, back i < 19 := by
  dsimp only [back]
  decide`,
        `have frontEdges : ∀ i : Fin 19,
    (front (i + 1) = front i + 1 ∨ front i = front (i + 1) + 1) ∨
      (front i = 0 ∧ front (i + 1) = 2) ∨
      (front i = 18 ∧ front (i + 1) = 1) := by
  dsimp only [front]
  decide`,
        `have backEdges : ∀ i : Fin 19,
    (back (i + 1) = back i + 1 ∨ back i = back (i + 1) + 1) ∨
      (back i = 16 ∧ back (i + 1) = 18) ∨
      (back i = 17 ∧ back (i + 1) = 0) := by
  dsimp only [back]
  decide`,
        `have circle19 (s : ℕ) (hs : Odd s) :
    ∃ b : Fin 19 → ℕ, Function.Injective b ∧
      Finset.univ.image b = Finset.Icc s (s + 18) ∧ usaCoprimeCircle b := by
  have oddShift (c : ℕ) (hc : c % 2 = 0) : ¬ 2 ∣ s + c := by
    intro hd
    have hmod := Nat.mod_eq_zero_of_dvd hd
    obtain ⟨k, hk⟩ := hs
    omega
  by_cases h17 : s % 17 = 16
  · obtain ⟨hi, hmem⟩ := block 19 s (by decide) back backInject backRange
    refine ⟨fun i => s + back i, hi, hmem, ?_⟩
    intro i
    change Nat.Coprime (s + back i) (s + back (i + 1))
    obtain he | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := backEdges i
    · exact close s _ _ he
    · rw [h₁, h₂]
      exact translatedGap 2 s 16 18 rfl Nat.prime_two (oddShift 16 (by decide))
    · rw [h₁, h₂, Nat.add_zero]
      have hp : ¬ 17 ∣ s := by
        intro hd
        have hmod := Nat.mod_eq_zero_of_dvd hd
        omega
      exact Nat.Coprime.symm (primeGap 17 s prime17 hp)
  · obtain ⟨hi, hmem⟩ := block 19 s (by decide) front frontInject frontRange
    refine ⟨fun i => s + front i, hi, hmem, ?_⟩
    intro i
    change Nat.Coprime (s + front i) (s + front (i + 1))
    obtain he | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := frontEdges i
    · exact close s _ _ he
    · rw [h₁, h₂]
      exact translatedGap 2 s 0 2 rfl Nat.prime_two (oddShift 0 (by decide))
    · rw [h₁, h₂]
      have hp : ¬ 17 ∣ s + 1 := by
        intro hd
        have hmod := Nat.mod_eq_zero_of_dvd hd
        omega
      exact Nat.Coprime.symm (translatedGap 17 s 1 18 rfl prime17 hp)`,
        `have partition (s k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    Disjoint (Finset.Icc s (s + (k - 1))) (Finset.Icc (s + k) (s + k + (l - 1))) ∧
      Finset.Icc s (s + (k - 1)) ∪ Finset.Icc (s + k) (s + k + (l - 1)) =
        Finset.Icc s (s + (k + l - 1)) := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro z hz₁ hz₂
    have h₁ := Finset.mem_Icc.mp hz₁
    have h₂ := Finset.mem_Icc.mp hz₂
    omega
  · ext z
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega`,
        'by_cases hn13 : 13 ∣ n',
        `· have hshift : ¬ 13 ∣ n + 19 := by
    intro hd
    have h₁ := Nat.mod_eq_zero_of_dvd hn13
    have h₂ := Nat.mod_eq_zero_of_dvd hd
    omega
  obtain ⟨a, ia, ra, ca⟩ := circle14 (n + 19) hshift
  obtain ⟨b, ib, rb, cb⟩ := circle19 n hn
  have ranges := partition n 19 14 (by decide) (by decide)
  refine ⟨a, b, ia, ib, ?_, ?_, ca, cb⟩
  · rw [ra, rb]
    exact Disjoint.symm ranges.1
  · rw [ra, rb, Finset.union_comm]
    exact ranges.2`,
        `· have hodd : Odd (n + 14) := by
    obtain ⟨k, hk⟩ := hn
    exact ⟨k + 7, by omega⟩
  obtain ⟨a, ia, ra, ca⟩ := circle14 n hn13
  obtain ⟨b, ib, rb, cb⟩ := circle19 (n + 14) hodd
  have ranges := partition n 14 19 (by decide) (by decide)
  refine ⟨a, b, ia, ib, ?_, ?_, ca, cb⟩
  · rw [ra, rb]
    exact ranges.1
  · rw [ra, rb]
    exact ranges.2`,
      ],
    },
  ],
  OlympiadConstructions: [
    {
      level: 1,
      title: 'USA 1991, Problem 2: The sum of subset ratios',
      upstream: 'Usa1991P2.usa1991_p2',
      hint: /contain the largest element/,
      tactics: [
        `let value (S : Finset ℕ) := (∑ i ∈ S, (i : ℚ)) / (∏ i ∈ S, (i : ℚ))
let harmonic (k : ℕ) := ∑ i ∈ Finset.Icc 1 k, (1 : ℚ) / i
have interval (k : ℕ) : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
  ext i
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega
have outside (k : ℕ) : k + 1 ∉ Finset.Icc 1 k := by
  intro hk
  have hl := (Finset.mem_Icc.mp hk).2
  omega
have telescope (k : ℕ) :
    ∏ i ∈ Finset.Icc 1 k, (1 + (i : ℚ)⁻¹) = (k : ℚ) + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : (k : ℚ) + 1 ≠ 0 := by positivity
    rw [interval k, Finset.prod_insert (outside k), ih]
    simp only [Nat.cast_add, Nat.cast_succ, Nat.cast_one]
    field_simp [hk] <;> ring
have reciprocals (k : ℕ) :
    (∑ T ∈ (Finset.Icc 1 k).powerset, (∏ i ∈ T, (i : ℚ))⁻¹) = (k : ℚ) + 1 := by
  calc
    _ = ∑ T ∈ (Finset.Icc 1 k).powerset, ∏ i ∈ T, (i : ℚ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro T _
      rw [Finset.prod_inv_distrib]
    _ = (k : ℚ) + 1 := by rw [← Finset.prod_one_add, telescope]
have inserted (k : ℕ) (T : Finset ℕ) (hT : T ⊆ Finset.Icc 1 k) :
    value (insert (k + 1) T) = ((k : ℚ) + 1)⁻¹ * value T + (∏ i ∈ T, (i : ℚ))⁻¹ := by
  have hOut : k + 1 ∉ T := fun h => outside k (hT h)
  have hp : 0 < ∏ i ∈ T, (i : ℚ) := by
    apply Finset.prod_pos
    intro i hi
    have hiPos : 0 < i := (Finset.mem_Icc.mp (hT hi)).1
    exact_mod_cast hiPos
  have hden := ne_of_gt hp
  have hk : (k : ℚ) + 1 ≠ 0 := by positivity
  dsimp [value]
  rw [Finset.sum_insert hOut, Finset.prod_insert hOut]
  simp only [Nat.cast_add, Nat.cast_one]
  field_simp [hden, hk] <;> ring`,
        `have step (k : ℕ) :
    (∑ S ∈ (Finset.Icc 1 (k + 1)).powerset, value S) =
      (∑ S ∈ (Finset.Icc 1 k).powerset, value S) +
        (((k : ℚ) + 1)⁻¹ * (∑ S ∈ (Finset.Icc 1 k).powerset, value S) + ((k : ℚ) + 1)) := by
  have hfun : ∀ T ∈ (Finset.Icc 1 k).powerset,
      value (insert (k + 1) T) = ((k : ℚ) + 1)⁻¹ * value T + (∏ i ∈ T, (i : ℚ))⁻¹ := by
    intro T hT
    exact inserted k T (Finset.mem_powerset.mp hT)
  rw [interval k, Finset.sum_powerset_insert (outside k), Finset.sum_congr rfl hfun,
    Finset.sum_add_distrib, ← Finset.mul_sum, reciprocals]
have harmonicStep (k : ℕ) : harmonic (k + 1) = harmonic k + 1 / ((k : ℚ) + 1) := by
  dsimp [harmonic]
  rw [interval k, Finset.sum_insert (outside k)]
  simp only [Nat.cast_add, Nat.cast_one]
  ring
have full (k : ℕ) :
    (∑ S ∈ (Finset.Icc 1 k).powerset, value S) =
      (k : ℚ)^2 + 2 * k - ((k : ℚ) + 1) * harmonic k := by
  induction k with
  | zero => simp [value, harmonic]
  | succ k ih =>
    have hk : (k : ℚ) + 1 ≠ 0 := by positivity
    rw [step k, ih, harmonicStep k]
    simp only [Nat.cast_succ, Nat.cast_add, Nat.cast_one]
    field_simp [hk] <;> ring
change (∑ S ∈ (Finset.Icc 1 n).powerset.erase ∅, value S) =
  (n : ℚ)^2 + 2 * n - ((n : ℚ) + 1) * harmonic n
have hErase : (∑ S ∈ (Finset.Icc 1 n).powerset.erase ∅, value S) =
    ∑ S ∈ (Finset.Icc 1 n).powerset, value S := by
  refine Finset.sum_erase _ ?_
  simp [value]
rw [hErase]`,
        'exact full n',
      ],
    },
    {
      level: 2,
      title: 'USA 1991, Problem 3: Stable residues of a power tower',
      upstream: 'Usa1991P3.usa1991_p3',
      hint: /Induct on the modulus/,
      tactics: [
        `have next (j : ℕ) : tower (j + 1) = 2 ^ tower j := rfl
have growing : Monotone tower := by
  apply monotone_nat_of_le_succ
  intro j
  rw [next]
  have hstep : tower j < 2 ^ tower j := Nat.lt_two_pow_self
  exact le_of_lt hstep
have lower (j : ℕ) : j + 2 ≤ tower j := by
  induction j with
  | zero =>
    change 2 ≤ 2
    exact le_rfl
  | succ j ih =>
    have hsmall : j + 3 ≤ 2 ^ (j + 2) := by
      have hpow : j + 2 < 2 ^ (j + 2) := Nat.lt_two_pow_self
      omega
    have hlarge := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ih
    rw [next]
    exact le_trans hsmall hlarge`,
        `have twoPart (a j : ℕ) (ha : 1 ≤ a) (hj : a ≤ j) : 2 ^ a ∣ tower j := by
  have hj0 : j ≠ 0 := by omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have hkl := lower k
  have hak : a ≤ tower k := by omega
  change 2 ^ a ∣ tower (k + 1)
  rw [next]
  exact Nat.pow_dvd_pow 2 hak`,
        `induction m using Nat.strong_induction_on with
| ind m smaller =>
  by_cases h1 : m = 1
  · subst m
    exact ⟨0, fun n _ => by simp only [Nat.ModEq, Nat.mod_one]⟩
  · have hgt : 1 < m := by omega
    by_cases heven : Even m
    · obtain ⟨a, b, hb, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := m) (by omega)
      have ha : 1 ≤ a := by
        by_contra hnot
        have ha0 : a = 0 := by omega
        rw [ha0, pow_zero, one_mul] at heven
        exact (Nat.not_even_iff_odd.mpr hb) heven
      have hbpos : 1 ≤ b := by
        obtain ⟨i, hi⟩ := hb
        omega
      have hpower : 2 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
      have hless : b < 2 ^ a * b := by
        have hmul := Nat.mul_lt_mul_of_pos_right (by omega : 1 < 2 ^ a) (by omega : 0 < b)
        simpa only [one_mul] using hmul
      obtain ⟨N, stable⟩ := smaller b hless hbpos
      have hcop : Nat.Coprime (2 ^ a) b := (Nat.coprime_two_left.mpr hb).pow_left a
      refine ⟨max N a, ?_⟩
      intro n hn
      have hla : a ≤ max N a := le_max_right N a
      have hlN : N ≤ max N a := le_max_left N a
      have ht : Nat.ModEq (2 ^ a) (tower (max N a)) 0 :=
        Nat.modEq_zero_iff_dvd.mpr (twoPart a _ ha hla)
      have hn2 : Nat.ModEq (2 ^ a) (tower n) 0 :=
        Nat.modEq_zero_iff_dvd.mpr (twoPart a n ha (le_trans hla hn))
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
        ⟨Nat.ModEq.trans hn2 (Nat.ModEq.symm ht),
          Nat.ModEq.trans (stable n (le_trans hlN hn)) (Nat.ModEq.symm (stable _ hlN))⟩
    · have hodd := Nat.not_even_iff_odd.mp heven
      have hphi : 1 ≤ Nat.totient m := Nat.totient_pos.mpr (by omega)
      obtain ⟨N, stable⟩ := smaller (Nat.totient m) (Nat.totient_lt m hgt) hphi
      have period : Nat.ModEq m (2 ^ Nat.totient m) 1 :=
        Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr hodd)
      refine ⟨N + 1, ?_⟩
      intro n hn
      have hn0 : n ≠ 0 := by omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      have hk : N ≤ k := by omega
      have hle : tower N ≤ tower k := growing hk
      obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp (Nat.ModEq.symm (stable k hk))
      have heq : tower k = tower N + Nat.totient m * t := by omega
      change Nat.ModEq m (tower (k + 1)) (tower (N + 1))
      rw [next k, next N, heq, pow_add, pow_mul]
      have hmul := (period.pow t).mul_left (2 ^ tower N)
      simpa only [one_pow, mul_one] using hmul`,
      ],
    },
    {
      level: 3,
      title: 'USA 1991, Problem 4: Powers at a weighted mean',
      upstream: 'Usa1991P4.usa1991_p4',
      hint: /line tangent at its own integer base/,
      tactics: [
        'have hmR : 0 < (m : ℝ) := by exact_mod_cast hm',
        'have hnR : 0 < (n : ℝ) := by exact_mod_cast hn',
        `have ha0 : 0 ≤ a := by
  rw [ha]
  positivity`,
        `have bernoulli (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    1 + (k : ℝ) * (x - 1) ≤ x ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hg := mul_le_mul_of_nonneg_right ih hx
    have hs := mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (sq_nonneg (x - 1))
    rw [pow_succ, Nat.cast_succ]
    nlinarith only [hg, hs]`,
        `have support (k : ℕ) (hk : 0 < k) :
    (k : ℝ)^k + (k : ℝ)^k * (a - k) ≤ a ^ k := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkR
  have hratio : 0 ≤ a / (k : ℝ) := div_nonneg ha0 (le_of_lt hkR)
  have hscale := mul_le_mul_of_nonneg_right (bernoulli (a / (k : ℝ)) hratio k)
    (by positivity : 0 ≤ (k : ℝ)^k)
  have hleft : (1 + (k : ℝ) * (a / (k : ℝ) - 1)) * (k : ℝ)^k =
      (k : ℝ)^k + (k : ℝ)^k * (a - k) := by
    field_simp [hkne] <;> ring
  have hright : (a / (k : ℝ))^k * (k : ℝ)^k = a^k := by
    rw [← mul_pow, div_mul_cancel₀ _ hkne]
  rw [hleft, hright] at hscale
  exact hscale`,
        `have hbalance : a * ((m : ℝ)^m + (n : ℝ)^n) =
    (m : ℝ)^(m + 1) + (n : ℝ)^(n + 1) := by
  have hden : (m : ℝ)^m + (n : ℝ)^n ≠ 0 := by positivity
  rw [ha, div_mul_cancel₀ _ hden]`,
        'rw [pow_succ, pow_succ] at hbalance',
        'nlinarith only [support m hm, support n hn, hbalance]',
      ],
    },
  ],
  OlympiadSequences: [
    {
      level: 1,
      title: 'USA 1992, Problem 2: A telescoping trigonometric sum',
      upstream: 'Usa1992P2.usa1992_p2',
      hint: /sine of one degree/,
      tactics: [
        'let a : ℝ := π / 180',
        'let angle (x : ℝ) := x * π / 180',
        'let ratio (x : ℝ) := Real.sin x / Real.cos x',
        `have hsin : 0 < Real.sin a := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · dsimp [a]
    linarith only [Real.pi_pos]
  · dsimp [a]
    linarith only [Real.pi_pos]`,
        `have cosPositive (x : ℝ) (hx : 0 ≤ x) (hx' : x < 90) :
    0 < Real.cos (angle x) := by
  apply Real.cos_pos_of_mem_Ioo
  dsimp [angle]
  constructor
  · have hp := mul_nonneg hx (le_of_lt Real.pi_pos)
    linarith only [hp, Real.pi_pos]
  · have hp := mul_lt_mul_of_pos_right hx' Real.pi_pos
    linarith only [hp]`,
        `have term (i : ℕ) (hi : i ∈ Finset.range 89) :
    Real.sin a * (1 / Real.cos (angle (i : ℝ)) / Real.cos (angle ((i : ℝ) + 1))) =
      ratio (angle ((i + 1 : ℕ) : ℝ)) - ratio (angle (i : ℝ)) := by
  have hiBound : (i : ℝ) < 89 := by exact_mod_cast Finset.mem_range.mp hi
  have hic0 : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
  have hci := ne_of_gt (cosPositive (i : ℝ) hic0 (by linarith only [hiBound]))
  have hci' := ne_of_gt (cosPositive ((i : ℝ) + 1) (by linarith only [hic0])
    (by linarith only [hiBound]))
  have hAngle : angle ((i : ℝ) + 1) - angle (i : ℝ) = a := by dsimp [angle, a]; ring
  have hdiff := Real.sin_sub (angle ((i : ℝ) + 1)) (angle (i : ℝ))
  rw [hAngle] at hdiff
  rw [hdiff]
  dsimp [ratio]
  simp only [Nat.cast_add, Nat.cast_one]
  field_simp [hci, hci'] <;> ring`,
        `have hsum :
    Real.sin a * (∑ i ∈ Finset.range 89, 1 / Real.cos (angle (i : ℝ)) /
      Real.cos (angle ((i : ℝ) + 1))) = ratio (angle 89) - ratio (angle 0) := by
  rw [Finset.mul_sum]
  calc
    _ = ∑ i ∈ Finset.range 89, (ratio (angle ((i + 1 : ℕ) : ℝ)) - ratio (angle (i : ℝ))) :=
      Finset.sum_congr rfl term
    _ = ratio (angle 89) - ratio (angle 0) :=
      Finset.sum_range_sub (fun i : ℕ => ratio (angle (i : ℝ))) 89`,
        'have hzero : ratio (angle 0) = 0 := by simp [ratio, angle]',
        'have hlast : angle 89 = π / 2 - a := by dsimp [angle, a]; ring',
        `have hratio : ratio (angle 89) = Real.cos a / Real.sin a := by
  dsimp [ratio]
  rw [hlast, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]`,
        `change (∑ i ∈ Finset.range 89, 1 / Real.cos (angle (i : ℝ)) /
  Real.cos (angle ((i : ℝ) + 1))) = Real.cos a / Real.sin a ^ 2`,
        'have hne := ne_of_gt hsin',
        "apply (mul_right_inj' hne).mp",
        'rw [hsum, hratio, hzero, sub_zero]',
        'field_simp [hne] <;> ring',
      ],
    },
    {
      level: 2,
      title: 'USA 1992, Problem 5: Merging polynomial evaluations',
      upstream: 'Usa1992P5.usa1992_p5',
      hint: /subtracting their midpoint/,
      tactics: [
        `have foldEval (zs : List ℂ) (R : Polynomial ℂ) (z : ℂ) :
    (zs.foldl (fun P w => P ^ 2 - C w) R).eval z =
      zs.foldl (fun u w => u ^ 2 - w) (R.eval z) := by
  induction zs generalizing R with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.foldl_cons, ih, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C]
have firstStep (c z : ℂ) (zs : List ℂ) (hzs : zs ≠ []) :
    (sequencePolynomial (c :: zs)).eval z = (sequencePolynomial zs).eval ((z - c) ^ 2) := by
  cases zs with
  | nil => exact (hzs rfl).elim
  | cons w ws =>
    simp only [sequencePolynomial, List.foldl_cons, foldEval, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
have vanish (k : ℕ) :
    ∀ S : Finset ℂ, S.Nonempty → S.card ≤ k →
      ∃ zs : List ℂ, zs.length = k ∧ ∀ w ∈ S, (sequencePolynomial zs).eval w = 0 := by
  induction k with
  | zero =>
    intro S hne hle
    have hp := Finset.card_pos.mpr hne
    omega
  | succ k ih =>
    intro S hne hle
    by_cases hk : k = 0
    · subst k
      obtain ⟨w, hw⟩ := hne
      refine ⟨[w], rfl, ?_⟩
      intro z hz
      have hz' := Finset.card_le_one.mp hle z hz w hw
      rw [hz']
      simp [sequencePolynomial]
    · have shrink : ∃ c : ℂ, (S.image (fun z => (z - c)^2)).card ≤ k := by
        by_cases hsmall : S.card ≤ k
        · exact ⟨0, le_trans Finset.card_image_le hsmall⟩
        · have htwo : 1 < S.card := by omega
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp htwo
          let c := (a + b) / 2
          have hopposite : a - c = -(b - c) := by dsimp [c]; ring
          have hmerge : (a - c)^2 = (b - c)^2 := by rw [hopposite, neg_sq]
          have hsub : S.image (fun z => (z - c)^2) ⊆
              (S.erase a).image (fun z => (z - c)^2) := by
            intro z hz
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
            by_cases hwa : w = a
            · subst w
              exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩, Eq.symm hmerge⟩
            · exact Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨hwa, hw⟩, rfl⟩
          refine ⟨c, ?_⟩
          calc
            _ ≤ ((S.erase a).image (fun z => (z - c)^2)).card := Finset.card_le_card hsub
            _ ≤ (S.erase a).card := Finset.card_image_le
            _ = S.card - 1 := Finset.card_erase_of_mem ha
            _ ≤ k := by omega
      obtain ⟨c, hc⟩ := shrink
      have hImage : (S.image (fun z => (z - c)^2)).Nonempty := hne.image _
      obtain ⟨zs, hlen, hzero⟩ := ih _ hImage hc
      have hzs : zs ≠ [] := by
        intro e
        rw [e, List.length_nil] at hlen
        omega
      refine ⟨c :: zs, by simp [hlen], ?_⟩
      intro w hw
      rw [firstStep c w zs hzs]
      exact hzero ((w - c)^2) (Finset.mem_image.mpr ⟨w, hw, rfl⟩)
have hq0 : q ≠ 0 := by
  intro e
  rw [e, Polynomial.natDegree_zero] at hq
  norm_num at hq
have hsplit : q.Splits := IsAlgClosed.splits q
have hc : q.roots.toFinset.card = 1992 := by
  rw [Multiset.toFinset_card_of_nodup hq', Polynomial.splits_iff_card_roots.mp hsplit, hq]
have hne : q.roots.toFinset.Nonempty := by
  apply Finset.card_pos.mp
  rw [hc]
  decide`,
        `obtain ⟨zs, hlen, hzero⟩ := vanish 1992 q.roots.toFinset hne (le_of_eq hc)
have hProduct : (∏ w ∈ q.roots.toFinset, (X - C w : Polynomial ℂ)) ∣ sequencePolynomial zs := by
  apply Finset.prod_dvd_of_coprime
  · intro a _ b _ hab
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))
  · intro a ha
    exact Polynomial.dvd_iff_isRoot.mpr (hzero a ha)
have hRepeated : (q.roots.map (fun w => X - C w)).prod ∣ sequencePolynomial zs := by
  rw [Finset.prod_multiset_map_count]
  convert hProduct using 1
  apply Finset.prod_congr rfl
  intro w hw
  have hwr : w ∈ q.roots := by simpa using hw
  rw [Multiset.count_eq_one_of_mem hq' hwr, pow_one]
refine ⟨zs, hlen, ?_⟩
rw [hsplit.eq_prod_roots]`,
        `exact (IsUnit.mul_left_dvd
  (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hq0)))).mpr
  hRepeated`,
      ],
    },
  ],
  OlympiadIdentities: [
    {
      level: 1,
      title: 'USA 1993, Problem 5: Comparing two running averages',
      upstream: 'Usa1993P5.usa1993_p5',
      hint: /move both indices inward/,
      tactics: [
        `have decreasing : Antitone (fun j => x (j + 1) / x j) := by
  apply antitone_nat_of_succ_le
  intro j
  change x (j + 2) / x (j + 1) ≤ x (j + 1) / x j
  apply (div_le_div_iff₀ (hx (j + 1)) (hx j)).mpr
  simpa only [pow_two, mul_comm] using h j
have inward (i j : ℕ) (hij : i ≤ j) : x i * x (j + 1) ≤ x (i + 1) * x j := by
  have hRatio : x (j + 1) / x j ≤ x (i + 1) / x i := decreasing hij
  have hCross := (div_le_div_iff₀ (hx j) (hx i)).mp hRatio
  simpa only [mul_comm] using hCross
have inner (i : ℕ) (hi : 2 * i ≤ n) : x 0 * x n ≤ x i * x (n - i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hleft : 2 * i ≤ n := by omega
    have hright : i ≤ n - (i + 1) := by omega
    have hindex : n - (i + 1) + 1 = n - i := by omega
    have hStep := inward i (n - (i + 1)) hright
    rw [hindex] at hStep
    exact le_trans (ih hleft) hStep
have amgm (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) : 2 * Real.sqrt (u * v) ≤ u + v := by
  rw [Real.sqrt_mul hu]
  nlinarith only [sq_nonneg (Real.sqrt u - Real.sqrt v), Real.sq_sqrt hu, Real.sq_sqrt hv]
let k := ∑ i ∈ Finset.range (n - 1), x (i + 1)
let d := Real.sqrt (x 0 * x n)
have pair (i : ℕ) (hi : i ≤ n) : 2 * d ≤ x i + x (n - i) := by
  have hprod : x 0 * x n ≤ x i * x (n - i) := by
    by_cases hh : 2 * i ≤ n
    · exact inner i hh
    · have hmirror : n - (n - i) = i := by omega
      have hp := inner (n - i) (by omega)
      rw [hmirror, mul_comm (x (n - i)) (x i)] at hp
      exact hp
  have hroot : d ≤ Real.sqrt (x i * x (n - i)) := Real.sqrt_le_sqrt hprod
  have hsum := amgm (x i) (x (n - i)) (le_of_lt (hx i)) (le_of_lt (hx (n - i)))
  linarith only [hroot, hsum]
have reflect :
    (∑ i ∈ Finset.range (n - 1), x (n - (i + 1))) = k := by
  dsimp [k]
  rw [← Finset.sum_range_reflect (fun i => x (i + 1)) (n - 1)]
  apply Finset.sum_congr rfl
  intro i hi
  have hbound := Finset.mem_range.mp hi
  have hidx : n - (i + 1) = n - 1 - 1 - i + 1 := by omega
  rw [hidx]
have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
have hnPos : 0 < (n : ℝ) := by linarith only [hnR]
have hMinus : 0 < (n : ℝ) - 1 := by linarith only [hnR]
have hPlus : 0 < (n : ℝ) + 1 := by linarith only [hnR]
have hnat : 1 ≤ n := by omega
have hCast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
  rw [Nat.cast_sub hnat, Nat.cast_one]
have pairSum :
    (∑ _i ∈ Finset.range (n - 1), (2 * d)) ≤
      ∑ i ∈ Finset.range (n - 1), (x (i + 1) + x (n - (i + 1))) := by
  apply Finset.sum_le_sum
  intro i hi
  have hbound := Finset.mem_range.mp hi
  exact pair (i + 1) (by omega)
have hConstant : (∑ _i ∈ Finset.range (n - 1), (2 * d)) =
    ((n : ℝ) - 1) * (2 * d) := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hCast]
rw [hConstant, Finset.sum_add_distrib, reflect] at pairSum
change ((n : ℝ) - 1) * (2 * d) ≤ k + k at pairSum
have hLow : ((n : ℝ) - 1) * d ≤ k := by nlinarith only [pairSum]`,
        `have hEnds : 2 * d ≤ x 0 + x n :=
  amgm (x 0) (x n) (le_of_lt (hx 0)) (le_of_lt (hx n))
have hHigh : ((n : ℝ) + 1) * d ≤ k + x 0 + x n := by nlinarith only [hLow, hEnds]
have hk0 : 0 ≤ k := Finset.sum_nonneg (fun i _ => le_of_lt (hx (i + 1)))
have hd0 : 0 ≤ d := Real.sqrt_nonneg _
have hd2 : d^2 = x 0 * x n := Real.sq_sqrt (mul_nonneg (le_of_lt (hx 0)) (le_of_lt (hx n)))
have hMultiply := mul_le_mul hLow hHigh (mul_nonneg (le_of_lt hPlus) hd0) hk0
have hRewrite : ((n : ℝ) - 1) * d * (((n : ℝ) + 1) * d) =
    ((n : ℝ)^2 - 1) * (x 0 * x n) := by
  rw [← hd2]
  ring
have hKey : ((n : ℝ)^2 - 1) * (x 0 * x n) ≤ k * (k + x 0 + x n) := by
  rwa [← hRewrite]
have hIndex : n - 1 + 1 = n := by omega
have hTail : (∑ i ∈ Finset.range n, x (i + 1)) = k + x n := by
  have ht := Finset.sum_range_succ (fun i => x (i + 1)) (n - 1)
  rw [hIndex] at ht
  exact ht
have hFull : (∑ i ∈ Finset.range (n + 1), x i) = x 0 + k + x n := by
  rw [Finset.sum_range_succ', hTail] <;> ring
have hPrev : (∑ i ∈ Finset.range (n - 1 + 1), x i) = x 0 + k := by
  rw [Finset.sum_range_succ'] <;> ring
rw [hFull, hTail, hPrev, hCast]
have hCancel : (n : ℝ) - 1 + 1 = (n : ℝ) := by ring
rw [hCancel]
change ((x 0 + k) / (n : ℝ)) * ((k + x n) / (n : ℝ)) ≤
  ((x 0 + k + x n) / ((n : ℝ) + 1)) * (k / ((n : ℝ) - 1))
rw [div_mul_div_comm, div_mul_div_comm,
  div_le_div_iff₀ (mul_pos hnPos hnPos) (mul_pos hPlus hMinus)]`,
        'nlinarith only [hKey]',
      ],
    },
  ],
  AcuteTriangles: [
    {
      level: 1,
      title: 'IMO 1970, Problem 6: Counting acute triangles',
      upstream: 'Imo1970P6.imo1970_p6',
      hint: /nonacute triangle among any four points/,
      tactics: [
        'classical',
        `let acute (s : Finset (Fin 100)) := ∃ a b c : Fin 100, s = {a, b, c} ∧
  ∃ t : Affine.Triangle ℝ AcuteTrianglePoint,
    ![P a, P b, P c] = t.points ∧ t.AcuteAngled`,
        `have nc (i j k : Fin 100) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ Collinear ℝ {P i, P j, P k} := hP i j k (by simp [hij, hik, hjk])`,
        `have dne (i j k : Fin 100) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : P i ≠ P j := by
  intro hsame
  have hc := nc i j k hij hik hjk
  rw [hsame, Set.insert_idem] at hc
  exact hc (collinear_pair ℝ (P j) (P k))`,
        `have positiveInner {u v : AcuteTrianglePoint} (hu : u ≠ 0) (hv : v ≠ 0)
    (ha : InnerProductGeometry.angle u v < π / 2) : 0 < ⟪u, v⟫ := by
  have hc := Real.cos_pos_of_mem_Ioo
    ⟨by linarith only [InnerProductGeometry.angle_nonneg u v, Real.pi_pos], ha⟩
  rw [InnerProductGeometry.cos_angle] at hc
  have hnorm := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
  exact (div_pos_iff_of_pos_right hnorm).mp hc`,
        `have tripleInner (i j k : Fin 100) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ha : acute {i, j, k}) : 0 < ⟪P j - P i, P k - P i⟫ := by
  obtain ⟨a, b, c, hs, t, ht, hat⟩ := ha
  have labels : ∀ z ∈ ({i, j, k} : Finset (Fin 100)), ∃ q : Fin 3, P z = t.points q := by
    intro z hz
    rw [hs] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    obtain rfl | rfl | rfl := hz
    · exact ⟨0, congrFun ht 0⟩
    · exact ⟨1, congrFun ht 1⟩
    · exact ⟨2, congrFun ht 2⟩
  obtain ⟨r, hr⟩ := labels i (by simp)
  obtain ⟨s, hsb⟩ := labels j (by simp)
  obtain ⟨u, hu⟩ := labels k (by simp)
  have dpij := dne i j k hij hik hjk
  have dpik := dne i k j hik hij (Ne.symm hjk)
  have dpjk := dne j k i hjk (Ne.symm hij) (Ne.symm hik)
  have hrs : r ≠ s := by
    intro h
    rw [h] at hr
    exact dpij (Eq.trans hr (Eq.symm hsb))
  have hru : r ≠ u := by
    intro h
    rw [h] at hr
    exact dpik (Eq.trans hr (Eq.symm hu))
  have hsu : s ≠ u := by
    intro h
    rw [h] at hsb
    exact dpjk (Eq.trans hsb (Eq.symm hu))
  have hangle := hat s r u (Ne.symm hrs) hsu hru
  rw [← hr, ← hsb, ← hu] at hangle
  exact positiveInner (sub_ne_zero.mpr (Ne.symm dpij))
    (sub_ne_zero.mpr (Ne.symm dpik)) hangle`,
        `have independentThree {X Y Z : AcuteTrianglePoint} {a b c : ℝ}
    (hcol : ¬ Collinear ℝ ({X, Y, Z} : Set AcuteTrianglePoint))
    (hs : a + b + c = 0) (hv : a • X + b • Y + c • Z = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hi := affineIndependent_iff_not_collinear_set.mpr hcol
  rw [affineIndependent_iff_of_fintype] at hi
  have hw : ∑ i, ![a, b, c] i = 0 := by
    rw [Fin.sum_univ_three]
    simpa using hs
  have he := hi ![a, b, c] hw (by
    rw [Finset.weightedVSub_eq_linear_combination _ hw, Fin.sum_univ_three]
    simpa using hv)
  exact ⟨he 0, he 1, he 2⟩`,
        `have four (X : Fin 4 → AcuteTrianglePoint)
    (hx : Function.Injective X)
    (noncol : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → ¬ Collinear ℝ {X i, X j, X k})
    (ac : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → 0 < ⟪X j - X i, X k - X i⟫) :
    False := by
  have interior (i j k l : Fin 4) (hi : i ≠ j) (hk : i ≠ k) (hl : i ≠ l)
      (hjk : j ≠ k) (hjl : j ≠ l) {p q r : ℝ}
      (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
      (hv : p • (X j - X i) + q • (X k - X i) + r • (X l - X i) = 0) : False := by
    have he := congrArg (fun v : AcuteTrianglePoint => ⟪X j - X i, v⟫) hv
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at he
    have hj := real_inner_self_pos.mpr (sub_ne_zero.mpr (fun h => hi (Eq.symm (hx h))))
    linarith only [he, mul_pos hp hj, mul_pos hq (ac i j k hi hk hjk),
      mul_pos hr (ac i j l hi hl hjl)]
  have pairs (i j k l : Fin 4)
      (hi : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
      {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
      (hm : a + b = c + d) (hv : a • X i + b • X j = c • X k + d • X l) : False := by
    have hi' := congrArg (fun v : AcuteTrianglePoint => ⟪X i, v⟫) hv
    have hj' := congrArg (fun v : AcuteTrianglePoint => ⟪v, X j⟫) hv
    have hk' := congrArg (fun v : AcuteTrianglePoint => ⟪X k, v⟫) hv
    have hl' := congrArg (fun v : AcuteTrianglePoint => ⟪v, X l⟫) hv
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      at hi' hj' hk' hl'
    have hzero :
        c * ⟪X i - X k, X j - X k⟫ + d * ⟪X i - X l, X j - X l⟫ +
          a * ⟪X k - X i, X l - X i⟫ + b * ⟪X k - X j, X l - X j⟫ = 0 := by
      simp only [inner_sub_left, inner_sub_right]
      linear_combination hi' + hj' - hk' - hl' + (⟪X k, X l⟫ - ⟪X i, X j⟫) * hm
    linarith only [hzero,
      mul_pos hc (ac k i j (Ne.symm hik) (Ne.symm hjk) hi),
      mul_pos hd (ac l i j (Ne.symm hil) (Ne.symm hjl) hi),
      mul_pos ha (ac i k l hik hil hkl), mul_pos hb (ac j k l hjk hjl hkl)]
  have hd : ¬ AffineIndependent ℝ X := by
    intro hi
    have hc := hi.card_le_finrank_succ
    have hf : Module.finrank ℝ ↥(vectorSpan ℝ (Set.range X)) ≤ 2 :=
      le_trans (Submodule.finrank_le _) finrank_euclideanSpace_fin.le
    rw [Fintype.card_fin] at hc
    omega
  rw [affineIndependent_iff_of_fintype] at hd
  push Not at hd
  obtain ⟨w, hs, hv, hn⟩ := hd
  rw [Finset.weightedVSub_eq_linear_combination _ hs, Fin.sum_univ_four] at hv
  rw [Fin.sum_univ_four] at hs
  have hw : ∀ j, w j ≠ 0 := by
    intro j hj
    have hall : w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0 := by
      fin_cases j
      · have hz : w 0 = 0 := hj
        have hs' : w 1 + w 2 + w 3 = 0 := by
          rw [hz, zero_add] at hs
          exact hs
        have hv' : w 1 • X 1 + w 2 • X 2 + w 3 • X 3 = 0 := by
          rw [hz, zero_smul, zero_add] at hv
          exact hv
        have ht := independentThree (noncol 1 2 3 (by decide) (by decide) (by decide)) hs' hv'
        exact ⟨hz, ht⟩
      · have hz : w 1 = 0 := hj
        have hs' : w 0 + w 2 + w 3 = 0 := by
          rw [hz, add_zero] at hs
          exact hs
        have hv' : w 0 • X 0 + w 2 • X 2 + w 3 • X 3 = 0 := by
          rw [hz, zero_smul, add_zero] at hv
          exact hv
        have ht := independentThree (noncol 0 2 3 (by decide) (by decide) (by decide)) hs' hv'
        exact ⟨ht.1, hz, ht.2⟩
      · have hz : w 2 = 0 := hj
        have hs' : w 0 + w 1 + w 3 = 0 := by
          rw [hz, add_zero] at hs
          exact hs
        have hv' : w 0 • X 0 + w 1 • X 1 + w 3 • X 3 = 0 := by
          rw [hz, zero_smul, add_zero] at hv
          exact hv
        have ht := independentThree (noncol 0 1 3 (by decide) (by decide) (by decide)) hs' hv'
        exact ⟨ht.1, ht.2.1, hz, ht.2.2⟩
      · have hz : w 3 = 0 := hj
        have hs' : w 0 + w 1 + w 2 = 0 := by
          rw [hz, add_zero] at hs
          exact hs
        have hv' : w 0 • X 0 + w 1 • X 1 + w 2 • X 2 = 0 := by
          rw [hz, zero_smul, add_zero] at hv
          exact hv
        have ht := independentThree (noncol 0 1 2 (by decide) (by decide) (by decide)) hs' hv'
        exact ⟨ht.1, ht.2.1, ht.2.2, hz⟩
    obtain ⟨i, hi⟩ := hn
    fin_cases i <;> first | exact hi hall.1 | exact hi hall.2.1 |
      exact hi hall.2.2.1 | exact hi hall.2.2.2
  have signed (v : Fin 4 → ℝ) (sv : v 0 + v 1 + v 2 + v 3 = 0)
      (vv : v 0 • X 0 + v 1 • X 1 + v 2 • X 2 + v 3 • X 3 = 0)
      (nv : ∀ j, v j ≠ 0) (p0 : 0 < v 0) : False := by
    obtain s1 | s1 := lt_or_gt_of_ne (nv 1) <;>
      obtain s2 | s2 := lt_or_gt_of_ne (nv 2) <;>
      obtain s3 | s3 := lt_or_gt_of_ne (nv 3)
    · apply interior 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
        (neg_pos.mpr s1) (neg_pos.mpr s2) (neg_pos.mpr s3)
      exact VectorBalance.recentre (a := -v 0) (by linarith only [sv]) (VectorBalance.negate vv)
    · apply pairs 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        p0 s3 (neg_pos.mpr s1) (neg_pos.mpr s2) (by linarith only [sv])
      apply VectorBalance.split
      simpa only [add_assoc, add_left_comm, add_comm] using vv
    · apply pairs 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        p0 s2 (neg_pos.mpr s1) (neg_pos.mpr s3) (by linarith only [sv])
      apply VectorBalance.split
      simpa only [add_assoc, add_left_comm, add_comm] using vv
    · apply interior 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) p0 s2 s3
      apply VectorBalance.recentre (a := v 1)
      · linarith only [sv]
      · simpa only [add_assoc, add_left_comm, add_comm] using vv
    · apply pairs 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        p0 s1 (neg_pos.mpr s2) (neg_pos.mpr s3) (by linarith only [sv])
      exact VectorBalance.split vv
    · apply interior 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) p0 s1 s3
      apply VectorBalance.recentre (a := v 2)
      · linarith only [sv]
      · simpa only [add_assoc, add_left_comm, add_comm] using vv
    · apply interior 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) p0 s1 s2
      apply VectorBalance.recentre (a := v 3)
      · linarith only [sv]
      · simpa only [add_assoc, add_left_comm, add_comm] using vv
    · linarith only [p0, s1, s2, s3, sv]
  obtain h0 | h0 := lt_or_gt_of_ne (hw 0)
  · refine signed (fun i => -w i) (by linarith only [hs]) (VectorBalance.negate hv) ?_ (neg_pos.mpr h0)
    intro i
    simpa using hw i
  · exact signed w hs hv hw h0`,
        `have fourSubset (s : Finset (Fin 100)) (hs : s.card = 4) :
    ∃ w ∈ s.powersetCard 3, ¬ acute w := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_four.mp hs
  by_contra hn
  push Not at hn
  let indices : Fin 4 → Fin 100 := ![a, b, c, d]
  have indexIn (i : Fin 4) : indices i ∈ ({a, b, c, d} : Finset (Fin 100)) := by
    fin_cases i
    · exact Finset.mem_insert.mpr (Or.inl rfl)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl rfl)))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr
        (Finset.mem_insert.mpr (Or.inl rfl)))))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr
        (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))))))
  have iInject : Function.Injective indices := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hab hij)
    · exact False.elim (hac hij)
    · exact False.elim (had hij)
    · exact False.elim (hab (Eq.symm hij))
    · rfl
    · exact False.elim (hbc hij)
    · exact False.elim (hbd hij)
    · exact False.elim (hac (Eq.symm hij))
    · exact False.elim (hbc (Eq.symm hij))
    · rfl
    · exact False.elim (hcd hij)
    · exact False.elim (had (Eq.symm hij))
    · exact False.elim (hbd (Eq.symm hij))
    · exact False.elim (hcd (Eq.symm hij))
    · rfl
  let X := P ∘ indices
  have xInject : Function.Injective X := by
    intro i j he
    by_contra hij
    have third : ∀ i j : Fin 4, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k := by decide
    obtain ⟨k, hik, hjk⟩ := third i j hij
    exact dne (indices i) (indices j) (indices k) (Function.Injective.ne iInject hij)
      (Function.Injective.ne iInject hik) (Function.Injective.ne iInject hjk) he
  apply four X xInject
  · intro i j k hij hik hjk
    exact nc (indices i) (indices j) (indices k) (Function.Injective.ne iInject hij)
      (Function.Injective.ne iInject hik) (Function.Injective.ne iInject hjk)
  · intro i j k hij hik hjk
    have ha := Function.Injective.ne iInject hij
    have hb := Function.Injective.ne iInject hik
    have hc := Function.Injective.ne iInject hjk
    have ht : ({indices i, indices j, indices k} : Finset (Fin 100)) ∈
        ({a, b, c, d} : Finset (Fin 100)).powersetCard 3 := by
      apply Finset.mem_powersetCard.mpr
      refine ⟨?_, Finset.card_eq_three.mpr ⟨_, _, _, ha, hb, hc, rfl⟩⟩
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      obtain rfl | rfl | rfl := hq
      · exact indexIn i
      · exact indexIn j
      · exact indexIn k
    exact tripleInner (indices i) (indices j) (indices k) ha hb hc (hn _ ht)`,
        'let bad (s : Finset (Fin 100)) := (s.powersetCard 3).filter (fun w => ¬ acute w)',
        `have below (s u : Finset (Fin 100)) (hu : u ⊆ s) :
    ((bad s).filter fun w => w ⊆ u) = bad u := by
  ext w
  simp only [bad, Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨⟨_, hcard⟩, ha⟩, hsub⟩
    exact ⟨⟨hsub, hcard⟩, ha⟩
  · rintro ⟨⟨hsub, hcard⟩, ha⟩
    exact ⟨⟨⟨hsub.trans hu, hcard⟩, ha⟩, hsub⟩`,
        `have extensions {w s : Finset (Fin 100)} (hsub : w ⊆ s) (k : ℕ) :
    ((s.powersetCard (w.card + k)).filter (fun u => w ⊆ u)).card =
      (s.card - w.card).choose k := by
  rw [← Finset.card_sdiff_of_subset hsub, ← Finset.card_powersetCard k (s \\ w)]
  apply Finset.card_bij' (fun u _ => u \\ w) (fun v _ => v ∪ w)
  · intro u hu
    obtain ⟨hm, hwu⟩ := Finset.mem_filter.mp hu
    obtain ⟨hus, hc⟩ := Finset.mem_powersetCard.mp hm
    apply Finset.mem_powersetCard.mpr
    refine ⟨Finset.sdiff_subset_sdiff hus (Finset.Subset.refl w), ?_⟩
    rw [Finset.card_sdiff_of_subset hwu, hc]
    omega
  · intro v hv
    obtain ⟨hvs, hc⟩ := Finset.mem_powersetCard.mp hv
    have hdis : Disjoint v w := Finset.disjoint_of_subset_left hvs Finset.sdiff_disjoint
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.union_subset (hvs.trans Finset.sdiff_subset)
        hsub, ?_⟩, Finset.subset_union_right⟩
    rw [Finset.card_union_of_disjoint hdis, hc]
    omega
  · intro u hu
    exact Finset.sdiff_union_of_subset (Finset.mem_filter.mp hu).2
  · intro v hv
    have hvs := (Finset.mem_powersetCard.mp hv).1
    have hdis : Disjoint v w := Finset.disjoint_of_subset_left hvs Finset.sdiff_disjoint
    rw [Finset.union_sdiff_right, hdis.sdiff_eq_left]`,
        `have incidence (K L : Finset (Finset (Fin 100))) (p q : ℕ)
    (hK : ∀ w ∈ K, (L.filter fun u => w ⊆ u).card = q)
    (hL : ∀ u ∈ L, p ≤ (K.filter fun w => w ⊆ u).card) :
    L.card * p ≤ K.card * q := by
  have hcount := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := K) (t := L) (r := fun w u => w ⊆ u)
  change (∑ w ∈ K, (L.filter fun u => w ⊆ u).card) =
    ∑ u ∈ L, (K.filter fun w => w ⊆ u).card at hcount
  calc
    L.card * p = ∑ _u ∈ L, p := Eq.symm (Finset.sum_const_nat (fun _ _ => rfl))
    _ ≤ ∑ u ∈ L, (K.filter fun w => w ⊆ u).card := Finset.sum_le_sum hL
    _ = ∑ w ∈ K, (L.filter fun u => w ⊆ u).card := Eq.symm hcount
    _ = K.card * q := Finset.sum_const_nat hK`,
        `have fiveSubset (s : Finset (Fin 100)) (hs : s.card = 5) : 3 ≤ (bad s).card := by
  have hK : ∀ w ∈ bad s, ((s.powersetCard 4).filter fun u => w ⊆ u).card = 2 := by
    intro w hw
    have ⟨hws, hc⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hw).1
    have hsize : 4 = w.card + 1 := by omega
    rw [hsize, extensions hws 1, hs, hc] <;> decide
  have hL : ∀ u ∈ s.powersetCard 4, 1 ≤ ((bad s).filter fun w => w ⊆ u).card := by
    intro u hu
    obtain ⟨hus, hc⟩ := Finset.mem_powersetCard.mp hu
    rw [below s u hus]
    obtain ⟨w, hw, hn⟩ := fourSubset u hc
    exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hn⟩⟩
  have hi := incidence (bad s) (s.powersetCard 4) 1 2 hK hL
  rw [Finset.card_powersetCard, hs] at hi
  have h5 : (5 : ℕ).choose 4 = 5 := by decide
  rw [h5] at hi
  omega`,
        'let U : Finset (Fin 100) := Finset.univ',
        'have uCard : U.card = 100 := by simp only [U, Finset.card_univ, Fintype.card_fin]',
        `have hK : ∀ w ∈ bad U, ((U.powersetCard 5).filter fun u => w ⊆ u).card = 4656 := by
  intro w hw
  have ⟨hws, hc⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hw).1
  have hsize : 5 = w.card + 2 := by omega
  rw [hsize, extensions hws 2, uCard, hc]
  rw [Nat.choose_eq_descFactorial_div_factorial] <;> decide`,
        `have hL : ∀ u ∈ U.powersetCard 5, 3 ≤ ((bad U).filter fun w => w ⊆ u).card := by
  intro u hu
  obtain ⟨hus, hc⟩ := Finset.mem_powersetCard.mp hu
  rw [below U u hus]
  exact fiveSubset u hc`,
        'have hbound := incidence (bad U) (U.powersetCard 5) 3 4656 hK hL',
        `have fiveCount : (U.powersetCard 5).card = 75287520 := by
  rw [Finset.card_powersetCard, uCard, Nat.choose_eq_descFactorial_div_factorial]
  rfl`,
        'rw [fiveCount] at hbound',
        'have badBound : 48510 ≤ (bad U).card := by omega',
        `have threeCount : (U.powersetCard 3).card = 161700 := by
  rw [Finset.card_powersetCard, uCard, Nat.choose_eq_descFactorial_div_factorial]
  rfl`,
        `have allEq : cardAll = 161700 := by
  calc
    cardAll = (U.powersetCard 3).card := by
      exact Nat.subtype_card _ (fun u => by simp [U, Finset.mem_powersetCard])
    _ = _ := threeCount`,
        `have acuteEq : cardAcute = ((U.powersetCard 3).filter acute).card := by
  change Nat.card {s : Finset (Fin 100) | s.card = 3 ∧ acute s} = _
  exact Nat.subtype_card _ (fun u => by
    simp only [U, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Set.mem_ofPred_eq])`,
        'have hsplit := Finset.card_filter_add_card_filter_not (s := U.powersetCard 3) (p := acute)',
        'change ((U.powersetCard 3).filter acute).card + (bad U).card = _ at hsplit',
        'have acuteBound : ((U.powersetCard 3).filter acute).card ≤ 113190 := by omega',
        `have acuteRat : (((U.powersetCard 3).filter acute).card : ℚ) ≤ 113190 := by
  exact_mod_cast acuteBound`,
        'rw [allEq, acuteEq, div_le_iff₀ (by norm_num : (0 : ℚ) < ((161700 : ℕ) : ℚ))]',
        'linarith only [acuteRat]',
      ],
    },
  ],
  PolynomialSymmetries: [
    {
      level: 1,
      title: 'Bulgaria 1998, Problem 8: Symmetry in a polynomial recurrence',
      upstream: 'Bulgaria1998P8.bulgaria1998_p8',
      hint: /opposite orders/,
      tactics: [
        `let shiftX (f : R → R → R) (x y : R) :=
  (x + y - 1) * (x + 1) * f (x + 2) y + (x - x^2) * f x y`,
        `let shiftY (f : R → R → R) (x y : R) :=
  (x + y - 1) * (y + 1) * f x (y + 2) + (y - y^2) * f x y`,
        'have hY (k : ℕ) : bulgariaPolynomialShift (k + 1) = shiftY (bulgariaPolynomialShift k) := rfl',
        `have hcommute (f : R → R → R) : shiftX (shiftY f) = shiftY (shiftX f) := by
  funext u v
  dsimp [shiftX, shiftY]
  ring`,
        `have hX : ∀ k, shiftX (bulgariaPolynomialShift k) = bulgariaPolynomialShift (k + 1) := by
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
      _ = _ := by rw [ih, ← hY (k + 1)]`,
        `have hswap : ∀ k (u v : R), bulgariaPolynomialShift k u v = bulgariaPolynomialShift k v u := by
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
      _ = _ := congrFun (congrFun (hX k) v) u`,
        'exact hswap n x y',
      ],
    },
    {
      level: 2,
      title: 'Canada 1998, Problem 5: Consecutive terms from a quadratic relation',
      upstream: 'Canada1998P5.canada1998_p5',
      hint: /smaller solution/,
      tactics: [
        `have invariant : ∀ n : ℕ, (canadaIntegerSequence m n)^2 + (canadaIntegerSequence m (n + 1))^2 =
    (m : ℤ)^2 * (canadaIntegerSequence m n * canadaIntegerSequence m (n + 1) + 1) := by
  intro n
  induction n with
  | zero => simp [canadaIntegerSequence] <;> ring
  | succ n ih =>
    have next : canadaIntegerSequence m (n + 1 + 1) =
        (m : ℤ)^2 * canadaIntegerSequence m (n + 1) - canadaIntegerSequence m n := rfl
    rw [next]
    linear_combination ih`,
        `have descent : ∀ x y : ℕ, x ≤ y → x^2 + y^2 = m^2 * (x * y + 1) →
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
    ring`,
        'constructor',
        `· intro h
  exact descent a b hab h`,
        `· rintro ⟨n, ha, hb⟩
  have h : (a : ℤ)^2 + (b : ℤ)^2 = (m : ℤ)^2 * ((a : ℤ) * (b : ℤ) + 1) := by
    rw [ha, hb]
    exact invariant n
  exact_mod_cast h`,
      ],
    },
    {
      level: 3,
      title: 'Bulgaria 1998, Problem 11: Parity from a power',
      upstream: 'Bulgaria1998P11.bulgaria1998_p11',
      hint: /odd part/,
      tactics: [
        `have hn : n ≠ 0 := by
  intro hz
  rw [hz, pow_zero, mul_assoc] at h
  omega`,
        `have hz : (m : ZMod 3)^n + 1 = 0 := by
  have hcast := congrArg (fun a : ℕ => (a : ZMod 3)) h
  push_cast at hcast
  have h3 : (3 : ZMod 3) = 0 := by decide
  rw [h3] at hcast
  simpa using Eq.symm hcast`,
        'have residues : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide',
        `have hmZ : (m : ZMod 3) = 2 := by
  obtain h₀ | h₁ | h₂ := residues (m : ZMod 3)
  · rw [h₀, zero_pow hn] at hz
    exact False.elim ((by decide : (0 : ZMod 3) + 1 ≠ 0) hz)
  · rw [h₁, one_pow] at hz
    exact False.elim ((by decide : (1 : ZMod 3) + 1 ≠ 0) hz)
  · exact h₂`,
        `have hm3 : m % 3 = 2 := by
  rw [← ZMod.val_natCast, hmZ] <;> decide`,
        `have hnOdd : Odd n := by
  apply Nat.not_even_iff_odd.mp
  intro he
  have h2 : (2 : ZMod 3) = -1 := by decide
  rw [hmZ, h2, he.neg_one_pow] at hz
  exact (by decide : (1 : ZMod 3) + 1 ≠ 0) hz`,
        'obtain ⟨k, hk⟩ := hnOdd',
        `have hmd : m ∣ 3^n + 1 := by
  have hR : m ∣ (m + 3)^n + 1 := ⟨3 * A, by rw [← h]; ring⟩
  have he : (m + 3) ≡ 3 [MOD m] := Nat.add_mod_left m 3
  have hm := (he.pow n).add_right 1
  exact Nat.modEq_zero_iff_dvd.mp
    (Nat.ModEq.trans (Nat.ModEq.symm hm) (Nat.modEq_zero_iff_dvd.mpr hR))`,
        `have h8 : (3^n + 1) % 8 = 4 := by
  rw [hk]
  have hp : (3 : ℕ)^(2 * k + 1) = 9^k * 3 := by
    rw [pow_succ, pow_mul] <;> norm_num
  have h9 : (9 : ℕ)^k % 8 = 1 := by rw [Nat.pow_mod] <;> norm_num
  rw [hp, Nat.add_mod, Nat.mul_mod, h9]`,
        `have findPrime : ∀ s : ℕ, s % 3 = 2 → ∃ p, p.Prime ∧ p ∣ s ∧ p % 3 = 2 := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs
    have hs1 : s ≠ 1 := by omega
    obtain ⟨p, hp, q, rfl⟩ := Nat.exists_prime_and_dvd hs1
    by_cases hp3 : p % 3 = 2
    · exact ⟨p, hp, dvd_mul_right p q, hp3⟩
    have hp0 : p % 3 ≠ 0 := by
      intro h0
      rw [Nat.mul_mod, h0] at hs
      simp at hs
    have hp1 : p % 3 = 1 := by omega
    have hq3 : q % 3 = 2 := by
      rw [Nat.mul_mod, hp1] at hs
      omega
    have hq : 0 < q := by omega
    have hlt : q < p * q := by nlinarith only [hp.two_le, hq]
    obtain ⟨r, hr, hrd, hrem⟩ := ih q hlt hq3
    exact ⟨r, hr, hrd.mul_left p, hrem⟩`,
        `have noSquare (p : ℕ) (hp : p.Prime) (hp₂ : p ≠ 2) (hp₃ : p % 3 = 2)
    (z : ZMod p) : z^2 ≠ -3 := by
  letI : Fact p.Prime := ⟨hp⟩
  intro hsquare
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro he
    have he' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast he
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp he'
    exact hp₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  let w := (z - 1) / 2
  have hw : (2 : ZMod p) * w = z - 1 := by
    dsimp [w]
    field_simp [htwo] <;> ring
  have hroot : w^2 + w + 1 = 0 := by
    have hfour : (2 : ZMod p) * 2 * (w^2 + w + 1) = 0 := by
      linear_combination (2 * w + 1 + z) * hw + hsquare
    exact (mul_eq_zero.mp hfour).resolve_left (mul_ne_zero htwo htwo)
  have hw₀ : w ≠ 0 := by
    intro he
    rw [he] at hroot
    simp at hroot
  have hw₁ : w ≠ 1 := by
    intro he
    rw [he] at hroot
    have hthree : ((3 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination hroot
    have hd := (ZMod.natCast_eq_zero_iff 3 p).mp hthree
    have heq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd
    omega
  have hcube : w^3 = 1 := by linear_combination (w - 1) * hroot
  have horder := orderOf_eq_prime hcube hw₁
  have hdiv := ZMod.orderOf_dvd_card_sub_one hw₀
  rw [horder] at hdiv
  have hrem := Nat.mod_eq_zero_of_dvd hdiv
  have hb := hp.two_le
  omega`,
        `have hm4 : m % 4 ≠ 0 := by
  intro hmdiv
  obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero hmdiv
  have huOdd : u % 2 = 1 := by
    by_contra hnot
    have htwo : 2 ∣ u := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨v, hv⟩ := htwo
    have hd : (8 : ℕ) ∣ m := ⟨v, by rw [hu, hv]; ring⟩
    have hzero := Nat.mod_eq_zero_of_dvd (Dvd.dvd.trans hd hmd)
    omega
  have hu3 : u % 3 = 2 := by rw [hu] at hm3; omega
  obtain ⟨p, hp, hpu, hp3⟩ := findPrime u hu3
  have hp2 : p ≠ 2 := by
    intro he
    rw [he] at hpu
    have hzero := Nat.mod_eq_zero_of_dvd hpu
    omega
  have hud : u ∣ m := ⟨4, by rw [hu]; ring⟩
  have hpD : p ∣ 3 * (3^n + 1) := (Dvd.dvd.trans hpu (Dvd.dvd.trans hud hmd)).mul_left 3
  have hs : ((3 : ℕ)^(k + 1))^2 + 3 = 3 * (3^n + 1) := by
    have hstep : (k + 1) * 2 = 2 * k + 1 + 1 := by omega
    rw [hk, ← pow_mul, hstep, pow_succ]
    ring
  rw [← hs] at hpD
  have hc : ((((3 : ℕ)^(k + 1))^2 + 3 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hpD
  push_cast at hc
  exact noSquare p hp hp2 hp3 ((3 : ZMod p)^(k + 1)) (by linear_combination hc)`,
        'by_contra hA',
        'rw [Nat.not_odd_iff_even, Nat.even_iff] at hA',
        'have htwo : 2 ∣ A := Nat.dvd_of_mod_eq_zero hA',
        'obtain ⟨r, hr⟩ := htwo',
        'have hleft : (2 : ℕ) ∣ 3 * m * A := ⟨3 * m * r, by rw [hr]; ring⟩',
        'have hright := Nat.mod_eq_zero_of_dvd hleft',
        'rw [h] at hright',
        `have hm2 : m % 2 = 0 := by
  by_contra hnot
  have he : (m + 3) % 2 = 0 := by omega
  have hd : (m + 3)^n % 2 = 0 := by
    rw [Nat.pow_mod, he, Nat.zero_pow (Nat.pos_of_ne_zero hn), Nat.zero_mod]
  omega`,
        'have hmR : (m + 3) % 4 = 1 := by omega',
        `have hfour : (4 : ℕ) ∣ 3 * m * A := by
  obtain ⟨s, hs⟩ := Nat.dvd_of_mod_eq_zero hm2
  exact ⟨3 * s * r, by rw [hs, hr]; ring⟩`,
        'have hzero := Nat.mod_eq_zero_of_dvd hfour',
        'rw [h] at hzero',
        `have hrem : ((m + 3)^n + 1) % 4 = 2 := by
  rw [Nat.add_mod, Nat.pow_mod, hmR, one_pow] <;> decide`,
        'omega',
      ],
    },
  ],
  DivisorCounting: [
    {
      level: 1,
      title: 'EGMO 2023, Problem 1: Order on a circle',
      upstream: 'Egmo2023P1.egmo2023_p1',
      hint: /index of a minimum/,
      tactics: [
        'obtain ⟨m, least⟩ := Finite.exists_min a',
        'obtain ⟨M, greatest⟩ := Finite.exists_max a',
        `have high : 2 ≤ b m := by
  rw [hb m, le_div_iff₀ (ha m)]
  linarith only [least (m - 1), least (m + 1)]`,
        `have low : b M ≤ 2 := by
  rw [hb M, div_le_iff₀ (ha M)]
  linarith only [greatest (M - 1), greatest (M + 1)]`,
        'have reverse : a M ≤ a m := (h M m).mpr (le_trans low high)',
        'intro i j',
        `exact le_antisymm (le_trans (greatest i) (le_trans reverse (least j)))
  (le_trans (greatest j) (le_trans reverse (least i)))`,
      ],
    },
    {
      level: 2,
      title: 'Hungary 1998, Problem 6: A sum of ninety-nine squares',
      upstream: 'Hungary1998P6.hungary1998_p6',
      hint: /reduce the resulting polynomial modulo nine/,
      tactics: [
        `have sums (k : ℕ) :
    2 * (∑ i ∈ Finset.range k, ((i : ℤ) + 1)) = (k : ℤ) * ((k : ℤ) + 1) ∧
      6 * (∑ i ∈ Finset.range k, ((i : ℤ) + 1) ^ 2) =
        (k : ℤ) * ((k : ℤ) + 1) * (2 * (k : ℤ) + 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    constructor
    · rw [Finset.sum_range_succ, Nat.cast_succ, mul_add, ih.1]
      ring
    · rw [Finset.sum_range_succ, Nat.cast_succ, mul_add, ih.2]
      ring`,
        `have linear : (∑ i ∈ Finset.range 99, ((i : ℤ) + 1)) = 4950 := by
  have h := (sums 99).1
  omega`,
        `have constant : (∑ i ∈ Finset.range 99, ((i : ℤ) + 1) ^ 2) = 328350 := by
  have h := (sums 99).2
  omega`,
        'have fixed : (∑ _i ∈ Finset.range 99, x ^ 2) = 99 * x ^ 2 := by norm_num',
        `have expand : (∑ i ∈ Finset.range 99, (x + i + 1) ^ 2) =
    99 * x ^ 2 + 9900 * x + 328350 := by
  calc
    _ = ∑ i ∈ Finset.range 99, (x ^ 2 + (2 * x) * ((i : ℤ) + 1) + ((i : ℤ) + 1) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 99 * x ^ 2 + 9900 * x + 328350 := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, fixed, ← Finset.mul_sum, linear, constant]
      ring`,
        'intro equality',
        `have divides : (3 : ℤ) ∣ y ^ z := by
  refine ⟨33 * x ^ 2 + 3300 * x + 109450, ?_⟩
  rw [← equality, expand]
  ring`,
        'obtain ⟨k, hk⟩ := Prime.dvd_of_dvd_pow Int.prime_three divides',
        'obtain ⟨m, hm⟩ : ∃ m : ℕ, z = m + 2 := ⟨z - 2, by omega⟩',
        `have nine : (9 : ℤ) ∣ y ^ z := by
  refine ⟨k ^ 2 * y ^ m, ?_⟩
  rw [hm, pow_add, hk]
  ring`,
        'obtain ⟨t, ht⟩ := nine',
        'rw [← equality, expand] at ht',
        'omega',
      ],
    },
    {
      level: 3,
      title: 'CIIM 2022, Problem 6: Counting divisors of consecutive factorials',
      upstream: 'CIIM2022P6.ciim2022_p6',
      hint: /a product over prime exponents/,
      tactics: [
        'let M := n + 1',
        'let S := M.primeFactors',
        'let O := (Nat.factorial n).primeFactors',
        'let P := (Nat.factorial (n + 1)).primeFactors',
        'let w (p : ℕ) := M.factorization p',
        'let e (p : ℕ) := (Nat.factorial n).factorization p',
        'let q (p : ℕ) := p ^ w p',
        'let A (p : ℕ) := ((e p + 1 : ℕ) : ℚ)',
        'let part (T : Finset ℕ) : ℕ := ∏ p ∈ T, q p',
        'have mNe : M ≠ 0 := by dsimp [M]; omega',
        `have mPos : (0 : ℚ) < (M : ℚ) := by
  exact_mod_cast Nat.pos_of_ne_zero mNe`,
        'have oldNe : Nat.factorial n ≠ 0 := Nat.factorial_ne_zero n',
        'have newNe : Nat.factorial (n + 1) ≠ 0 := Nat.factorial_ne_zero (n + 1)',
        'have prime (p : ℕ) (hp : p ∈ S) : p.Prime := (Nat.mem_primeFactors.mp hp).1',
        `have wPos (p : ℕ) (hp : p ∈ S) : 0 < w p :=
  (prime p hp).factorization_pos_of_dvd mNe (Nat.mem_primeFactors.mp hp).2.1`,
        `have qBase (p : ℕ) (hp : p ∈ S) : p ≤ q p :=
  Nat.le_self_pow (ne_of_gt (wPos p hp)) p`,
        `have qMin (p : ℕ) (hp : p ∈ S) : 2 ≤ q p :=
  le_trans (prime p hp).two_le (qBase p hp)`,
        'have partFull : part S = M := Eq.symm (Nat.prod_primeFactors_pow_factorization mNe)',
        `have merge (T : Finset ℕ) : T ⊆ S →
    (∏ p ∈ T, (1 + (q p : ℚ) / M)) ≤ 1 + (part T : ℚ) / M := by
  induction T using Finset.induction_on with
  | empty =>
    intro _
    simp [part] <;> positivity
  | @insert p T notIn ih =>
    intro sub
    have hp : p ∈ S := sub (Finset.mem_insert_self p T)
    have subT : T ⊆ S := fun _ hi => sub (Finset.mem_insert_of_mem hi)
    by_cases empty : T = ∅
    · subst T
      simp [part]
    · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr empty
      have hjS : j ∈ S := subT hj
      have different : j ≠ p := fun same => notIn (same ▸ hj)
      have pp := (prime p hp).two_le
      have pj := (prime j hjS).two_le
      have each (i : ℕ) (hi : i ∈ S) : 1 ≤ q i := by
        have h := qMin i hi
        omega
      have jBound : q j ≤ part T :=
        Finset.single_le_prod (fun i hi => each i (subT hi)) hj
      have partMin : 2 ≤ part T := le_trans (qMin j hjS) jBound
      have largeSum : 5 ≤ q p + part T := by
        have pBound := qBase p hp
        have jBase := qBase j hjS
        omega
      have partInsert : part (insert p T) = q p * part T := by
        dsimp [part]
        rw [Finset.prod_insert notIn]
      have boundedProduct : q p * part T ≤ M := by
        rw [← partInsert, ← partFull]
        exact Finset.prod_le_prod_of_subset_of_one_le sub (fun i hi _ => each i hi)
      let x : ℚ := (q p : ℚ)
      let y : ℚ := (part T : ℚ)
      have xMin : 2 ≤ x := by dsimp [x]; exact_mod_cast qMin p hp
      have yMin : 2 ≤ y := by dsimp [y]; exact_mod_cast partMin
      have sumMin : 5 ≤ x + y := by dsimp [x, y]; exact_mod_cast largeSum
      have productMax : x * y ≤ (M : ℚ) := by dsimp [x, y]; exact_mod_cast boundedProduct
      have pair : x + y + 1 ≤ x * y := by
        have h := mul_nonneg (sub_nonneg.mpr xMin) (sub_nonneg.mpr yMin)
        linarith only [h, sumMin]
      have quotient : x * y / M ≤ 1 := (div_le_one mPos).mpr productMax
      have numerators : x + y + x * y / M ≤ x * y := by
        linarith only [pair, quotient]
      have combined : (1 + x / M) * (1 + y / M) ≤ 1 + x * y / M := by
        calc
          _ = 1 + (x + y + x * y / M) / M := by ring
          _ ≤ _ := by linarith only [div_le_div_of_nonneg_right numerators mPos.le]
      have nonnegative : 0 ≤ 1 + x / (M : ℚ) := by positivity
      rw [Finset.prod_insert notIn, partInsert, Nat.cast_mul]
      exact le_trans (mul_le_mul_of_nonneg_left (ih subT) nonnegative) combined`,
        `have smallProduct : (∏ p ∈ S, (1 + (q p : ℚ) / M)) ≤ 2 := by
  have h := merge S (fun _ hp => hp)
  rw [partFull, div_self mPos.ne'] at h
  norm_num at h
  exact h`,
        `have weightedPower (p : ℕ) (hp : p ∈ S) : w p * p ≤ q p := by
  have wpos := wPos p hp
  have hbase : w p ≤ 2 ^ (w p - 1) := by
    have h := Nat.lt_two_pow_self (n := w p - 1)
    omega
  have hpow : (2 : ℕ) ^ (w p - 1) ≤ p ^ (w p - 1) :=
    Nat.pow_le_pow_left (prime p hp).two_le _
  have hstep : w p - 1 + 1 = w p := by omega
  calc
    w p * p ≤ p ^ (w p - 1) * p := Nat.mul_le_mul_right p (le_trans hbase hpow)
    _ = q p := by rw [← pow_succ, hstep]`,
        `have denominator (p : ℕ) (hp : p ∈ S) : M ≤ p * (e p + 1) := by
  have hprime := prime p hp
  have division := Nat.mod_add_div n p
  have boundedRem := Nat.mod_lt n hprime.pos
  have mulDiv : p * (n / p) ≤ n := by omega
  have factDiv := Nat.factorial_dvd_factorial mulDiv
  have h := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) oldNe).mpr factDiv
  have term : (Nat.factorial (p * (n / p))).factorization p ≤ e p := h p
  rw [Nat.factorization_factorial_mul hprime] at term
  have exponent : n / p + 1 ≤ e p + 1 := by omega
  have count : M ≤ p * (n / p + 1) := by
    dsimp [M]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  exact le_trans count (Nat.mul_le_mul_left p exponent)`,
        `have localBound (p : ℕ) (hp : p ∈ S) : (w p : ℚ) ≤ A p * ((q p : ℚ) / M) := by
  have hden : (M : ℚ) ≤ (p : ℚ) * A p := by dsimp [A]; exact_mod_cast denominator p hp
  have hpow : (w p : ℚ) * p ≤ q p := by exact_mod_cast weightedPower p hp
  have hscale := mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg (α := ℚ) (w p))
  have hscale' := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (α := ℚ) (e p + 1))
  rw [← mul_div_assoc, le_div_iff₀ mPos]
  change (w p : ℚ) * M ≤ ((e p + 1 : ℕ) : ℚ) * (q p : ℚ)
  dsimp [A] at hscale
  linarith only [hscale, hscale']`,
        'let B (p : ℕ) : ℚ := if p ∈ S then 1 + (q p : ℚ) / M else 1',
        `have oldSub : O ⊆ P := by
  intro p hp
  obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
  have h := Nat.factorial_dvd_factorial (Nat.le_succ n)
  exact Nat.mem_primeFactors.mpr ⟨hprime, dvd_trans hdiv h, newNe⟩`,
        `have stepSub : S ⊆ P := by
  intro p hp
  obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
  have h : M ∣ Nat.factorial (n + 1) := by
    rw [Nat.factorial_succ]
    exact dvd_mul_right _ _
  exact Nat.mem_primeFactors.mpr ⟨hprime, dvd_trans hdiv h, newNe⟩`,
        `have oldProduct : (∏ p ∈ O, A p) = ∏ p ∈ P, A p := by
  apply Finset.prod_subset oldSub
  intro p hp notOld
  have hprime := (Nat.mem_primeFactors.mp hp).1
  have notDiv : ¬ p ∣ Nat.factorial n := by
    intro h
    exact notOld (Nat.mem_primeFactors.mpr ⟨hprime, h, oldNe⟩)
  have zero : e p = 0 := Nat.factorization_eq_zero_of_not_dvd notDiv
  simp [A, zero]`,
        `have ratioProduct : (∏ p ∈ P, B p) ≤ 2 := by
  have inner : (∏ p ∈ S, (1 + (q p : ℚ) / M)) = ∏ p ∈ S, B p := by
    apply Finset.prod_congr rfl
    intro p hp
    simp only [B, if_pos hp]
  have outer : (∏ p ∈ S, B p) = ∏ p ∈ P, B p := by
    apply Finset.prod_subset stepSub
    intro p _ hp
    simp only [B, if_neg hp]
  rw [← outer, ← inner]
  exact smallProduct`,
        `have compare (p : ℕ) (hp : p ∈ P) :
    (((Nat.factorial (n + 1)).factorization p + 1 : ℕ) : ℚ) ≤ A p * B p := by
  have addExp : (Nat.factorial (n + 1)).factorization p = e p + w p := by
    rw [Nat.factorial_succ, Nat.factorization_mul mNe oldNe, Finsupp.add_apply]
    exact Nat.add_comm _ _
  have term : (((Nat.factorial (n + 1)).factorization p + 1 : ℕ) : ℚ) =
      A p + (w p : ℚ) := by
    rw [addExp]
    dsimp [A]
    push_cast
    ring
  rw [term]
  by_cases h : p ∈ S
  · simp only [B, if_pos h]
    linarith only [localBound p h]
  · have hprime := (Nat.mem_primeFactors.mp hp).1
    have notDiv : ¬ p ∣ M := by
      intro hd
      exact h (Nat.mem_primeFactors.mpr ⟨hprime, hd, mNe⟩)
    have zero : w p = 0 := Nat.factorization_eq_zero_of_not_dvd notDiv
    simp [B, if_neg h, zero]`,
        `have productBound :
    (∏ p ∈ P, (((Nat.factorial (n + 1)).factorization p + 1 : ℕ) : ℚ)) ≤
      (2 : ℚ) * (∏ p ∈ O, A p) := by
  have nonnegative : 0 ≤ ∏ p ∈ P, A p :=
    Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
  calc
    _ ≤ ∏ p ∈ P, A p * B p :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) compare
    _ = (∏ p ∈ P, A p) * (∏ p ∈ P, B p) := Finset.prod_mul_distrib
    _ ≤ (∏ p ∈ P, A p) * 2 := mul_le_mul_of_nonneg_left ratioProduct nonnegative
    _ = _ := by rw [← oldProduct, mul_comm]`,
        'rw [Nat.card_divisors newNe, Nat.card_divisors oldNe]',
        'dsimp [A] at productBound',
        'exact_mod_cast productBound',
      ],
    },
  ],
  TriangleAngles: [
    {
      level: 1,
      title: 'IMO 1974, Problem 2: A geometric mean on a triangle side',
      upstream: 'Imo1974P2.imo1974_p2',
      hint: /Parameterize a point on the side/,
      tactics: [
        'let a := dist B C',
        'let b := dist A C',
        'let c := dist A B',
        `have abc : ¬Collinear ℝ ({A, B, C} : Set Pt) :=
  affineIndependent_iff_not_collinear_set.mp affineIndependent_ABC`,
        'have aPos : 0 < a := dist_pos.mpr (ne₂₃_of_not_collinear abc)',
        'have bPos : 0 < b := dist_pos.mpr (ne₁₃_of_not_collinear abc)',
        'have cPos : 0 < c := dist_pos.mpr (ne₁₂_of_not_collinear abc)',
        `have distanceFormula (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist C (AffineMap.lineMap A B t) ^ 2 =
      (1 - t) * b ^ 2 + t * a ^ 2 - t * (1 - t) * c ^ 2 := by
  let u : V := A -ᵥ C
  let v : V := B -ᵥ C
  have first : ‖u‖ = b := Eq.symm (dist_eq_norm_vsub V A C)
  have second : ‖v‖ = a := Eq.symm (dist_eq_norm_vsub V B C)
  have diffVector : u - v = A -ᵥ B := vsub_sub_vsub_cancel_right A B C
  have difference : ‖u - v‖ = c := by
    rw [diffVector, ← dist_eq_norm_vsub V A B]
  have inner : 2 * ⟪u, v⟫_ℝ = b ^ 2 + a ^ 2 - c ^ 2 := by
    have h := norm_sub_sq_real u v
    rw [first, second, difference] at h
    linarith only [h]
  have cross : 2 * (t * ((1 - t) * ⟪u, v⟫_ℝ)) =
      (1 - t) * t * (b ^ 2 + a ^ 2 - c ^ 2) := by
    calc
      _ = (1 - t) * t * (2 * ⟪u, v⟫_ℝ) := by ring
      _ = _ := by rw [inner]
  rw [dist_comm C, dist_eq_norm_vsub V, AffineMap.lineMap_vsub, AffineMap.lineMap_apply_module]
  change ‖(1 - t) • u + t • v‖ ^ 2 = _
  simp only [norm_add_sq_real, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2), first, second]
  rw [cross]
  ring`,
        `let F (t : ℝ) := ((1 - t) * b - t * a) ^ 2 +
  t * (1 - t) * ((a + b) ^ 2 - 2 * c ^ 2)`,
        `have pointCondition (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist C (AffineMap.lineMap A B t) =
      Real.sqrt (dist A (AffineMap.lineMap A B t) * dist (AffineMap.lineMap A B t) B) ↔
      F t = 0 := by
  let D := AffineMap.lineMap A B t
  change dist C D = Real.sqrt (dist A D * dist D B) ↔ F t = 0
  have along : dist A D = t * c := by
    dsimp [D]
    rw [dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg ht.1]
  have remaining : dist D B = (1 - t) * c := by
    dsimp [D]
    rw [dist_lineMap_right, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
  have formula : dist C D ^ 2 - dist A D * dist D B = F t := by
    rw [distanceFormula t ht, along, remaining]
    dsimp [F]
    ring
  have nonnegative : 0 ≤ dist A D * dist D B := mul_nonneg dist_nonneg dist_nonneg
  constructor
  · intro h
    have square : dist C D ^ 2 = dist A D * dist D B := by
      rw [h, Real.sq_sqrt nonnegative]
    linarith only [formula, square]
  · intro h
    have square : dist C D ^ 2 = dist A D * dist D B := by linarith only [formula, h]
    rw [← square, Real.sqrt_sq_eq_abs, abs_of_nonneg dist_nonneg]`,
        `have pointThreshold :
    (∃ D : Pt, Wbtw ℝ A D B ∧ dist C D = Real.sqrt (dist A D * dist D B)) ↔
      (a + b) ^ 2 ≤ 2 * c ^ 2 := by
  constructor
  · rintro ⟨D, betw, condition⟩
    obtain ⟨t, ht, rfl⟩ := betw
    have zero := (pointCondition t ht).mp condition
    have tPos : 0 < t := by
      by_contra! h
      have eq : t = 0 := le_antisymm h ht.1
      rw [eq] at zero
      dsimp [F] at zero
      linarith only [zero, pow_pos bPos 2]
    have tLt : t < 1 := by
      by_contra! h
      have eq : t = 1 := le_antisymm ht.2 h
      rw [eq] at zero
      dsimp [F] at zero
      linarith only [zero, pow_pos aPos 2]
    by_contra! tooLong
    have coefficient : 0 < (a + b) ^ 2 - 2 * c ^ 2 := sub_pos.mpr tooLong
    have positive := mul_pos (mul_pos tPos (sub_pos.mpr tLt)) coefficient
    have nonnegative := sq_nonneg ((1 - t) * b - t * a)
    dsimp [F] at zero
    linarith only [zero, positive, nonnegative]
  · intro bound
    have sumPos : 0 < a + b := add_pos aPos bPos
    let u := b / (a + b)
    have uPos : 0 < u := div_pos bPos sumPos
    have bLt : b < a + b := by linarith only [aPos]
    have uLt : u < 1 := (div_lt_one sumPos).mpr bLt
    have vanish : (1 - u) * b - u * a = 0 := by
      dsimp [u]
      field_simp [sumPos.ne'] <;> ring
    have sign : F u ≤ 0 := by
      have coefficient : (a + b) ^ 2 - 2 * c ^ 2 ≤ 0 := sub_nonpos.mpr bound
      have nonnegative := mul_nonneg uPos.le (sub_nonneg.mpr uLt.le)
      have term := mul_nonpos_of_nonneg_of_nonpos nonnegative coefficient
      dsimp [F]
      rw [vanish]
      linarith only [term]
    have zeroSign : 0 ≤ F 0 := by
      dsimp [F]
      linarith only [sq_nonneg b]
    have continuous : Continuous F := by
      dsimp [F]
      fun_prop
    have image : (0 : ℝ) ∈ Set.Icc (F u) (F 0) := ⟨sign, zeroSign⟩
    obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc' uPos.le continuous.continuousOn image
    have inSide : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, le_trans ht.2 uLt.le⟩
    exact ⟨AffineMap.lineMap A B t, ⟨t, inSide, rfl⟩, (pointCondition t inSide).mpr hzero⟩`,
        'let γ := ∠ A C B',
        'let s := Real.sin (γ / 2)',
        'let k := Real.cos (γ / 2)',
        'let sa := Real.sin (∠ B A C)',
        'let sb := Real.sin (∠ A B C)',
        `have acb : ¬Collinear ℝ ({A, C, B} : Set Pt) := by
  rw [Set.pair_comm C B]
  exact abc`,
        'have γPos : 0 < γ := EuclideanGeometry.angle_pos_of_not_collinear acb',
        'have γLe : γ ≤ Real.pi := EuclideanGeometry.angle_le_pi A C B',
        'have halfPos : 0 < γ / 2 := by linarith only [γPos]',
        'have halfLt : γ / 2 < Real.pi := by linarith only [γLe, Real.pi_pos]',
        'have sineSqPos : 0 < s ^ 2 := pow_pos (Real.sin_pos_of_pos_of_lt_pi halfPos halfLt) 2',
        'have double : 2 * (γ / 2) = γ := by ring',
        `have sineDouble : Real.sin γ = 2 * s * k := by
  have h := Real.sin_two_mul (γ / 2)
  rw [double] at h
  exact h`,
        `have cosineDouble : Real.cos γ = 2 * k ^ 2 - 1 := by
  have h := Real.cos_two_mul (γ / 2)
  rw [double] at h
  exact h`,
        `have sineA : sa * c = Real.sin γ * a := by
  have h := EuclideanGeometry.sin_angle_mul_dist_eq_sin_angle_mul_dist C A B
  rwa [EuclideanGeometry.angle_comm C A B, EuclideanGeometry.angle_comm B C A] at h`,
        `have sineB : sb * c = Real.sin γ * b := by
  have h := EuclideanGeometry.sin_angle_mul_dist_eq_sin_angle_mul_dist B C A
  rw [EuclideanGeometry.angle_comm B C A, dist_comm C A] at h
  exact Eq.symm h`,
        `have product : (sa * sb) * c ^ 2 = s ^ 2 * (4 * a * b * k ^ 2) := by
  calc
    _ = (sa * c) * (sb * c) := by ring
    _ = _ := by
      rw [sineA, sineB, sineDouble]
      ring`,
        `have aligned : 4 * a * b * k ^ 2 = (a + b) ^ 2 - c ^ 2 := by
  have h :=
    EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle A C B
  change c * c = b * b + a * a - 2 * b * a * Real.cos γ at h
  rw [cosineDouble] at h
  linarith only [h]`,
        `have angleThreshold : (a + b) ^ 2 ≤ 2 * c ^ 2 ↔ sa * sb ≤ s ^ 2 := by
  constructor
  · intro side
    have bound : 4 * a * b * k ^ 2 ≤ c ^ 2 := by linarith only [side, aligned]
    have scaled := mul_le_mul_of_nonneg_left bound sineSqPos.le
    rw [← product] at scaled
    exact (mul_le_mul_iff_left₀ (pow_pos cPos 2)).mp scaled
  · intro angle
    have scaled := mul_le_mul_of_nonneg_right angle (pow_pos cPos 2).le
    rw [product] at scaled
    have bound := (mul_le_mul_iff_right₀ sineSqPos).mp scaled
    linarith only [bound, aligned]`,
        'exact pointThreshold.trans angleThreshold',
      ],
    },
  ],
  InfiniteDescent: [
    {
      level: 1,
      title: 'Bulgaria 1998, Problem 6: Descent from a quadratic equation',
      upstream: 'Bulgaria1998P6.bulgaria1998_p6',
      hint: /quadratic in the square/,
      tactics: [
        `have squareFactor (a b w : ℤ) (hab : IsCoprime a b) (ha : 0 < a)
    (he : a * b = w ^ 2) : ∃ q : ℤ, 0 ≤ q ∧ a = q ^ 2 := by
  obtain ⟨q, hq | hq⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hab) he
  · exact ⟨|q|, abs_nonneg q, by rwa [sq_abs]⟩
  · nlinarith only [hq, ha, sq_nonneg q]`,
        `have noTriangle (bound : ℕ) :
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
      (by omega) (by omega) (by omega) rfl hnext hnextArea`,
        `let a := x ^ 2 + y ^ 2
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
  linear_combination hcsq - hdsq`,
        `exact noTriangle (2 * a).natAbs (c + d) (c - d) (2 * a) b
  hcl hcr ha rfl hTriangle hArea`,
      ],
    },
  ],
  CountingAndRecurrences: [
    {
      level: 1,
      title: 'IMO 1976, Problem 5: A bounded integer solution',
      upstream: 'Imo1976P5.imo1976_p5',
      hint: /vectors of row sums/,
      tactics: [
        'let box (d r : ℕ) := Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(r : ℤ)) (r : ℤ))',
        `have hcard (d r : ℕ) : (box d r).card = (2 * r + 1) ^ d := by
  have hi : (Finset.Icc (-(r : ℤ)) (r : ℤ)).card = 2 * r + 1 := by
    rw [Int.card_Icc]
    have hz : (r : ℤ) + 1 - -(r : ℤ) = ((2 * r + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hz, Int.toNat_natCast]
  simp only [box, Fintype.card_piFinset, hi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]`,
        `have hsmall : (box n (2 * n ^ 2)).card < (box (2 * n) n).card := by
  rw [hcard, hcard, pow_mul]
  apply Nat.pow_lt_pow_left _ hn.ne'
  nlinarith only [hn]`,
        'let rowSums (x : Fin (2 * n) → ℤ) (i : Fin n) := ∑ j, a i j * x j',
        `have hmaps : Set.MapsTo rowSums ↑(box (2 * n) n) ↑(box n (2 * n ^ 2)) := by
  intro x hx
  have hxrange := Fintype.mem_piFinset.mp hx
  apply Fintype.mem_piFinset.mpr
  intro i
  apply Finset.mem_Icc.mpr
  apply abs_le.mp
  have htotal : |rowSums x i| ≤ (2 * (n : ℤ)^2) := by
    calc
      _ ≤ ∑ j, |a i j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (2 * n), (n : ℤ) := by
        apply Finset.sum_le_sum
        intro j _
        have xa := abs_le.mpr (Finset.mem_Icc.mp (hxrange j))
        obtain h | h | h := ha i j
        · simpa [h] using (Int.natCast_nonneg n)
        · simpa only [h, one_mul] using xa
        · simpa only [h, neg_one_mul, abs_neg] using xa
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
  push_cast
  exact htotal`,
        `obtain ⟨u, hu, v, hv, hne, heq⟩ :=
  Finset.exists_ne_map_eq_of_card_lt_of_maps_to hsmall hmaps`,
        'refine ⟨fun j => u j - v j, ?_, ?_, ?_⟩',
        `· intro j
  have h₁ := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hu j)
  have h₂ := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hv j)
  change |u j - v j| ≤ 2 * (n : ℤ)
  exact abs_le.mpr ⟨by omega, by omega⟩`,
        `· obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  exact ⟨j, sub_ne_zero.mpr hj⟩`,
        `· intro i
  have hi : (∑ j, a i j * u j) = ∑ j, a i j * v j := congrFun heq i
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, hi, sub_self]`,
      ],
    },
    {
      level: 2,
      title: 'IMO 1976, Problem 6: The floor of a recurrence',
      upstream: 'Imo1976P6.imo1976_p6',
      hint: /its reciprocal/,
      tactics: [
        'let e (n : ℕ) := ((2 : ℝ)^n - (-1 : ℝ)^n) / 3',
        'let t (z : ℝ) := (2 : ℝ)^z',
        `have ht (x y : ℝ) : t x * t y = t (x + y) :=
  Eq.symm (Real.rpow_add (by norm_num : (0 : ℝ) < 2) x y)`,
        'have htz : t 0 = 1 := by norm_num [t]',
        `have expand (x y : ℝ) :
    (t x + t (-x)) * ((t y + t (-y))^2 - 2) =
      t (x + 2 * y) + t (-(x + 2 * y)) + t (x - 2 * y) + t (-(x - 2 * y)) := by
  have hprod : t y * t (-y) = 1 := by rw [ht, add_neg_cancel, htz]
  have hsquare : (t y + t (-y))^2 - 2 = t (2 * y) + t (-(2 * y)) := by
    calc
      _ = t y * t y + t (-y) * t (-y) := by nlinarith only [hprod]
      _ = _ := by
        rw [ht, ht]
        have hpositive : y + y = 2 * y := by ring
        have hnegative : -y + -y = -(2 * y) := by ring
        rw [hpositive, hnegative]
  rw [hsquare, mul_add, add_mul, add_mul, ht, ht, ht, ht]
  have h1 : x + -(2 * y) = x - 2 * y := by ring
  have h2 : -x + 2 * y = -(x - 2 * y) := by ring
  have h3 : -x + -(2 * y) = -(x + 2 * y) := by ring
  rw [h1, h2, h3]
  ring`,
        `have hsum (n : ℕ) : e (n + 2) = e (n + 1) + 2 * e n := by
  dsimp [e]
  simp only [pow_succ _ (n + 1), pow_succ _ n]
  ring`,
        `have hdifference (n : ℕ) : e (n + 1) - 2 * e n = (-1 : ℝ)^n := by
  dsimp [e]
  simp only [pow_succ _ n]
  ring`,
        `have hconstant (n : ℕ) : t (e (n + 1) - 2 * e n) + t (-(e (n + 1) - 2 * e n)) = 5 / 2 := by
  rw [hdifference]
  obtain h | h := neg_one_pow_eq_or ℝ n <;> norm_num [h, t, Real.rpow_neg]`,
        `have hclosed : ∀ n, u n = t (e n) + t (-(e n)) := by
  refine Nat.twoStepInduction ?_ ?_ ?_
  · rw [h₀]
    norm_num [e, t]
  · rw [h₁]
    norm_num [e, t, Real.rpow_neg]
  · intro n hu hv
    rw [h₂, hu, hv, expand, ← hsum, add_assoc, hconstant, h₁]
    ring`,
        'intro n hn',
        `have hdiv : (3 : ℤ) ∣ (2 : ℤ)^n - (-1 : ℤ)^n := by
  have h := sub_dvd_pow_sub_pow (2 : ℤ) (-1) n
  norm_num at h ⊢
  exact h`,
        'obtain ⟨j, hj⟩ := hdiv',
        'have hreal : (2 : ℝ)^n - (-1 : ℝ)^n = 3 * (j : ℝ) := by exact_mod_cast hj',
        `have he : e n = (j : ℝ) := by
  dsimp [e]
  linarith only [hreal]`,
        `have hpositive : 0 < e n := by
  have hpow : (2 : ℝ) ≤ (2 : ℝ)^n := by
    calc
      _ = (2 : ℝ)^1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hsign : (-1 : ℝ)^n ≤ 1 := by
    obtain h | h := neg_one_pow_eq_or ℝ n <;> norm_num [h]
  dsimp [e]
  linarith only [hpow, hsign]`,
        `have hjpos : 0 < j := by
  rw [he] at hpositive
  exact_mod_cast hpositive`,
        'obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hjpos)',
        'let z : ℤ := (2 : ℤ)^m',
        `have hmain : t (e n) = (z : ℝ) := by
  rw [he]
  simp [t, z, Real.rpow_natCast]`,
        'have hrem₀ : 0 ≤ t (-(e n)) := Real.rpow_nonneg (by norm_num) _',
        'have hrem₁ : t (-(e n)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hpositive)',
        `have hfloor : ⌊u n⌋ = z := by
  apply Int.floor_eq_iff.mpr
  rw [hclosed n, hmain]
  constructor <;> linarith only [hrem₀, hrem₁]`,
        'change (⌊u n⌋ : ℝ) = t (e n)',
        'rw [hfloor, hmain]',
      ],
    },
    {
      level: 3,
      title: 'IMO 1979, Problem 1: An alternating sum of reciprocals',
      upstream: 'Imo1979P1.imo1979_p1',
      hint: /smallest remaining denominator/,
      tactics: [
        'let H (n : ℕ) := ∑ i ∈ Finset.range n, 1 / ((i : ℚ) + 1)',
        'let A (n : ℕ) := ∑ i ∈ Finset.range n, (-1 : ℚ)^i / ((i : ℚ) + 1)',
        `have hH (n : ℕ) : H (n + 1) = H n + 1 / ((n : ℚ) + 1) := by
  simp only [H, Finset.sum_range_succ]`,
        `have hA (n : ℕ) : A (n + 1) = A n + (-1 : ℚ)^n / ((n : ℚ) + 1) := by
  simp only [A, Finset.sum_range_succ]`,
        `have hpositive (n : ℕ) : (-1 : ℚ)^(2 * n) = 1 := by
  rw [pow_mul] <;> norm_num`,
        `have hnegative (n : ℕ) : (-1 : ℚ)^(2 * n + 1) = -1 := by
  rw [pow_succ, hpositive] <;> norm_num`,
        `have heven (n : ℕ) : A (2 * n) = H (2 * n) - H n := by
  induction n with
  | zero => simp [A, H]
  | succ n ih =>
    have hs : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
    calc
      A (2 * (n + 1)) = A (2 * n) +
          1 / (2 * (n : ℚ) + 1) - 1 / (2 * (n : ℚ) + 2) := by
        rw [hs, hA, hA, hnegative, hpositive]
        push_cast
        ring
      _ = H (2 * (n + 1)) - H (n + 1) := by
        rw [ih, hs, hH, hH, hH]
        push_cast
        field_simp <;> ring`,
        `have ha : A 1319 = H 1319 - H 659 := by
  change A (2 * 659 + 1) = H (2 * 659 + 1) - H 659
  rw [hA, heven, hpositive, hH (2 * 659)]
  ring`,
        'let R (i : ℕ) := 1 / (((660 + i : ℕ) : ℚ))',
        `have htail : H 1319 - H 659 = ∑ i ∈ Finset.range 660, R i := by
  change (∑ i ∈ Finset.range (659 + 660), 1 / ((i : ℚ) + 1)) -
    (∑ i ∈ Finset.range 659, 1 / ((i : ℚ) + 1)) = _
  rw [Finset.sum_range_add, add_sub_cancel_left]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [R]
  push_cast
  ring`,
        'let d (i : ℕ) := (660 + i) * (1319 - i)',
        `have hd (i : ℕ) (hi : i < 330) : 0 < d i := by
  dsimp [d]
  exact Nat.mul_pos (by omega) (by omega)`,
        `have hpairs : (∑ i ∈ Finset.range 660, R i) =
    1979 * ∑ i ∈ Finset.range 330, 1 / (d i : ℚ) := by
  change (∑ i ∈ Finset.range (330 + 330), R i) = _
  rw [Finset.sum_range_add, ← Finset.sum_range_reflect (fun i => R (330 + i)) 330,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hil := Finset.mem_range.mp hi
  have he : 660 + (330 + (330 - 1 - i)) = 1319 - i := by omega
  have hib : i ≤ 1319 := by omega
  dsimp [R, d]
  rw [he]
  push_cast [Nat.cast_sub hib]
  have hiQ : (i : ℚ) < 330 := by exact_mod_cast hil
  have h₁ : (660 : ℚ) + (i : ℚ) ≠ 0 := by positivity
  have h₂ : (1319 : ℚ) - (i : ℚ) ≠ 0 := by
    intro hz
    linarith only [hiQ, hz]
  field_simp [h₁, h₂] <;> ring`,
        `have hpq : (p : ℚ) / q = 1979 * ∑ i ∈ Finset.range 330, 1 / (d i : ℚ) :=
  Eq.trans h (Eq.trans ha (Eq.trans htail hpairs))`,
        'let D := ∏ i ∈ Finset.range 330, d i',
        'have hprime : Nat.Prime 1979 := by norm_num',
        `have hnot : ¬ 1979 ∣ D := by
  apply Prime.not_dvd_finsetProd (Nat.prime_iff.mp hprime)
  intro i hi hdiv
  have hil := Finset.mem_range.mp hi
  obtain hdiv | hdiv := (Nat.Prime.dvd_mul hprime).mp hdiv
  · have hbound := Nat.le_of_dvd (by omega : 0 < 660 + i) hdiv
    omega
  · have hbound := Nat.le_of_dvd (by omega : 0 < 1319 - i) hdiv
    omega`,
        'let other (i : ℕ) := ∏ j ∈ (Finset.range 330).erase i, d j',
        'let N := ∑ i ∈ Finset.range 330, other i',
        `have hclear : (D : ℚ) * (∑ i ∈ Finset.range 330, 1 / (d i : ℚ)) = (N : ℚ) := by
  dsimp [N]
  rw [Finset.mul_sum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hsplit : (D : ℚ) = (other i : ℚ) * (d i : ℚ) := by
    exact_mod_cast Eq.symm (Finset.prod_erase_mul _ d hi)
  rw [hsplit]
  have hdpos : 0 < (d i : ℚ) := by exact_mod_cast hd i (Finset.mem_range.mp hi)
  field_simp [ne_of_gt hdpos] <;> ring`,
        'have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hq',
        'have hmult := (div_eq_iff hq0).mp hpq',
        `have heq : (p : ℚ) * (D : ℚ) = 1979 * (q : ℚ) * (N : ℚ) := by
  calc
    _ = 1979 * (q : ℚ) * ((D : ℚ) * (∑ i ∈ Finset.range 330, 1 / (d i : ℚ))) := by
      rw [hmult]
      ring
    _ = _ := by rw [hclear]`,
        "obtain ⟨p', rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hp)",
        "obtain ⟨q', rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hq)",
        "have hnat : p' * D = 1979 * q' * N := by exact_mod_cast heq",
        "have hprod : 1979 ∣ p' * D := ⟨q' * N, by simpa only [Nat.mul_assoc] using hnat⟩",
        'have hcop := (Nat.Prime.coprime_iff_not_dvd hprime).mpr hnot',
        'exact Int.ofNat_dvd.mpr ((Nat.Coprime.dvd_mul_right hcop).mp hprod)',
      ],
    },
    {
      level: 4,
      title: 'IMO 1979, Problem 2: Coloring a pentagonal prism',
      upstream: 'Imo1979P2.imo1979_p2',
      hint: /two consecutive edges/,
      tactics: [
        'have sameOther : ∀ x y z : Bool, x ≠ z → y ≠ z → x = y := by decide',
        'have chooseColor : ∀ x y z : Bool, x ≠ y → z = x ∨ z = y := by decide',
        'have adjacent : ∀ row : Fin 5 → Bool, ∃ j, row j = row (j + 1) := by decide',
        `have constantCycle : ∀ edges : Fin 5 → Bool,
    (∀ i, edges i = edges (i + 1)) → ∀ i, edges i = edges 0 := by decide`,
        `have overlap : ∀ color (u v : Fin 5 → Bool),
    (∀ j, ¬ (color = u j ∧ u j = u (j + 1))) →
    (∀ j, ¬ (color = v j ∧ v j = v (j + 1))) →
    ∃ j, u j ≠ color ∧ v j ≠ color := by decide`,
        `have oneFace (e g : Fin 5 → Bool) (d : Fin 5 → Fin 5 → Bool)
    (he : ∀ i j, ¬ (e i = d i j ∧ d i j = d (i + 1) j))
    (hg : ∀ i j, ¬ (g j = d i j ∧ d i j = d i (j + 1))) :
    ∀ i, e i = e 0 := by
  apply constantCycle
  intro i
  by_contra hdiff
  let v := i + 1
  obtain ⟨j, hj⟩ := adjacent (d v)
  let col := d v j
  have hbase : g j ≠ col := fun h => hg v j ⟨h, hj⟩
  have avoidPair (w : Fin 5) (h₁ : d w j ≠ col) (h₂ : d w (j + 1) ≠ col) :
      False := hg w j ⟨sameOther _ _ _ hbase h₁, sameOther _ _ _ h₁ h₂⟩
  obtain h | h := chooseColor (e i) (e v) col hdiff
  · apply avoidPair i
    · intro h₁
      exact he i j ⟨Eq.trans (Eq.symm h) (Eq.symm h₁), h₁⟩
    · intro h₂
      exact he i (j + 1) ⟨Eq.trans (Eq.symm h) (Eq.symm h₂), Eq.trans h₂ hj⟩
  · apply avoidPair (v + 1)
    · intro h₁
      exact he v j ⟨Eq.symm h, Eq.symm h₁⟩
    · intro h₂
      exact he v (j + 1) ⟨Eq.trans (Eq.symm h) hj, Eq.trans (Eq.symm hj) (Eq.symm h₂)⟩`,
        'have hA := oneFace a b c ha hb',
        'have hB := oneFace b a (fun i j => c j i) (fun i j => hb j i) (fun i j => ha j i)',
        `have hAB : a 0 = b 0 := by
  by_contra hdiff
  have valid (i j : Fin 5) : ¬ (b 0 = c i j ∧ c i j = c i (j + 1)) := by
    rw [← hB j]
    exact hb i j
  obtain ⟨j, h₁, h₂⟩ := overlap (b 0) (c 0) (c 1) (valid 0) (valid 1)
  have hc₁ := sameOther (a 0) (c 0 j) (b 0) hdiff h₁
  exact ha 0 j ⟨hc₁, sameOther _ _ _ h₁ h₂⟩`,
        'exact ⟨a 0, hA, fun i => Eq.trans (hB i) (Eq.symm hAB)⟩',
      ],
    },
  ],
  CompetitionArguments: [
    {
      level: 1,
      title: 'IMO 1981, Problem 2: The average of subset minima',
      upstream: 'Imo1981P2.imo1981_p2',
      hint: /nonnegative integers below its minimum/,
      tactics: [
        'let S := (Finset.Icc 1 n).powersetCard r',
        'let T := (Finset.Icc 0 n).powersetCard (r + 1)',
        'let pairs := S.sigma (fun s => Finset.range (s.min.getD 0))',
        `have minFacts (s : Finset ℕ) (hs : s ∈ S) :
    s.min.getD 0 ∈ s ∧ ∀ x ∈ s, s.min.getD 0 ≤ x := by
  have hc := (Finset.mem_powersetCard.mp hs).2
  have hp : 0 < s.card := by omega
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty (Finset.card_pos.mp hp)
  have hval : s.min.getD 0 = m := by
    rw [hm] <;> rfl
  rw [hval]
  exact ⟨Finset.mem_of_min hm, fun x hx => Finset.min_le_of_eq hx hm⟩`,
        `have outside (s : Finset ℕ) (hs : s ∈ S) (x : ℕ) (hx : x < s.min.getD 0) :
    x ∉ s := by
  intro hxs
  exact (not_lt_of_ge ((minFacts s hs).2 x hxs)) hx`,
        `have lower (s : Finset ℕ) (hs : s ∈ S) (x y : ℕ) (hx : x < s.min.getD 0)
    (hy : y ∈ insert x s) : x ≤ y := by
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact le_rfl
  · exact le_trans (le_of_lt hx) ((minFacts s hs).2 y hy)`,
        `have hCard : pairs.card = T.card := by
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
    exact ⟨⟨s, z⟩, Finset.mem_sigma.mpr ⟨hs, Finset.mem_range.mpr hzlt⟩, Finset.insert_erase hz⟩`,
        `have hsum : ∑ s ∈ S, s.min.getD 0 = (n + 1).choose (r + 1) := by
  simpa only [pairs, T, Finset.card_sigma, Finset.card_range, Finset.card_powersetCard,
    Nat.card_Icc, Nat.sub_zero] using hCard`,
        'have hden : S.card = n.choose r := by simp [S, Finset.card_powersetCard]',
        `have hnz : ((n.choose r : ℕ) : ℚ) ≠ 0 := by
  have hne := Nat.ne_of_gt (Nat.choose_pos hrn)
  exact_mod_cast hne`,
        'have hrnz : (r : ℚ) + 1 ≠ 0 := by positivity',
        'have hbinom := Eq.symm (Nat.add_one_mul_choose_eq n r)',
        `change ((∑ s ∈ S, s.min.getD 0 : ℕ) : ℚ) /
    (S.val.map (fun s => s.min.getD 0)).card = ((n : ℚ) + 1) / ((r : ℚ) + 1)`,
        'rw [Multiset.card_map]',
        'change ((∑ s ∈ S, s.min.getD 0 : ℕ) : ℚ) / S.card = ((n : ℚ) + 1) / ((r : ℚ) + 1)',
        'rw [hsum, hden]',
        'apply (div_eq_div_iff hnz hrnz).mpr',
        'exact_mod_cast hbinom',
      ],
    },
    {
      level: 2,
      title: 'IMO 1979, Problem 6: First arrivals on an octagon',
      upstream: 'Imo1979P6.imo1979_p6',
      hint: /Split a walk at its first step/,
      tactics: [
        `let G := cycleGraph 8
let Tail (v : Fin 8) (k : ℕ) := {w : G.Walk v 4 // (4 : Fin 8) ∉ w.support.dropLast ∧ w.length = k}
let cnt (v : Fin 8) (k : ℕ) := Nat.card (Tail v k)
have finiteTail (v : Fin 8) (k : ℕ) : Finite (Tail v k) := by
  apply Finite.of_injective (f := fun (w : Tail v k) => (⟨w.1, w.2.2⟩ : {p : G.Walk v 4 // p.length = k}))
  intro p q h
  exact Subtype.ext (congrArg (fun q : {w : G.Walk v 4 // w.length = k} => q.val) h)
have adj : ∀ u v : Fin 8, G.Adj u v ↔ v = u + 1 ∨ v = u - 1 := by
  change ∀ u v : Fin 8, (cycleGraph 8).Adj u v ↔ v = u + 1 ∨ v = u - 1
  decide
have adjNe : ∀ u : Fin 8, u + 1 ≠ u - 1 := by decide
have tailCons (u v : Fin 8) (hu : u ≠ 4) (he : G.Adj u v) (w : G.Walk v 4) :
    (4 : Fin 8) ∉ (Walk.cons he w).support.dropLast ↔ (4 : Fin 8) ∉ w.support.dropLast := by
  rw [Walk.support_cons, List.dropLast_cons_of_ne_nil w.support_ne_nil]
  simp [Ne.symm hu]
have firstHop (u : Fin 8) (hu : u ≠ 4) (k : ℕ) :
    Tail u (k + 1) ≃ Σ v : {v : Fin 8 // G.Adj u v}, Tail v.val k := by
  let forward : Tail u (k + 1) → Σ v : {v : Fin 8 // G.Adj u v}, Tail v.val k := by
    rintro ⟨w, hterminal, hlen⟩
    cases w with
    | nil => simp at hlen
    | cons he w =>
      exact ⟨⟨_, he⟩, ⟨w, (tailCons u _ hu he w).mp hterminal, Nat.succ.inj hlen⟩⟩
  let backward : (Σ v : {v : Fin 8 // G.Adj u v}, Tail v.val k) → Tail u (k + 1) := by
    rintro ⟨⟨v, he⟩, ⟨w, hterminal, hlen⟩⟩
    exact ⟨Walk.cons he w, (tailCons u v hu he w).mpr hterminal, congrArg Nat.succ hlen⟩
  refine ⟨forward, backward, ?_, ?_⟩
  · rintro ⟨w, hterminal, hlen⟩
    cases w with
    | nil => simp at hlen
    | cons he w => rfl
  · rintro ⟨⟨v, he⟩, ⟨w, hterminal, hlen⟩⟩
    rfl
have hop (u : Fin 8) (hu : u ≠ 4) (k : ℕ) :
    cnt u (k + 1) = cnt (u + 1) k + cnt (u - 1) k := by
  let N := {v : Fin 8 // G.Adj u v}
  letI : Fintype N := Fintype.ofFinite _
  letI (v : N) : Finite (Tail v.val k) := finiteTail _ _
  have hc := Nat.card_congr (firstHop u hu k)
  rw [Nat.card_sigma] at hc
  change cnt u (k + 1) = ∑ v : N, cnt v.val k at hc
  have hImage : (Finset.univ.image (fun v : N => v.val)) = {u + 1, u - 1} := by
    ext v
    simp [N, adj]
  have hsum : (∑ v : N, cnt v.val k) =
      ∑ v ∈ (Finset.univ.image (fun v : N => v.val)), cnt v k := by
    rw [Finset.sum_image]
    intro v _ w _ he
    exact Subtype.ext he
  rw [hsum, hImage] at hc
  simpa [Finset.sum_insert, adjNe u] using hc
have stop (k : ℕ) : cnt 4 (k + 1) = 0 := by
  apply Nat.card_eq_zero.mpr
  left
  constructor
  rintro ⟨w, ht, hl⟩
  cases w with
  | nil => simp at hl
  | cons he w =>
    rw [Walk.support_cons, List.dropLast_cons_of_ne_nil w.support_ne_nil] at ht
    exact ht List.mem_cons_self
have zeroOther (u : Fin 8) (hu : u ≠ 4) : cnt u 0 = 0 := by
  apply Nat.card_eq_zero.mpr
  left
  constructor
  rintro ⟨w, ht, hl⟩
  cases w with
  | nil => exact hu rfl
  | cons he w => simp at hl
have zeroDest : cnt 4 0 = 1 := by
  letI : Nonempty (Tail 4 0) := ⟨⟨Walk.nil, by simp, rfl⟩⟩
  have nilOnly (w : Tail 4 0) : w.val = Walk.nil := by
    obtain ⟨w, ht, hl⟩ := w
    cases w with
    | nil => rfl
    | cons he w => simp at hl
  letI : Subsingleton (Tail 4 0) := ⟨fun x y => Subtype.ext ((nilOnly x).trans (Eq.symm (nilOnly y)))⟩
  exact Nat.card_unique
have step0 (k : ℕ) : cnt 0 (k + 1) = cnt 1 k + cnt 7 k := hop 0 (by decide) k
have step1 (k : ℕ) : cnt 1 (k + 1) = cnt 2 k + cnt 0 k := hop 1 (by decide) k
have step2 (k : ℕ) : cnt 2 (k + 1) = cnt 3 k + cnt 1 k := hop 2 (by decide) k
have step3 (k : ℕ) : cnt 3 (k + 1) = cnt 4 k + cnt 2 k := hop 3 (by decide) k
have step5 (k : ℕ) : cnt 5 (k + 1) = cnt 6 k + cnt 4 k := hop 5 (by decide) k
have step6 (k : ℕ) : cnt 6 (k + 1) = cnt 7 k + cnt 5 k := hop 6 (by decide) k
have step7 (k : ℕ) : cnt 7 (k + 1) = cnt 0 k + cnt 6 k := hop 7 (by decide) k`,
        `have mirror (k : ℕ) : cnt 1 k = cnt 7 k ∧ cnt 2 k = cnt 6 k ∧ cnt 3 k = cnt 5 k := by
  induction k with
  | zero =>
    rw [zeroOther 1 (by decide), zeroOther 7 (by decide), zeroOther 2 (by decide),
      zeroOther 6 (by decide), zeroOther 3 (by decide), zeroOther 5 (by decide)]
    exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    have one := step1 k
    have two := step2 k
    have three := step3 k
    have five := step5 k
    have six := step6 k
    have seven := step7 k
    exact ⟨by omega, by omega, by omega⟩
have recA (k : ℕ) : cnt 0 (k + 2) = 2 * cnt 0 k + 2 * cnt 2 k := by
  have h0 : cnt 0 (k + 2) = cnt 1 (k + 1) + cnt 7 (k + 1) := step0 (k + 1)
  rw [h0, step1 k, step7 k, ← (mirror k).2.1]
  omega
have recB (k : ℕ) (hk : 0 < k) : cnt 2 (k + 2) = cnt 0 k + 2 * cnt 2 k := by
  have h2 : cnt 2 (k + 2) = cnt 3 (k + 1) + cnt 1 (k + 1) := step2 (k + 1)
  have h4 : cnt 4 k = 0 := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    exact stop l
  rw [h2, step3 k, step1 k, h4]
  omega
have baseA : cnt 0 2 = 0 := by
  have h := recA 0
  rw [zeroOther 0 (by decide), zeroOther 2 (by decide)] at h
  exact h
have baseB : cnt 2 2 = 1 := by
  have h2 : cnt 2 2 = cnt 3 1 + cnt 1 1 := step2 1
  rw [h2, step3 0, step1 0, zeroDest, zeroOther 0 (by decide), zeroOther 2 (by decide)] <;> decide
let t := Real.sqrt 2
have ht : t ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
have hsq : t ^ 2 = 2 := Real.sq_sqrt (by norm_num)
have hinv : (1 : ℝ) / t = t / 2 := by
  apply (div_eq_div_iff ht (by norm_num)).mpr
  nlinarith only [hsq]
have updateA (x y : ℝ) :
    2 * ((x - y) / t) + 2 * ((x + y) / 2) = ((2 + t) * x - (2 - t) * y) / t := by
  field_simp [ht] <;> ring
have updateB (x y : ℝ) :
    (x - y) / t + 2 * ((x + y) / 2) = ((2 + t) * x + (2 - t) * y) / 2 := by
  calc
    (x - y) / t + 2 * ((x + y) / 2) = (x - y) * (1 / t) + (x + y) := by ring
    _ = ((2 + t) * x + (2 - t) * y) / 2 := by rw [hinv]; ring`,
        `have closed (k : ℕ) :
    (cnt 0 (2 * (k + 1)) : ℝ) = ((2 + t) ^ k - (2 - t) ^ k) / t ∧
    (cnt 2 (2 * (k + 1)) : ℝ) = ((2 + t) ^ k + (2 - t) ^ k) / 2 := by
  induction k with
  | zero => norm_num [baseA, baseB]
  | succ k ih =>
    have hk : 2 * (k + 1) > 0 := by omega
    have he : 2 * (k + 1 + 1) = 2 * (k + 1) + 2 := by omega
    constructor
    · rw [he, recA, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ih.1, ih.2, pow_succ, pow_succ]
      simpa only [Nat.cast_ofNat, mul_comm] using updateA ((2 + t) ^ k) ((2 - t) ^ k)
    · rw [he, recB _ hk, Nat.cast_add, Nat.cast_mul, ih.1, ih.2, pow_succ, pow_succ]
      simpa only [Nat.cast_ofNat, mul_comm] using updateB ((2 + t) ^ k) ((2 - t) ^ k)
have edgeParity : ∀ u v : Fin 8, v = u + 1 ∨ v = u - 1 →
    (u.val + v.val) % 2 = 1 := by decide
have parity {u v : Fin 8} (w : G.Walk u v) :
    w.length % 2 = (u.val + v.val) % 2 := by
  induction w with
  | nil =>
    simp only [Walk.length_nil]
    omega
  | @cons u x v he w ih =>
    have hEdge := edgeParity u x ((adj u x).mp he)
    simp only [Walk.length_cons]
    omega`,
        `change cnt 0 (2 * n - 1) = 0 ∧ (cnt 0 (2 * n) : ℝ) = ((2 + t) ^ (n - 1) - (2 - t) ^ (n - 1)) / t
constructor
· apply Nat.card_eq_zero.mpr
  left
  constructor
  intro w
  have hEven := parity w.val
  change w.val.length % 2 = 0 at hEven
  have hl := w.2.2
  change w.val.length = 2 * n - 1 at hl
  omega`,
        `· have h := (closed (n - 1)).1
  have he : n - 1 + 1 = n := by omega
  rw [he] at h
  exact h`,
      ],
    },
  ],
  RootsAndCongruences: [
    {
      level: 1,
      title: 'Bulgaria 1998, Problem 3: A positive function forced too low',
      upstream: 'Bulgaria1998P3.bulgaria1998_p3',
      hint: /halve the function value/,
      tactics: [
        `have decrease (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : f (x + y) < f x := by
  have main := hf x y hx hy
  have extra := mul_pos (hpos (x + y) (add_pos hx hy)) hy
  have bound : f x * f (x + y) < f x * f x := by linarith only [main, extra]
  exact (mul_lt_mul_iff_right₀ (hpos x hx)).mp bound`,
        `have half (x y : ℝ) (hx : 0 < x) (hxy : f x ≤ y) : f (x + y) ≤ f x / 2 := by
  have hfx := hpos x hx
  have hy := lt_of_lt_of_le hfx hxy
  have main := hf x y hx hy
  have hsum := add_le_add_left hxy (f x)
  have compare := mul_le_mul_of_nonneg_left hsum (hpos (x + y) (add_pos hx hy)).le
  have bound : f x * (2 * f (x + y)) ≤ f x * f x := by linarith only [main, compare]
  have doubled := (mul_le_mul_iff_right₀ hfx).mp bound
  linarith only [doubled]`,
        'let M := f 1',
        'have Mpos : 0 < M := hpos 1 zero_lt_one',
        'have halfPos : (0 : ℝ) < 1 / 2 := by norm_num',
        'have halfLt : (1 : ℝ) / 2 < 1 := by norm_num',
        'let r (n : ℕ) := M * (1 / 2 : ℝ) ^ n',
        'let t (n : ℕ) := 1 + 2 * M - 2 * r n',
        'have rpos (n : ℕ) : 0 < r n := mul_pos Mpos (pow_pos halfPos n)',
        `have rstep (n : ℕ) : r (n + 1) = r n / 2 := by
  dsimp [r]
  rw [pow_succ]
  ring`,
        `have rle (n : ℕ) : r n ≤ M := by
  induction n with
  | zero => simp [r]
  | succ n ih =>
    rw [rstep]
    linarith only [ih, rpos n]`,
        `have tpos (n : ℕ) : 0 < t n := by
  dsimp [t]
  linarith only [rle n]`,
        `have tstep (n : ℕ) : t (n + 1) = t n + r n := by
  dsimp [t]
  rw [rstep]
  ring`,
        `have small (n : ℕ) : f (t n) ≤ r n := by
  induction n with
  | zero => simp [t, r, M]
  | succ n ih =>
    rw [tstep, rstep]
    have h := half (t n) (r n) (tpos n) ih
    linarith only [h, ih]`,
        'let q := 1 + 2 * M',
        `have qpos : 0 < q := by
  dsimp [q]
  linarith only [Mpos]`,
        `have lower (n : ℕ) : f q < r n := by
  have increment : 0 < 2 * r n := by linarith only [rpos n]
  have point : t n + 2 * r n = q := by
    dsimp [t, q]
    ring
  have h := decrease (t n) (2 * r n) (tpos n) increment
  rw [point] at h
  exact lt_of_lt_of_le h (small n)`,
        'obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (hpos q qpos) Mpos) halfLt',
        'have bound := (lt_div_iff₀ Mpos).mp hn',
        `have contradiction : r n < f q := by
  dsimp [r]
  linarith only [bound]`,
        'exact (lt_asymm contradiction) (lower n)',
      ],
    },
    {
      level: 2,
      title: 'IMO 1976, Problem 2: All fixed points are real and simple',
      upstream: 'Imo1976P2.imo1976_p2',
      hint: /twice the cosine of an angle/,
      tactics: [
        'classical',
        `have firstDegree : ((Polynomial.X ^ 2 - 2 : Polynomial ℝ)).natDegree = 2 := by
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · simp [Polynomial.natDegree_pow, Polynomial.natDegree_X]
  · norm_num [Polynomial.natDegree_pow, Polynomial.natDegree_X, ← Polynomial.C_ofNat,
      Polynomial.natDegree_C]`,
        `have iterateDegree (k : ℕ) : (imo1976Iterate (k + 1)).natDegree = 2 ^ (k + 1) := by
  induction k with
  | zero =>
    change ((Polynomial.X ^ 2 - 2 : Polynomial ℝ)).natDegree = 2 ^ 1
    simpa only [pow_one] using firstDegree
  | succ k ih =>
    change (((Polynomial.X ^ 2 - 2 : Polynomial ℝ)).comp (imo1976Iterate (k + 1))).natDegree = 2 ^ (k + 2)
    rw [Polynomial.natDegree_comp, firstDegree, ih, pow_succ' (2 : ℕ) (k + 1)]`,
        `have iterateValue (k : ℕ) (θ : ℝ) :
    (imo1976Iterate (k + 1)).eval (2 * Real.cos θ) =
      2 * Real.cos ((2 : ℝ) ^ (k + 1) * θ) := by
  induction k with
  | zero =>
    change ((Polynomial.X ^ 2 - 2 : Polynomial ℝ)).eval (2 * Real.cos θ) =
      2 * Real.cos ((2 : ℝ) ^ 1 * θ)
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_ofNat, pow_one, Real.cos_two_mul]
    ring
  | succ k ih =>
    change (((Polynomial.X ^ 2 - 2 : Polynomial ℝ)).comp (imo1976Iterate (k + 1))).eval
      (2 * Real.cos θ) = 2 * Real.cos ((2 : ℝ) ^ (k + 2) * θ)
    rw [Polynomial.eval_comp, ih]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    rw [pow_succ' (2 : ℝ) (k + 1), mul_assoc, Real.cos_two_mul]
    ring`,
        'obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt npos)',
        'let m : ℕ := 2 ^ k',
        'let d : ℝ := 2 * (m : ℝ)',
        'have mpos : 0 < m := pow_pos (by decide) k',
        'have mone : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast mpos',
        'have minusPos : 0 < d - 1 := by dsimp [d]; linarith only [mone]',
        'have plusPos : 0 < d + 1 := by dsimp [d]; linarith only [mone]',
        'have twoPi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos',
        'let lo (i : Fin m) := 2 * Real.pi * (i.val : ℝ) / (d - 1)',
        'let hi (i : Fin m) := 2 * Real.pi * ((i.val : ℝ) + 1) / (d + 1)',
        `have indexBound (i : Fin m) : (i.val : ℝ) + 1 ≤ m := by
  exact_mod_cast Nat.succ_le_of_lt i.isLt`,
        `have loLt : StrictMono lo := by
  intro i j h
  have hcast : (i.val : ℝ) < j.val := Nat.cast_lt.mpr h
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hcast twoPi) minusPos`,
        `have hiLt : StrictMono hi := by
  intro i j h
  have hcast : (i.val : ℝ) < j.val := Nat.cast_lt.mpr h
  have shifted : (i.val : ℝ) + 1 < (j.val : ℝ) + 1 := by linarith only [hcast]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left shifted twoPi) plusPos`,
        `have loBeforeHi (i : Fin m) : lo i < hi i := by
  have gap : 2 * (i.val : ℝ) < d - 1 := by
    dsimp [d]
    linarith only [indexBound i]
  have cross : (i.val : ℝ) * (d + 1) < ((i.val : ℝ) + 1) * (d - 1) := by
    linarith only [gap]
  apply (div_lt_div_iff₀ minusPos plusPos).mpr
  linarith only [mul_lt_mul_of_pos_left cross twoPi]`,
        `have different (i j : Fin m) : lo i ≠ hi j := by
  rcases le_or_gt i j with h | h
  · exact (lt_of_le_of_lt (loLt.monotone h) (loBeforeHi j)).ne
  · have index : (j.val : ℝ) + 1 ≤ i.val := by
      exact_mod_cast Nat.succ_le_of_lt h
    have positive : 0 < 2 * Real.pi * ((j.val : ℝ) + 1) := by
      apply mul_pos twoPi
      linarith only [Nat.cast_nonneg (α := ℝ) j.val]
    have denominators : d - 1 < d + 1 := by linarith
    have first : hi j < 2 * Real.pi * ((j.val : ℝ) + 1) / (d - 1) :=
      div_lt_div_of_pos_left positive minusPos denominators
    have second : 2 * Real.pi * ((j.val : ℝ) + 1) / (d - 1) ≤ lo i :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left index twoPi.le) minusPos.le
    exact ne_of_gt (lt_of_lt_of_le first second)`,
        `have loMem (i : Fin m) : lo i ∈ Set.Icc 0 Real.pi := by
  refine ⟨div_nonneg (mul_nonneg twoPi.le (Nat.cast_nonneg _)) minusPos.le, ?_⟩
  apply (div_le_iff₀ minusPos).mpr
  have h : 2 * (i.val : ℝ) ≤ d - 1 := by
    dsimp [d]
    linarith only [indexBound i]
  linarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le]`,
        `have hiMem (i : Fin m) : hi i ∈ Set.Icc 0 Real.pi := by
  have nonnegative : 0 ≤ (i.val : ℝ) + 1 := by
    linarith only [Nat.cast_nonneg (α := ℝ) i.val]
  refine ⟨div_nonneg (mul_nonneg twoPi.le nonnegative) plusPos.le, ?_⟩
  apply (div_le_iff₀ plusPos).mpr
  have h : 2 * ((i.val : ℝ) + 1) ≤ d + 1 := by
    dsimp [d]
    linarith only [indexBound i]
  linarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le]`,
        `have loPeriodic (i : Fin m) : Real.cos (d * lo i) = Real.cos (lo i) := by
  have argument : d * lo i = lo i + (i.val : ℝ) * (2 * Real.pi) := by
    dsimp [lo]
    field_simp [minusPos.ne'] <;> ring
  rw [argument, Real.cos_add_nat_mul_two_pi]`,
        `have hiPeriodic (i : Fin m) : Real.cos (d * hi i) = Real.cos (hi i) := by
  have argument : d * hi i = -hi i + ((i.val + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
    dsimp [hi]
    push_cast
    field_simp [plusPos.ne'] <;> ring
  rw [argument, Real.cos_add_nat_mul_two_pi, Real.cos_neg]`,
        'let θ (x : Fin m × Bool) := cond x.2 (hi x.1) (lo x.1)',
        `have θmem (x : Fin m × Bool) : θ x ∈ Set.Icc 0 Real.pi := by
  obtain ⟨i, b⟩ := x
  cases b with
  | false => exact loMem i
  | true => exact hiMem i`,
        `have θperiod (x : Fin m × Bool) : Real.cos (d * θ x) = Real.cos (θ x) := by
  obtain ⟨i, b⟩ := x
  cases b with
  | false => exact loPeriodic i
  | true => exact hiPeriodic i`,
        `have θinjective : Function.Injective θ := by
  intro x y eq
  obtain ⟨i, b⟩ := x
  obtain ⟨j, c⟩ := y
  cases b <;> cases c
  · have same : i = j := loLt.injective eq
    rw [same]
  · exact (different i j eq).elim
  · exact (different j i eq.symm).elim
  · have same : i = j := hiLt.injective eq
    rw [same]`,
        'let Q := imo1976Iterate (k + 1) - Polynomial.X',
        `have degree : Q.natDegree = 2 ^ (k + 1) := by
  dsimp [Q]
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · exact iterateDegree k
  · rw [Polynomial.natDegree_X, iterateDegree k, pow_succ']
    omega`,
        `have qNe : Q ≠ 0 := by
  intro h
  rw [h, Polynomial.natDegree_zero, pow_succ'] at degree
  omega`,
        `have dEq : (2 : ℝ) ^ (k + 1) = d := by
  dsimp [d, m]
  push_cast
  rw [pow_succ']`,
        'let realRoot (x : Fin m × Bool) := 2 * Real.cos (θ x)',
        `have realInj : Function.Injective realRoot := by
  intro x y eq
  apply θinjective
  apply Real.strictAntiOn_cos.injOn (θmem x) (θmem y)
  dsimp [realRoot] at eq
  linarith only [eq]`,
        `have realIsRoot (x : Fin m × Bool) : Q.IsRoot (realRoot x) := by
  rw [Polynomial.IsRoot.def]
  dsimp [Q, realRoot]
  rw [Polynomial.eval_sub, Polynomial.eval_X, iterateValue k, dEq, θperiod, sub_self]`,
        'let complexRoot (x : Fin m × Bool) : ℂ := (realRoot x : ℂ)',
        `have complexInj : Function.Injective complexRoot :=
  fun _ _ h => realInj (Complex.ofReal_injective h)`,
        'let R := Finset.univ.image complexRoot',
        `have count : R.card = 2 ^ (k + 1) := by
  dsimp [R]
  rw [Finset.card_image_of_injective _ complexInj, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, pow_succ']
  exact Nat.mul_comm _ _`,
        `have fromR (z : ℂ) (hz : z ∈ R.val) : ∃ x, z = complexRoot x := by
  rw [Finset.mem_val] at hz
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hz
  exact ⟨x, hx.symm⟩`,
        `have contained : R.val ≤ Q.aroots ℂ := by
  rw [Multiset.le_iff_subset (Finset.nodup R)]
  intro z hz
  obtain ⟨x, rfl⟩ := fromR z hz
  apply Polynomial.mem_aroots.mpr
  refine ⟨qNe, ?_⟩
  dsimp [complexRoot]
  rw [← Complex.coe_algebraMap, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
  have h := realIsRoot x
  rw [Polynomial.IsRoot.def] at h
  rw [h, map_zero]`,
        `have oppositeCount : (Q.aroots ℂ).card ≤ R.val.card := by
  rw [IsAlgClosed.card_aroots_eq_natDegree, degree, Finset.card_val, count]`,
        'have roots : R.val = Q.aroots ℂ := Multiset.eq_of_le_of_card_le contained oppositeCount',
        'change (∀ r : ℂ, r ∈ Q.aroots ℂ → r.im = 0) ∧ (Q.aroots ℂ).Nodup',
        'rw [← roots]',
        'refine ⟨?_, Finset.nodup R⟩',
        'intro z hz',
        'obtain ⟨x, rfl⟩ := fromR z hz',
        'exact Complex.ofReal_im _',
      ],
    },
  ],
  ReciprocalSums: [
    {
      level: 1,
      title: 'Canada 1998, Problem 3: Odd and even reciprocals',
      upstream: 'Canada1998P3.canada1998_p3',
      hint: /Compare the two sums before dividing/,
      tactics: [
        'let e (i : ℕ) : ℝ := 1 / (2 * (i : ℝ) + 2)',
        'let o (i : ℕ) : ℝ := 1 / (2 * (i : ℝ) + 1)',
        `have he (i : ℕ) : e i ≤ 1 / 2 := by
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hden : (2 : ℝ) ≤ 2 * (i : ℝ) + 2 := by linarith only [hi]
  exact one_div_le_one_div_of_le (by norm_num) hden`,
        `have ho (i : ℕ) : e i ≤ o i := by
  have hden : (2 : ℝ) * i + 1 ≤ 2 * i + 2 := by linarith
  exact one_div_le_one_div_of_le (by positivity) hden`,
        `have hev : (∑ i ∈ Finset.range n, e i) < ∑ _i ∈ Finset.range n, (1 / 2 : ℝ) := by
  refine Finset.sum_lt_sum (fun i _ => he i) ?_
  exact ⟨1, Finset.mem_range.mpr (by omega), by norm_num [e]⟩`,
        'simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hev',
        'have hhead : o 0 - e 0 = 1 / 2 := by norm_num [o, e]',
        `have hgap : (1 / 2 : ℝ) ≤ ∑ i ∈ Finset.range n, (o i - e i) := by
  rw [← hhead]
  exact Finset.single_le_sum (fun i _ => sub_nonneg.mpr (ho i))
    (Finset.mem_range.mpr (by omega))`,
        'rw [Finset.sum_sub_distrib] at hgap',
        'have hnNat : 0 < n := by omega',
        'have hnReal : (0 : ℝ) < n := Nat.cast_pos.mpr hnNat',
        'have hnNext : (0 : ℝ) < (n : ℝ) + 1 := by positivity',
        'have hscaled := mul_le_mul_of_nonneg_left hgap (le_of_lt hnReal)',
        `have cross (m x y : ℝ) (h : x < m * (y - x)) : x * (m + 1) < y * m := by
  nlinarith only [h]`,
        `change (1 / (n : ℝ)) * (∑ i ∈ Finset.range n, e i) <
  (1 / ((n : ℝ) + 1)) * (∑ i ∈ Finset.range n, o i)`,
        'rw [one_div_mul_eq_div, one_div_mul_eq_div, div_lt_div_iff₀ hnReal hnNext]',
        'exact cross _ _ _ (lt_of_lt_of_le hev hscaled)',
      ],
    },
  ],
  OlympiadFoundations: [
    {
      level: 1,
      title: 'IMO 1967, Problem 3: Divisibility of consecutive blocks',
      upstream: 'Imo1967P3.imo1967_p3',
      hint: /consecutive blocks/,
      tactics: [
        `have hshift (f : ℕ → ℤ) : (∏ i ∈ Finset.Icc 1 n, f i) =
    ∏ i ∈ Finset.range n, f (i + 1) := by
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.prod_Ico_eq_prod_range]
  simp [Nat.add_comm]`,
        'simp_rw [hshift]',
        `have hshiftedFactorial : (∏ i ∈ Finset.range n, (i + 1 + 1)) = (n + 1).factorial := by
  rw [← Finset.prod_range_add_one_eq_factorial, Finset.prod_range_succ']
  simp`,
        `have hdenNat : (∏ i ∈ Finset.range n, c (i + 1)) = n.factorial * (n + 1).factorial := by
  simp_rw [hc]
  rw [Finset.prod_mul_distrib, Finset.prod_range_add_one_eq_factorial, hshiftedFactorial]`,
        `have hden : (∏ i ∈ Finset.range n, (c (i + 1) : ℤ)) =
    (n.factorial : ℤ) * ((n + 1).factorial : ℤ) := by
  rw [← Nat.cast_prod, ← Nat.cast_mul, hdenNat]`,
        'rw [hden]',
        'let p := k + m + 1',
        `have hnum :
    (∏ i ∈ Finset.range n, ((c (m + (i + 1)) : ℤ) - (c k : ℤ))) =
      (∏ i ∈ Finset.range n, ((m : ℤ) + ((i : ℤ) + 1) - k)) *
        ∏ i ∈ Finset.range n, ((p + (i + 1) : ℕ) : ℤ) := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [hc, Nat.cast_mul, Nat.cast_add, Nat.cast_one, p]
  ring`,
        'rw [hnum]',
        `have hblock (t len : ℕ) : len.factorial ∣ ∏ i ∈ Finset.range len, (t + i) := by
  rw [← Nat.ascFactorial_eq_prod_range]
  exact Nat.factorial_dvd_ascFactorial t len`,
        `have hfull : (n + 1).factorial ∣ p * (∏ i ∈ Finset.range n, (p + (i + 1))) := by
  have h := hblock p (n + 1)
  rw [Finset.prod_range_succ'] at h
  simpa only [Nat.add_zero, Nat.mul_comm] using h`,
        'have hcop : (n + 1).factorial.Coprime p := Nat.Coprime.symm (hp.coprime_factorial_of_lt hn)',
        `have hplus : ((n + 1).factorial : ℤ) ∣ ∏ i ∈ Finset.range n, ((p + (i + 1) : ℕ) : ℤ) := by
  rw [← Nat.cast_prod]
  exact_mod_cast hcop.dvd_of_dvd_mul_left hfull`,
        `have hminus : (n.factorial : ℤ) ∣
    ∏ i ∈ Finset.range n, ((m : ℤ) + ((i : ℤ) + 1) - k) := by
  by_cases hkm : k ≤ m
  · have hterm (i : ℕ) : (m : ℤ) + ((i : ℤ) + 1) - k =
        ((m - k + 1 + i : ℕ) : ℤ) := by
      simp only [Nat.cast_add, Nat.cast_sub hkm, Nat.cast_one]
      ring
    simp_rw [hterm]
    rw [← Nat.cast_prod]
    exact_mod_cast hblock (m - k + 1) n
  by_cases hkn : k ≤ m + n
  · let j := k - m - 1
    have hj : j ∈ Finset.range n := Finset.mem_range.mpr (by dsimp [j]; omega)
    have hindex : m + (j + 1) = k := by dsimp [j]; omega
    have hindexCast : (m : ℤ) + ((j : ℤ) + 1) = (k : ℤ) := by exact_mod_cast hindex
    have hz : (∏ i ∈ Finset.range n, ((m : ℤ) + ((i : ℤ) + 1) - k)) = 0 :=
      Finset.prod_eq_zero_iff.mpr ⟨j, hj, sub_eq_zero.mpr hindexCast⟩
    rw [hz]
    exact dvd_zero _
  let t := k - (m + 1)
  have hneg :
      (∏ i ∈ Finset.range n, ((m : ℤ) + ((i : ℤ) + 1) - k)) =
        (∏ i ∈ Finset.range n, ((t - i : ℕ) : ℤ)) *
          ∏ _i ∈ Finset.range n, (-1 : ℤ) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hbound : m + (i + 1) ≤ k := by omega
    have ht : t - i = k - (m + (i + 1)) := by dsimp [t]; omega
    simp only [ht, Nat.cast_sub hbound, Nat.cast_add, Nat.cast_one]
    ring
  have hdesc : (n.factorial : ℤ) ∣ ∏ i ∈ Finset.range n, ((t - i : ℕ) : ℤ) := by
    rw [← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range]
    exact_mod_cast Nat.factorial_dvd_descFactorial t n
  rw [hneg]
  exact hdesc.mul_right _`,
        'exact mul_dvd_mul hminus hplus',
      ],
    },
    {
      level: 2,
      title: 'IMO 1968, Problem 3: Counting quadratic cycles',
      upstream: 'Imo1968P3.imo1968_p3',
      hint: /sum of squares/,
      tactics: [
        'let f (z : ℝ) := a * z^2 + (b - 1) * z + c',
        `have hsum (x : ℕ → ℝ) (hx : x ∈ olympiadQuadraticCycles n a b c) :
    ∑ i ∈ Finset.range (n + 1), f (x i) = 0 := by
  have hrotate :
      (∑ i ∈ Finset.range (n + 1), (a * (x i)^2 + b * x i + c)) =
        ∑ i ∈ Finset.range (n + 1), x i := by
    calc
      _ = (∑ i ∈ Finset.range n, (a * (x i)^2 + b * x i + c)) + x 0 := by
        rw [Finset.sum_range_succ, hx.2.1]
      _ = (∑ i ∈ Finset.range n, x (i + 1)) + x 0 := by
        congr 1
        exact Finset.sum_congr rfl fun i hi => hx.1 i (Finset.mem_range.mp hi)
      _ = _ := Eq.symm (Finset.sum_range_succ' x n)
  have hdiff (z : ℝ) : f z = (a * z^2 + b * z + c) - z := by
    dsimp [f]
    ring
  simp_rw [hdiff]
  rw [Finset.sum_sub_distrib, hrotate, sub_self]`,
        `have hidentity (z : ℝ) :
    (2 * a * z + (b - 1))^2 = 4 * a * f z + discrim a (b - 1) c := by
  dsimp [f, discrim]
  ring`,
        `have hsquares (x : ℕ → ℝ) (hx : x ∈ olympiadQuadraticCycles n a b c) :
    (∑ i ∈ Finset.range (n + 1), (2 * a * x i + (b - 1))^2) =
      ∑ _i ∈ Finset.range (n + 1), discrim a (b - 1) c := by
  simp_rw [hidentity]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum x hx] <;> simp`,
        'let center (s : ℝ) := (s - (b - 1)) / (2 * a)',
        `have hcenter (s : ℝ) : 2 * a * center s + (b - 1) = s := by
  dsimp [center]
  field_simp [ha] <;> ring`,
        `have hroot (s : ℝ) (hs : s^2 = discrim a (b - 1) c) : f (center s) = 0 := by
  have h := hidentity (center s)
  rw [hcenter, hs] at h
  have hmul : 4 * a * f (center s) = 0 := by linarith only [h]
  exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) ha)`,
        'let point (z : ℝ) : ℕ → ℝ := fun i => if i ≤ n then z else 0',
        `have hpoint (z : ℝ) (hz : f z = 0) : point z ∈ olympiadQuadraticCycles n a b c := by
  have hfixed : a * z^2 + b * z + c = z := by
    dsimp [f] at hz
    linarith only [hz]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hnext : i + 1 ≤ n := by omega
    simp only [point, if_pos (le_of_lt hi), if_pos hnext, hfixed]
  · simp only [point, if_pos le_rfl, if_pos (Nat.zero_le n), hfixed]
  · intro i hi
    exact if_neg (not_le.mpr hi)`,
        'constructor',
        `· intro hd
  apply Cardinal.mk_set_eq_zero_iff.mpr
  apply Set.subset_empty_iff.mp
  intro x hx
  have hneg : (∑ _i ∈ Finset.range (n + 1), discrim a (b - 1) c) <
      ∑ _i ∈ Finset.range (n + 1), (0 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty Finset.nonempty_range_add_one fun _ _ => hd
  rw [← hsquares x hx, Finset.sum_const_zero] at hneg
  exfalso
  exact (not_lt_of_ge (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hneg`,
        'constructor',
        `· intro hd
  have hz : point (center 0) ∈ olympiadQuadraticCycles n a b c :=
    hpoint _ (hroot 0 (by norm_num [hd]))
  have hunique (x : ℕ → ℝ) (hx : x ∈ olympiadQuadraticCycles n a b c) :
      x = point (center 0) := by
    have hs : ∑ i ∈ Finset.range (n + 1), (2 * a * x i + (b - 1))^2 = 0 := by
      simpa only [hd, Finset.sum_const_zero] using hsquares x hx
    funext i
    by_cases hi : i ≤ n
    · have hm : i ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum (fun j (_ : j ∈ Finset.range (n + 1)) =>
        sq_nonneg (2 * a * x j + (b - 1))) hm
      rw [hs] at hle
      have hz' := le_antisymm hle (sq_nonneg (2 * a * x i + (b - 1)))
      rw [pow_two] at hz'
      have hxzero := mul_self_eq_zero.mp hz'
      have heq : (2 * a) * (x i - center 0) = 0 := by
        calc
          _ = (2 * a * x i + (b - 1)) - (2 * a * center 0 + (b - 1)) := by ring
          _ = 0 := by rw [hxzero, hcenter, sub_self]
      have hdif := (mul_eq_zero.mp heq).resolve_left (mul_ne_zero (by norm_num) ha)
      simpa only [point, if_pos hi] using sub_eq_zero.mp hdif
    · simpa only [point, if_neg hi] using hx.2.2 i (lt_of_not_ge hi)
  apply Cardinal.eq_one_iff_unique.mpr
  refine ⟨⟨?_⟩, ⟨⟨_, hz⟩⟩⟩
  intro x y
  exact Subtype.ext (Eq.trans (hunique x.1 x.2) (Eq.symm (hunique y.1 y.2)))`,
        'intro hd',
        'let s := Real.sqrt (discrim a (b - 1) c)',
        'have hs : s^2 = discrim a (b - 1) c := Real.sq_sqrt hd.le',
        'have hspos : 0 < s := Real.sqrt_pos.2 hd',
        'have hneg : (-s)^2 = discrim a (b - 1) c := by rw [neg_sq, hs]',
        'apply Cardinal.one_lt_iff_nontrivial.mpr',
        'refine ⟨⟨⟨_, hpoint _ (hroot s hs)⟩, ⟨_, hpoint _ (hroot (-s) hneg)⟩, ?_⟩⟩',
        'intro heq',
        'have hv := congrArg (fun x : ↥(olympiadQuadraticCycles n a b c) => x.1 0) heq',
        'change point (center s) 0 = point (center (-s)) 0 at hv',
        'simp only [point, if_pos (Nat.zero_le n)] at hv',
        'have hp := hcenter s',
        'rw [hv] at hp',
        'linarith only [hp, hcenter (-s), hspos]',
      ],
    },
    {
      level: 3,
      title: 'IMO 1973, Problem 5: A common fixed point',
      upstream: 'Imo1973P5.imo1973_p5',
      hint: /same slope/,
      tactics: [
        'classical',
        `have hsurj (f : ℝ → ℝ) (hf : f ∈ G) : Function.Surjective f := by
  obtain ⟨a, b, ha, hform⟩ := haffine f hf
  intro y
  refine ⟨(y - b) / a, ?_⟩
  rw [hform]
  field_simp [ha] <;> ring`,
        'by_cases hnon : ∃ f ∈ G, f ≠ id',
        `· obtain ⟨f, hf, hfid⟩ := hnon
  obtain ⟨x, hx⟩ := hfix f hf
  obtain ⟨a, b, ha, hf'⟩ := haffine f hf
  have ha1 : a ≠ 1 := by
    intro h
    have hb : b = 0 := by
      rw [hf', h] at hx
      linarith only [hx]
    apply hfid
    funext t
    simp only [hf', h, hb, one_mul, add_zero, id]
  have hunique (y : ℝ) (hy : f y = y) : y = x := by
    have hzero : (a - 1) * (y - x) = 0 := by
      calc
        _ = (a * y + b - y) - (a * x + b - x) := by ring
        _ = 0 := by simp only [← hf' y, ← hf' x, hy, hx, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr ha1))
  refine ⟨x, ?_⟩
  intro g hg
  obtain ⟨c, d, hc, hg'⟩ := haffine g hg
  let u := g ∘ f
  let v := f ∘ g
  have hu : u ∈ G := hcomp f hf g hg
  have hv : v ∈ G := hcomp g hg f hf
  have huv : v ∘ Function.invFun u ∈ G := hcomp _ (hinv _ hu) _ hv
  obtain ⟨z, hz⟩ := hfix _ huv
  let y := Function.invFun u z
  have hzy : v y = z := hz
  have huz : u y = z := Function.rightInverse_invFun ((hsurj g hg).comp (hsurj f hf)) z
  have hagree : f (g y) = g (f y) := hzy.trans huz.symm
  have hdiff (t : ℝ) : f (g t) - g (f t) = a * d + b - (c * b + d) := by
    rw [hg' t, hf' t, hf', hg']
    ring
  have hconst := hdiff y
  rw [hagree, sub_self] at hconst
  have hcomm := sub_eq_zero.mp ((hdiff x).trans hconst.symm)
  rw [hx] at hcomm
  exact hunique (g x) hcomm`,
        'refine ⟨0, ?_⟩',
        'intro f hf',
        `have hfid : f = id := by
  by_contra hne
  exact hnon ⟨f, hf, hne⟩`,
        'exact congrFun hfid 0',
      ],
    },
    {
      level: 4,
      title: 'IMO 1973, Problem 6: Controlled growth between neighbors',
      upstream: 'Imo1973P6.imo1973_p6',
      hint: /damping them geometrically/,
      tactics: [
        'let d (i j : ℕ) := (i - j) + (j - i)',
        'let w (i j : ℕ) := q ^ d i j',
        'let c (i : Fin n) := ∑ j : Fin n, w i j * a j',
        'let T := (1 + q) / (1 - q) * ∑ j, a j',
        'have hq0 : 0 < q := hq.1',
        'have hq1 : q < 1 := hq.2',
        'have hden : 0 < 1 - q := sub_pos.mpr hq1',
        'have hwpos (i j : ℕ) : 0 < w i j := pow_pos hq0 _',
        `have hmajor (i : Fin n) : a i ≤ c i := by
  have hi := Finset.single_le_sum
    (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) =>
      (mul_pos (hwpos i j) (ha j)).le) (Finset.mem_univ i)
  simpa only [c, w, d, Nat.sub_self, Nat.add_zero, pow_zero, one_mul] using hi`,
        `have hgeom (t : ℕ) : (1 - q) * (∑ k ∈ Finset.range t, q ^ (k + 1)) =
    q - q ^ (t + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ q (t + 1)]
    ring`,
        `have htail (t : ℕ) : (∑ k ∈ Finset.range t, q ^ (k + 1)) < q / (1 - q) := by
  apply (lt_div_iff₀ hden).mpr
  rw [mul_comm, hgeom]
  exact sub_lt_self _ (pow_pos hq0 _)`,
        `have hcolumn (j : Fin n) : (∑ i : Fin n, w i j) < (1 + q) / (1 - q) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => w i j)]
  let v := (j : ℕ)
  have hsplit : v + 1 + (n - (v + 1)) = n := by
    have hj := j.isLt
    dsimp [v]
    omega
  have hleft : (∑ i ∈ Finset.range (v + 1), w i v) =
      (∑ i ∈ Finset.range v, q ^ (i + 1)) + 1 := by
    calc
      _ = ∑ i ∈ Finset.range (v + 1), q ^ (v - i) := by
        apply Finset.sum_congr rfl
        intro i hi
        have h := Finset.mem_range.mp hi
        have hz : d i v = v - i := by dsimp [d]; omega
        simp only [w, hz]
      _ = ∑ i ∈ Finset.range (v + 1), q ^ i := by
        simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect (fun i => q ^ i) (v + 1)
      _ = _ := by rw [Finset.sum_range_succ', pow_zero]
  have hright : (∑ i ∈ Finset.range (n - (v + 1)), w (v + 1 + i) v) =
      ∑ i ∈ Finset.range (n - (v + 1)), q ^ (i + 1) := by
    apply Finset.sum_congr rfl
    intro i _
    have h : d (v + 1 + i) v = i + 1 := by dsimp [d]; omega
    simp only [w, h]
  change (∑ i ∈ Finset.range n, w i v) < _
  rw [← hsplit, Finset.sum_range_add, hleft, hright]
  have heq : q / (1 - q) + 1 + q / (1 - q) = (1 + q) / (1 - q) := by
    field_simp [hden.ne'] <;> ring
  rw [← heq]
  linarith only [htail v, htail (n - (v + 1))]`,
        `have htotal : (∑ i, c i) < T := by
  have hsum : (∑ i, c i) = ∑ j : Fin n, (∑ i : Fin n, w i j) * a j := by
    dsimp [c]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]
  rw [hsum]
  dsimp [T]
  rw [Finset.mul_sum]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact Finset.sum_lt_sum_of_nonempty hne fun j _ => mul_lt_mul_of_pos_right (hcolumn j) (ha j)`,
        'let ε := (T - ∑ i, c i) / (2 * (n : ℝ))',
        'have hnR : 0 < (n : ℝ) := by exact_mod_cast hn',
        'have hε : 0 < ε := div_pos (sub_pos.mpr htotal) (mul_pos (by norm_num) hnR)',
        'let b (i : Fin n) := c i + ε',
        `have hb (i : Fin n) : a i < b i := by
  dsimp [b]
  linarith only [hmajor i, hε]`,
        `have hscale (i j : ℕ) : q * (q * w i j) ≤ w i j := by
  have hqSq : q * q ≤ 1 := by
    have h := mul_lt_mul_of_pos_right hq1 hq0
    linarith only [h, hq1]
  rw [← mul_assoc]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hqSq (hwpos i j).le`,
        `have hstep (k j : ℕ) : q * w k j ≤ w (k + 1) j ∧ q * w (k + 1) j ≤ w k j := by
  by_cases h : j ≤ k
  · have hd : d (k + 1) j = d k j + 1 := by dsimp [d]; omega
    have he : w (k + 1) j = q * w k j := by simp only [w, hd, pow_succ']
    rw [he]
    exact ⟨le_rfl, hscale _ _⟩
  · have hd : d k j = d (k + 1) j + 1 := by dsimp [d]; omega
    have he : w k j = q * w (k + 1) j := by simp only [w, hd, pow_succ']
    rw [he]
    exact ⟨hscale _ _, le_rfl⟩`,
        `have hcompare (u v : Fin n) (h : ∀ j : Fin n, q * w u j ≤ w v j) :
    q * b u < b v := by
  have hcv : q * c u ≤ c v := by
    dsimp [c]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h j) (ha j).le
  have hδ : q * ε < ε := by simpa only [one_mul] using mul_lt_mul_of_pos_right hq1 hε
  dsimp [b]
  rw [mul_add]
  exact add_lt_add_of_le_of_lt hcv hδ`,
        'refine ⟨b, hb, ?_, ?_⟩',
        `· intro k hk
  let u : Fin n := ⟨k, by omega⟩
  let v : Fin n := ⟨k + 1, by omega⟩
  have hu : 0 < b u := (ha u).trans (hb u)
  have hleft := hcompare u v fun j => (hstep k j).1
  have hright := hcompare v u fun j => (hstep k j).2
  change q < b v / b u ∧ b v / b u < 1 / q
  exact ⟨(lt_div_iff₀ hu).mpr hleft, (div_lt_div_iff₀ hu hq0).mpr (by
    simpa only [one_mul, mul_comm] using hright)⟩`,
        `have hεsum : (n : ℝ) * ε = (T - ∑ i, c i) / 2 := by
  dsimp [ε]
  field_simp [hnR.ne'] <;> ring`,
        'change (∑ i, b i) < T',
        `simp only [b, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
  nsmul_eq_mul, hεsum]`,
        'linarith only [htotal]',
      ],
    },
  ],
  OlympiadMethods: [
    {
      level: 1,
      title: 'IMO 1963, Problem 5: Three heptagon angles',
      upstream: 'Imo1963P5.imo1963_p5',
      hint: /twice the sine/,
      tactics: [
        'let a : ℝ := π / 7',
        'change Real.cos a - Real.cos (2 * π / 7) + Real.cos (3 * π / 7) = 1 / 2',
        'have h2 : 2 * π / 7 = 2 * a := by dsimp [a]; ring',
        'have h3 : 3 * π / 7 = 3 * a := by dsimp [a]; ring',
        'rw [h2, h3]',
        `have hpos : 0 < Real.sin (3 * a) := by
  apply Real.sin_pos_of_pos_of_lt_pi <;> dsimp [a] <;> linarith only [Real.pi_pos]`,
        'have hn : 2 * Real.sin (3 * a) ≠ 0 := by linarith only [hpos]',
        `have expand (b : ℝ) : 2 * Real.sin (3 * a) * Real.cos b =
    Real.sin (3 * a + b) + Real.sin (3 * a - b) := by
  rw [Real.sin_add, Real.sin_sub]
  ring`,
        'have reflect (b : ℝ) : Real.sin (π - b) = Real.sin b := Real.sin_pi_sub b',
        'have h4Angle : 4 * a = π - 3 * a := by dsimp [a]; ring',
        'have h5Angle : 5 * a = π - 2 * a := by dsimp [a]; ring',
        'have h6Angle : 6 * a = π - a := by dsimp [a]; ring',
        'have h4 : Real.sin (4 * a) = Real.sin (3 * a) := by rw [h4Angle, reflect]',
        'have h5 : Real.sin (5 * a) = Real.sin (2 * a) := by rw [h5Angle, reflect]',
        'have h6 : Real.sin (6 * a) = Real.sin a := by rw [h6Angle, reflect]',
        "apply (mul_right_inj' hn).mp",
        'rw [mul_add, mul_sub, expand a, expand (2 * a), expand (3 * a)]',
        'have h31 : 3 * a + a = 4 * a := by ring',
        'have h32 : 3 * a - a = 2 * a := by ring',
        'have h35 : 3 * a + 2 * a = 5 * a := by ring',
        'have h33 : 3 * a - 2 * a = a := by ring',
        'have h36 : 3 * a + 3 * a = 6 * a := by ring',
        'rw [h31, h32, h35, h33, h36, sub_self, Real.sin_zero, h4, h5, h6]',
        'ring',
      ],
    },
    {
      level: 2,
      title: 'IMO 1964, Problem 4: A topic shared by three correspondents',
      upstream: 'Imo1964P4.imo1964_p4',
      hint: /other sixteen/,
      tactics: [
        `have triangle (p q r : Person) (t : Topic) (hqp : q ≠ p) (hrp : r ≠ p)
    (hqr : q ≠ r) (hpq : discusses p q = t) (hpr : discusses p r = t)
    (hqr' : discusses q r = t) :
    ∃ t : Topic, ∃ s : Finset Person, 2 < s.card ∧
      ∀ u ∈ s, ∀ v ∈ s, u ≠ v → discusses u v = t := by
  refine ⟨t, {p, q, r}, ?_, ?_⟩
  · have hn : p ∉ ({q, r} : Finset Person) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hqp, Ne.symm hrp⟩
    rw [Finset.card_insert_of_notMem hn]
    have hq : q ∉ ({r} : Finset Person) := by
      simpa only [Finset.mem_singleton] using hqr
    rw [Finset.card_insert_of_notMem hq, Finset.card_singleton]
    decide
  · intro u hu v hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact (huv rfl).elim | assumption | rw [discussion_sym]; assumption`,
        `have harvest (s : Finset Person) (colors : Finset Topic) (k : ℕ)
    (hsize : colors.card * k + 1 < s.card)
    (hpalette : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → discusses p q ∈ colors) :
    ∃ p : Person, ∃ t ∈ colors, ∃ neighbors : Finset Person, k < neighbors.card ∧
      ∀ q ∈ neighbors, q ∈ s ∧ q ≠ p ∧ discusses p q = t := by
  have hpos : 0 < s.card := by omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  have hmap : ∀ q ∈ s.erase p, discusses p q ∈ colors := by
    intro q hq
    obtain ⟨hqp, hqs⟩ := Finset.mem_erase.mp hq
    exact hpalette p hp q hqs (Ne.symm hqp)
  have hlarge : colors.card * k < (s.erase p).card := by
    rw [Finset.card_erase_of_mem hp]
    omega
  obtain ⟨t, ht, hgroup⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmap hlarge
  refine ⟨p, t, ht, (s.erase p).filter (fun q => discusses p q = t), hgroup, ?_⟩
  intro q hq
  obtain ⟨hq', htopic⟩ := Finset.mem_filter.mp hq
  obtain ⟨hqp, hqs⟩ := Finset.mem_erase.mp hq'
  exact ⟨hqs, hqp, htopic⟩`,
        `have hsize : (Finset.univ : Finset Topic).card * 5 + 1 <
    (Finset.univ : Finset Person).card := by
  rw [Finset.card_univ, Finset.card_univ, card_topic, card_person]
  decide`,
        `obtain ⟨p, t, ht, neighbors, hgroup, htopics⟩ :=
  harvest Finset.univ Finset.univ 5 hsize (fun _ _ _ _ _ => Finset.mem_univ _)`,
        `by_cases hedge : ∃ q ∈ neighbors, ∃ r ∈ neighbors, q ≠ r ∧ discusses q r = t
· obtain ⟨q, hq, r, hr, hqr, he⟩ := hedge
  exact triangle p q r t (htopics q hq).2.1 (htopics r hr).2.1 hqr
    (htopics q hq).2.2 (htopics r hr).2.2 he
· let colors := (Finset.univ : Finset Topic).erase t
  have hcolors : colors.card = 2 := by
    dsimp [colors]
    rw [Finset.card_erase_of_mem ht, Finset.card_univ, card_topic]
  have hpalette : ∀ q ∈ neighbors, ∀ r ∈ neighbors, q ≠ r → discusses q r ∈ colors := by
    intro q hq r hr hqr
    exact Finset.mem_erase.mpr ⟨fun he => hedge ⟨q, hq, r, hr, hqr, he⟩, Finset.mem_univ _⟩
  have hsize' : colors.card * 2 + 1 < neighbors.card := by
    rw [hcolors]
    exact hgroup
  obtain ⟨q, u, hu, subgroup, hsubgroup, hsubtopics⟩ := harvest neighbors colors 2 hsize' hpalette
  by_cases hedge' : ∃ r ∈ subgroup, ∃ v ∈ subgroup, r ≠ v ∧ discusses r v = u
  · obtain ⟨r, hr, v, hv, hrv, he⟩ := hedge'
    exact triangle q r v u (hsubtopics r hr).2.1 (hsubtopics v hv).2.1 hrv
      (hsubtopics r hr).2.2 (hsubtopics v hv).2.2 he
  · have hlast : (colors.erase u).card = 1 := by
      rw [Finset.card_erase_of_mem hu, hcolors]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hlast
    refine ⟨w, subgroup, hsubgroup, ?_⟩
    intro r hr v hv hrv
    have hmem : discusses r v ∈ colors.erase u :=
      Finset.mem_erase.mpr ⟨fun he => hedge' ⟨r, hr, v, hv, hrv, he⟩,
        hpalette r (hsubtopics r hr).1 v (hsubtopics v hv).1 hrv⟩
    rwa [hw, Finset.mem_singleton] at hmem`,
      ],
    },
    {
      level: 3,
      title: 'IMO 1971, Problem 6: A matrix with constrained zeros',
      upstream: 'Imo1971P6.imo1971_p6',
      hint: /smallest total/,
      tactics: [
        `have estimate (B : Matrix (Fin n) (Fin n) ℕ)
    (hB : ∀ i j, B i j = 0 → n ≤ (∑ k, B i k) + (∑ k, B k j))
    (i : Fin n)
    (hrow : ∀ j, (∑ k, B i k) ≤ ∑ k, B j k)
    (hcol : ∀ j, (∑ k, B i k) ≤ ∑ k, B k j) :
    n ^ 2 ≤ 2 * ∑ i, ∑ j, B i j := by
  let x := ∑ j, B i j
  by_cases hx : n ≤ 2 * x
  · have hsum : n * x ≤ ∑ j, ∑ k, B j k := by
      simpa [Finset.sum_const, nsmul_eq_mul] using
        (Finset.sum_le_sum (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) => hrow j))
    calc
      n ^ 2 = n * n := pow_two _
      _ ≤ n * (2 * x) := Nat.mul_le_mul_left n hx
      _ = 2 * (n * x) := by ring
      _ ≤ 2 * ∑ j, ∑ k, B j k := Nat.mul_le_mul_left 2 hsum
  · let S := Finset.univ.filter (fun j => B i j ≠ 0)
    have hsupp : S.card ≤ x := by
      calc
        S.card = ∑ j ∈ S, (1 : ℕ) := by simp
        _ ≤ ∑ j ∈ S, B i j := by
          apply Finset.sum_le_sum
          intro j hj
          exact Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp hj).2
        _ ≤ x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun _ _ _ => Nat.zero_le _)
    have hsub : S.card ≤ n := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_le_card (Finset.subset_univ S)
    have hfirst : S.card * x ≤ ∑ j ∈ S, ∑ k, B k j := by
      simpa [Finset.sum_const, nsmul_eq_mul] using
        (Finset.sum_le_sum (s := S) (fun j _ => hcol j))
    have hzero (j : Fin n) (hj : j ∈ Sᶜ) : n - x ≤ ∑ k, B k j := by
      have hb : B i j = 0 := by simpa [S] using hj
      have hh := hB i j hb
      change n ≤ x + ∑ k, B k j at hh
      omega
    have hsecond : (n - S.card) * (n - x) ≤ ∑ j ∈ Sᶜ, ∑ k, B k j := by
      simpa [Finset.sum_const, nsmul_eq_mul, Finset.card_compl, Fintype.card_fin] using
        Finset.sum_le_sum hzero
    have hsum := add_le_add hfirst hsecond
    rw [Finset.sum_add_sum_compl S, Finset.sum_comm] at hsum
    have hx' : x ≤ n := by omega
    zify [hsub, hx'] at hsum hsupp hx ⊢
    have hgap : 0 ≤ ((n : ℤ) - 2 * x) * ((x : ℤ) - (S.card : ℤ)) := by
      exact mul_nonneg (by omega) (by omega)
    have hsquare := sq_nonneg ((n : ℤ) - 2 * x)
    nlinarith only [hsum, hgap, hsquare]`,
        `have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty :=
  ⟨⟨0, n_pos⟩, Finset.mem_univ _⟩`,
        'obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun i => ∑ j, A i j) hnonempty',
        'obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ (fun j => ∑ i, A i j) hnonempty',
        `rcases le_total (∑ k, A i k) (∑ k, A k j) with h | h
· exact estimate A h_cond i (fun k => hi k (Finset.mem_univ k))
    (fun k => le_trans h (hj k (Finset.mem_univ k)))
· have htranspose : ∀ p q, Aᵀ p q = 0 → n ≤ (∑ k, Aᵀ p k) + (∑ k, Aᵀ k q) := by
    intro p q hpq
    simp only [Matrix.transpose_apply] at hpq ⊢
    rw [add_comm]
    exact h_cond q p hpq
  have hh := estimate Aᵀ htranspose j (fun k => hj k (Finset.mem_univ k))
    (fun k => le_trans h (hi k (Finset.mem_univ k)))
  have htotal : (∑ p : Fin n, ∑ q : Fin n, A p q) =
      ∑ q : Fin n, ∑ p : Fin n, A p q := Finset.sum_comm
  rw [htotal]
  exact hh`,
      ],
    },
    {
      level: 4,
      title: 'IMO 1971, Problem 3: Coprime shifted powers of two',
      upstream: 'Imo1971P3.imo1971_p3',
      hint: /prime factors of earlier values/,
      tactics: [
        `let a (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 3
    (fun _ b => b * (2 * ∏ p ∈ (2 ^ b - 3).primeFactors, (p - 1))) n`,
        `have prodPositive (n : ℕ) : 0 < ∏ p ∈ (2 ^ a n - 3).primeFactors, (p - 1) := by
  apply Finset.prod_pos
  intro p hp
  exact Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt`,
        `have baseBound (n : ℕ) : 3 ≤ a n := by
  induction n with
  | zero => exact Nat.le_refl 3
  | succ n ih =>
    have hp := prodPositive n
    calc
      3 ≤ a n := ih
      _ = a n * 1 := by rw [mul_one]
      _ ≤ a (n + 1) := by
        change a n * 1 ≤ a n * (2 * ∏ p ∈ (2 ^ a n - 3).primeFactors, (p - 1))
        exact Nat.mul_le_mul_left _ (by omega)`,
        `have hmono : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro n
  have ha := baseBound n
  have hp := prodPositive n
  change a n < a n * (2 * ∏ p ∈ (2 ^ a n - 3).primeFactors, (p - 1))
  have hlt : a n * 1 < a n * (2 * ∏ p ∈ (2 ^ a n - 3).primeFactors, (p - 1)) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  rw [mul_one] at hlt
  exact hlt`,
        `have powerBound (n : ℕ) : 8 ≤ 2 ^ a n :=
  Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (baseBound n)`,
        `have period (i j p : ℕ) (hp : p ∈ (2 ^ a i - 3).primeFactors) (hij : i < j) :
    p - 1 ∣ a j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : i = j
    · subst i
      have hd := Finset.dvd_prod_of_mem (fun q : ℕ => q - 1) hp
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd 2) (a j)
    · exact dvd_mul_of_dvd_left (ih (by omega)) _`,
        `have pairs (i j : ℕ) (hij : i < j) : Nat.Coprime (2 ^ a i - 3) (2 ^ a j - 3) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hg
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hg
  have hleft := dvd_trans hd (Nat.gcd_dvd_left (2 ^ a i - 3) (2 ^ a j - 3))
  have hright := dvd_trans hd (Nat.gcd_dvd_right (2 ^ a i - 3) (2 ^ a j - 3))
  have hi := powerBound i
  have hj := powerBound j
  have hisub : 3 ≤ 2 ^ a i := by omega
  have hjsub : 3 ≤ 2 ^ a j := by omega
  have hie : a i ≠ 0 := by have := baseBound i; omega
  have hodd : Odd (2 ^ a i - 3) := by
    rw [Nat.odd_sub' hisub, iff_true_left (by decide : Odd (3 : ℕ)), Nat.even_pow' hie]
    decide
  have hpodd := Odd.of_dvd_nat hodd hleft
  obtain ⟨k, hk⟩ := period i j p (Nat.mem_primeFactors.mpr ⟨hp, hleft, by omega⟩) hij
  have hcoprime : IsCoprime (2 : ℤ) (p : ℤ) := by
    exact Nat.isCoprime_iff_coprime.mpr (Nat.coprime_two_left.mpr hpodd)
  have hfermat : (p : ℤ) ∣ (2 : ℤ) ^ a j - 1 := by
    rw [hk, mul_comm (p - 1) k, pow_mul]
    exact Int.prime_dvd_pow_sub_one hp hcoprime.pow_left
  have hshift : (p : ℤ) ∣ ((2 ^ a j - 3 : ℕ) : ℤ) := by exact_mod_cast hright
  rw [Nat.cast_sub hjsub, Nat.cast_pow] at hshift
  change (p : ℤ) ∣ (2 : ℤ) ^ a j - 3 at hshift
  have hdifference := dvd_sub hfermat hshift
  have htwo : (2 : ℤ) ^ a j - 1 - ((2 : ℤ) ^ a j - 3) = 2 := by ring
  rw [htwo] at hdifference
  have hpn : p ∣ 2 := by exact_mod_cast hdifference
  have hple := Nat.le_of_dvd (by decide : 0 < 2) hpn
  have heq : p = 2 := by have := hp.two_le; omega
  subst p
  obtain ⟨u, hu⟩ := hpodd
  omega`,
        'let b (n : ℕ) : ℕ+ := ⟨a n, lt_of_lt_of_le (by decide) (baseBound n)⟩',
        `refine ⟨Set.range b, Set.infinite_range_of_injective ?_, ?_⟩
· intro i j h
  exact hmono.injective (congrArg PNat.val h)
· rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
  rcases lt_trichotomy i j with h | h | h
  · exact pairs i j h
  · exact (hne (congrArg b h)).elim
  · exact Nat.coprime_comm.mp (pairs j i h)`,
      ],
    },
    {
      level: 5,
      title: 'IMO 1971, Problem 5: A prescribed number of unit neighbors',
      upstream: 'Imo1971P5.imo1971_p5',
      hint: /finitely many directions/,
      tactics: [
        'classical',
        `have circle : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).Infinite := by
  apply IsPreconnected.infinite_of_nontrivial
  · apply isPreconnected_sphere
    rw [← Module.finrank_eq_rank (R := ℝ) (M := (EuclideanSpace ℝ (Fin 2))), finrank_euclideanSpace_fin]
    norm_num
  · refine ⟨EuclideanSpace.single 0 1, ?_, EuclideanSpace.single 1 1, ?_, ?_⟩
    · simp [Metric.mem_sphere, dist_zero_right, PiLp.norm_single]
    · simp [Metric.mem_sphere, dist_zero_right, PiLp.norm_single]
    · intro he
      have hcoord := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) he
      simp at hcoord`,
        `have intersect (p : EuclideanSpace ℝ (Fin 2)) (hp : p ≠ 0) :
    ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∩ Metric.sphere p 1).Finite := by
  let A : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨0, 1⟩
  let B : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨p, 1⟩
  have hAB : A ≠ B := by
    intro he
    have hc : (0 : EuclideanSpace ℝ (Fin 2)) = p := congrArg EuclideanGeometry.Sphere.center he
    exact hp (Eq.symm hc)
  change ((A : Set (EuclideanSpace ℝ (Fin 2))) ∩ (B : Set (EuclideanSpace ℝ (Fin 2)))).Finite
  by_contra hf
  have hinf : ((A : Set (EuclideanSpace ℝ (Fin 2))) ∩ (B : Set (EuclideanSpace ℝ (Fin 2)))).Infinite := hf
  obtain ⟨a, ha, b, hb, hab⟩ := hinf.nontrivial
  obtain ⟨c, hc, hcn⟩ := (hinf.sdiff (Set.toFinite {a, b})).nonempty
  have hne : c ≠ a ∧ c ≠ b := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hcn
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  rcases EuclideanGeometry.eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
    hd hAB hab ha.1 hb.1 hc.1 ha.2 hb.2 hc.2 with h | h
  · exact hne.1 h
  · exact hne.2 h`,
        `induction m with
| zero =>
  refine ⟨{0}, Set.singleton_nonempty _, Set.finite_singleton _, ?_⟩
  intro s hs
  rw [Nat.cast_zero, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
  rintro t ⟨ht, hdist⟩
  rw [Set.mem_singleton_iff] at hs ht
  rw [hs, ht, dist_self] at hdist
  norm_num at hdist
| succ m ih =>
  obtain ⟨S, hSn, hSf, hSm⟩ := ih
  let C := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  let D := ⋃ s ∈ S, ⋃ t ∈ S, ({s - t} : Set (EuclideanSpace ℝ (Fin 2)))
  let E := fun s t : EuclideanSpace ℝ (Fin 2) => if s = t then (∅ : Set (EuclideanSpace ℝ (Fin 2))) else C ∩ Metric.sphere (s - t) 1
  let F := ⋃ s ∈ S, ⋃ t ∈ S, E s t
  have hD : D.Finite := hSf.biUnion (fun s _ => hSf.biUnion (fun t _ => Set.finite_singleton (s - t)))
  have hF : F.Finite := by
    apply hSf.biUnion
    intro s _
    apply hSf.biUnion
    intro t _
    by_cases h : s = t
    · simp [E, h]
    · simpa [E, h] using intersect (s - t) (sub_ne_zero.mpr h)
  obtain ⟨d, hd, havoid⟩ := (circle.sdiff (hD.union hF)).nonempty
  have hDavoid : ∀ s ∈ S, ∀ t ∈ S, s - t ≠ d := by
    intro s hs t ht he
    apply havoid
    exact Or.inl (Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hs, Set.mem_iUnion.mpr
      ⟨t, Set.mem_iUnion.mpr ⟨ht, Set.mem_singleton_iff.mpr (Eq.symm he)⟩⟩⟩⟩)
  have away (s : EuclideanSpace ℝ (Fin 2)) (hs : s ∈ S) : s + d ∉ S := by
    intro hsd
    exact hDavoid (s + d) hsd s hs (add_sub_cancel_left s d)
  have across (s : EuclideanSpace ℝ (Fin 2)) (hs : s ∈ S) (t : EuclideanSpace ℝ (Fin 2)) (ht : t ∈ S) :
      dist s (t + d) = 1 ↔ s = t := by
    constructor
    · intro hdist
      by_contra hne
      have hmove : dist d (s - t) = dist s (t + d) := by
        rw [dist_eq_norm, dist_eq_norm]
        have hsub : d - (s - t) = -(s - (t + d)) := by abel
        rw [hsub, norm_neg]
      have hm : d ∈ E s t := by
        simp only [E, if_neg hne, Set.mem_inter_iff, Metric.mem_sphere]
        exact ⟨hd, hmove.trans hdist⟩
      exact havoid (Or.inr (Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hs,
        Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨ht, hm⟩⟩⟩⟩))
    · rintro rfl
      rw [dist_eq_norm', add_sub_cancel_left, ← dist_zero_right]
      exact hd
  let shift : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun s => s + d
  let T := shift '' S
  have hShift : Function.Injective shift := add_left_injective d
  refine ⟨S ∪ T, Set.union_nonempty.mpr (Or.inl hSn), hSf.union (hSf.image shift), ?_⟩
  intro s hs
  rcases hs with hs | ⟨s, hs, rfl⟩
  · have hNbr : {t ∈ S ∪ T | dist s t = 1} = {t ∈ S | dist s t = 1} ∪ {shift s} := by
      ext t
      constructor
      · rintro ⟨(ht | ⟨u, hu, rfl⟩), hdist⟩
        · exact Or.inl ⟨ht, hdist⟩
        · exact Or.inr (Set.mem_singleton_iff.mpr (congrArg shift (Eq.symm ((across s hs u hu).mp hdist))))
      · rintro (⟨ht, hdist⟩ | he)
        · exact ⟨Or.inl ht, hdist⟩
        · have he' : t = shift s := Set.mem_singleton_iff.mp he
          subst t
          exact ⟨Or.inr ⟨s, hs, rfl⟩, (across s hs s hs).mpr rfl⟩
    have hDis : Disjoint {t ∈ S | dist s t = 1} {shift s} := by
      rw [Set.disjoint_singleton_right]
      rintro ⟨hsd, _⟩
      exact away s hs hsd
    rw [hNbr, Set.encard_union_eq hDis, Set.encard_singleton, hSm s hs, Nat.cast_succ]
  · have hNbr : {t ∈ S ∪ T | dist (shift s) t = 1} =
        (shift '' {t ∈ S | dist s t = 1}) ∪ {s} := by
      ext t
      constructor
      · rintro ⟨(ht | ⟨u, hu, rfl⟩), hdist⟩
        · have hst : t = s := (across t ht s hs).mp ((dist_comm t (shift s)).trans hdist)
          exact Or.inr (Set.mem_singleton_iff.mpr hst)
        · have hst : dist s u = 1 := by simpa only [shift, dist_add_right] using hdist
          exact Or.inl ⟨u, ⟨hu, hst⟩, rfl⟩
      · rintro (⟨u, ⟨hu, hdist⟩, rfl⟩ | he)
        · exact ⟨Or.inr ⟨u, hu, rfl⟩, by simpa only [shift, dist_add_right] using hdist⟩
        · have he' : t = s := Set.mem_singleton_iff.mp he
          subst t
          exact ⟨Or.inl hs, (dist_comm (shift s) s).trans ((across s hs s hs).mpr rfl)⟩
    have hDis : Disjoint (shift '' {t ∈ S | dist s t = 1}) {s} := by
      rw [Set.disjoint_singleton_right]
      rintro ⟨u, ⟨hu, _⟩, he⟩
      apply away u hu
      change shift u ∈ S
      rw [he]
      exact hs
    rw [hNbr, Set.encard_union_eq hDis, Set.encard_singleton,
      hShift.encard_image, hSm s hs, Nat.cast_succ]`,
      ],
    },
  ],
  OlympiadStructures: [
    {
      level: 1,
      title: 'IMO 1966, Problem 4: A cotangent telescope',
      upstream: 'Imo1966P4.imo1966_p4',
      hint: /consecutive doubled angles/,
      tactics: [
        `have sine (i : ℕ) : Real.sin (2 ^ i * x) ≠ 0 := by
  intro hz
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hz
  apply hx i k
  rw [eq_div_iff (pow_ne_zero i two_ne_zero), mul_comm, ← hk]`,
        `have doubling (i : ℕ) : (2 : ℝ) ^ (i + 1) * x = 2 * (2 ^ i * x) := by
  rw [pow_succ', mul_assoc]`,
        `have step (i : ℕ) :
    1 / Real.sin (2 ^ (i + 1) * x) =
      Real.cot (2 ^ i * x) - Real.cot (2 ^ (i + 1) * x) := by
  have cosine : Real.cos (2 ^ i * x) ≠ 0 := by
    intro hz
    have hn := sine (i + 1)
    rw [doubling, Real.sin_two_mul, hz] at hn
    exact hn (by simp)
  rw [doubling, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
    Real.sin_two_mul, Real.cos_two_mul]
  field_simp [sine i, cosine] <;> nlinarith only [Real.sin_sq_add_cos_sq (2 ^ i * x)]`,
        `induction n with
| zero => rw [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, sub_self]
| succ n ih =>
  rw [Finset.sum_range_succ, ih, step]
  ring`,
      ],
    },
    {
      level: 2,
      title: 'IMO 1969, Problem 2: Two zeros of a cosine sum',
      upstream: 'Imo1969P2.imo1969_p2',
      hint: /eliminating one coefficient/,
      tactics: [
        'let C := ∑ i ∈ Finset.range n, Real.cos (a i) / 2 ^ i',
        'let S := ∑ i ∈ Finset.range n, Real.sin (a i) / 2 ^ i',
        `have expand (y : ℝ) : f y = C * Real.cos y - S * Real.sin y := by
  rw [h₁ y]
  dsimp [C, S]
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.cos_add]
  ring`,
        `have first : C * Real.cos x₁ - S * Real.sin x₁ = 0 := by
  rw [← expand x₁, h₃]`,
        `have second : C * Real.cos x₂ - S * Real.sin x₂ = 0 := by
  rw [← expand x₂, h₂]`,
        `have product : C * Real.sin (x₂ - x₁) = 0 := by
  rw [Real.sin_sub]
  linear_combination Real.sin x₂ * first - Real.sin x₁ * second`,
        'have hC : C ≠ 0 := h₄',
        'have hz := (mul_eq_zero.mp product).resolve_left hC',
        'obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hz',
        'exact ⟨m, hm.symm⟩',
      ],
    },
    {
      level: 3,
      title: 'IMO 1970, Problem 2: Ratios of base expansions',
      upstream: 'Imo1970P2.imo1970_p2',
      hint: /leading digit/,
      tactics: [
        'have hprev : n - 1 + 1 = n := Nat.sub_add_cancel hn.le',
        `have splitValue (c : ℕ) :
    value c n = value c (n - 1) + (x n : ℝ) * (c : ℝ) ^ n := by
  dsimp [value]
  rw [hprev, Finset.sum_range_succ]`,
        'have leading : (0 : ℝ) < (x n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hxn)',
        'have next : (0 : ℝ) < (x (n - 1) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hxn1)',
        `have positive (c : ℕ) (hc : 1 < c) : 0 < value c n := by
  have shorter : 0 ≤ value c (n - 1) := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
  have base : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [splitValue]
  exact add_pos_of_nonneg_of_pos shorter (mul_pos leading (pow_pos base n))`,
        `have compare (c d : ℕ) (hc : 1 < c) (hcd : c < d) :
    value d (n - 1) / value d n < value c (n - 1) / value c n := by
  have hd : 1 < d := Nat.lt_trans hc hcd
  have hc0 : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have castLt : (c : ℝ) < (d : ℝ) := Nat.cast_lt.mpr hcd
  have powers (i : ℕ) (hi : i < n) :
      (c : ℝ) ^ n * (d : ℝ) ^ i < (d : ℝ) ^ n * (c : ℝ) ^ i := by
    have factor (r : ℝ) : r ^ n = r ^ (n - i) * r ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi.le]
    have high : (c : ℝ) ^ (n - i) < (d : ℝ) ^ (n - i) :=
      pow_lt_pow_left₀ castLt hc0.le (by omega)
    have common : 0 < (c : ℝ) ^ i * (d : ℝ) ^ i :=
      mul_pos (pow_pos hc0 i) (pow_pos hd0 i)
    calc
      (c : ℝ) ^ n * (d : ℝ) ^ i = (c : ℝ) ^ (n - i) * ((c : ℝ) ^ i * (d : ℝ) ^ i) := by
        rw [factor (c : ℝ)]
        ring
      _ < (d : ℝ) ^ (n - i) * ((c : ℝ) ^ i * (d : ℝ) ^ i) :=
        mul_lt_mul_of_pos_right high common
      _ = (d : ℝ) ^ n * (c : ℝ) ^ i := by
        rw [factor (d : ℝ)]
        ring
  have weighted : (c : ℝ) ^ n * value d (n - 1) <
      (d : ℝ) ^ n * value c (n - 1) := by
    dsimp [value]
    rw [hprev, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro i hi
      have h := mul_le_mul_of_nonneg_left (powers i (Finset.mem_range.mp hi)).le
        (Nat.cast_nonneg (α := ℝ) (x i))
      calc
        (c : ℝ) ^ n * ((x i : ℝ) * (d : ℝ) ^ i) =
            (x i : ℝ) * ((c : ℝ) ^ n * (d : ℝ) ^ i) := by ring
        _ ≤ (x i : ℝ) * ((d : ℝ) ^ n * (c : ℝ) ^ i) := h
        _ = (d : ℝ) ^ n * ((x i : ℝ) * (c : ℝ) ^ i) := by ring
    · have hi : n - 1 < n := by omega
      refine ⟨n - 1, Finset.mem_range.mpr hi, ?_⟩
      calc
        (c : ℝ) ^ n * ((x (n - 1) : ℝ) * (d : ℝ) ^ (n - 1)) =
            (x (n - 1) : ℝ) * ((c : ℝ) ^ n * (d : ℝ) ^ (n - 1)) := by ring
        _ < (x (n - 1) : ℝ) * ((d : ℝ) ^ n * (c : ℝ) ^ (n - 1)) :=
          mul_lt_mul_of_pos_left (powers (n - 1) hi) next
        _ = (d : ℝ) ^ n * ((x (n - 1) : ℝ) * (c : ℝ) ^ (n - 1)) := by ring
  rw [div_lt_div_iff₀ (positive d hd) (positive c hc), splitValue d, splitValue c]
  linarith only [mul_lt_mul_of_pos_left weighted leading]`,
        'constructor',
        'intro h',
        'rcases lt_trichotomy b a with below | equal | above',
        '· exact below',
        `· subst b
  exact (lt_irrefl _ h).elim`,
        '· exact (lt_asymm h (compare a b ha above)).elim',
        'exact compare b a hb',
      ],
    },
    {
      level: 4,
      title: 'IMO 1970, Problem 3: A sharp bound for a sum',
      upstream: 'Imo1970P3.imo1970_p3',
      hint: /reciprocals of two successive square roots/,
      tactics: [
        'constructor',
        'intro a ha hmono n',
        `have pos (k : ℕ) : 0 < a k := by
  have first := hmono (Nat.zero_le k)
  rw [ha] at first
  exact lt_of_lt_of_le zero_lt_one first`,
        'have rootPos (k : ℕ) : 0 < Real.sqrt (a k) := Real.sqrt_pos.mpr (pos k)',
        'constructor',
        `· apply Finset.sum_nonneg
  intro k _
  have h := (div_le_one (pos (k + 1))).mpr (hmono (Nat.le_succ k))
  exact div_nonneg (sub_nonneg.mpr h) (rootPos (k + 1)).le`,
        `· have term (k : ℕ) :
      (1 - a k / a (k + 1)) / Real.sqrt (a (k + 1)) ≤
        2 * (1 / Real.sqrt (a k) - 1 / Real.sqrt (a (k + 1))) := by
    let u := Real.sqrt (a k)
    let v := Real.sqrt (a (k + 1))
    have up : 0 < u := rootPos k
    have vp : 0 < v := rootPos (k + 1)
    have order : u ≤ v := Real.sqrt_le_sqrt (hmono (Nat.le_succ k))
    have usq : u ^ 2 = a k := Real.sq_sqrt (pos k).le
    have vsq : v ^ 2 = a (k + 1) := Real.sq_sqrt (pos (k + 1)).le
    have gap : 0 ≤ 1 / u - 1 / v := sub_nonneg.mpr (one_div_le_one_div_of_le up order)
    have ratio : u / v ≤ 1 := (div_le_one vp).mpr order
    have coefficient : u / v + (u / v) ^ 2 ≤ 2 := by
      have nonnegative := div_nonneg up.le vp.le
      nlinarith only [ratio, mul_nonneg nonnegative (sub_nonneg.mpr ratio)]
    change (1 - a k / a (k + 1)) / v ≤ 2 * (1 / u - 1 / v)
    calc
      _ = (u / v + (u / v) ^ 2) * (1 / u - 1 / v) := by
        rw [← usq, ← vsq]
        field_simp [up.ne', vp.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right coefficient gap
  have bound : b a n ≤ 2 * (1 - 1 / Real.sqrt (a n)) := by
    calc
      _ ≤ ∑ k ∈ Finset.range n, 2 * (1 / Real.sqrt (a k) -
          1 / Real.sqrt (a (k + 1))) := Finset.sum_le_sum fun k _ => term k
      _ = _ := by
        rw [← Finset.mul_sum,
          Finset.sum_range_sub' (fun k => 1 / Real.sqrt (a k)),
          ha, Real.sqrt_one, div_one]
  have onePositive : (0 : ℝ) < 1 := one_pos
  have positive := div_pos onePositive (rootPos n)
  linarith only [bound, positive]`,
        'intro c hc',
        'let d := (c + 2) / 4',
        'have dpos : 0 < d := by dsimp [d]; linarith only [hc.1]',
        'have dlt : d < 1 := by dsimp [d]; linarith only [hc.2]',
        'let u (k : ℕ) := (d ^ k)⁻¹',
        'let a (k : ℕ) := (u k) ^ 2',
        'have powPos (k : ℕ) : 0 < d ^ k := pow_pos dpos k',
        'have uPos (k : ℕ) : 0 < u k := inv_pos.mpr (powPos k)',
        'have ha : a 0 = 1 := by simp [a, u]',
        `have hmono : Monotone a := by
  intro i j hij
  have h : 1 / d ^ i ≤ 1 / d ^ j :=
    one_div_le_one_div_of_le (powPos j) (pow_le_pow_of_le_one dpos.le dlt.le hij)
  have hu : u i ≤ u j := by simpa only [u, one_div] using h
  exact pow_le_pow_left₀ (uPos i).le hu 2`,
        `have term (k : ℕ) :
    (1 - a k / a (k + 1)) / Real.sqrt (a (k + 1)) = (1 - d ^ 2) * d ^ (k + 1) := by
  have step : u (k + 1) = u k / d := by
    dsimp [u]
    rw [pow_succ]
    field_simp [(powPos k).ne', dpos.ne'] <;> ring
  have ratio : a k / a (k + 1) = d ^ 2 := by
    change (u k) ^ 2 / (u (k + 1)) ^ 2 = d ^ 2
    rw [step]
    field_simp [(uPos k).ne', dpos.ne'] <;> ring
  have root : Real.sqrt (a (k + 1)) = u (k + 1) := by
    change Real.sqrt ((u (k + 1)) ^ 2) = u (k + 1)
    rw [Real.sqrt_sq_eq_abs, abs_of_pos (uPos (k + 1))]
  calc
    _ = (1 - d ^ 2) * (u (k + 1))⁻¹ := by rw [ratio, root, div_eq_mul_inv]
    _ = _ := by simp [u]`,
        `have total (n : ℕ) : b a n = d * (1 + d) * (1 - d ^ n) := by
  induction n with
  | zero => simp [b]
  | succ n ih =>
    change (∑ k ∈ Finset.range (n + 1),
      (1 - a k / a (k + 1)) / Real.sqrt (a (k + 1))) = _
    rw [Finset.sum_range_succ]
    change b a n + _ = _
    rw [ih, term, pow_succ]
    ring`,
        `have above : c < d * (1 + d) := by
  have identity : d * (1 + d) - c = (1 - d) * (2 - d) := by dsimp [d]; ring
  have twoMinus : 0 < 2 - d := by linarith only [dlt]
  have positive := mul_pos (sub_pos.mpr dlt) twoMinus
  linarith only [identity, positive]`,
        'have scale : 0 < d * (1 + d) := mul_pos dpos (by linarith only [dpos])',
        `have small : 0 < 1 - c / (d * (1 + d)) :=
  sub_pos.mpr ((div_lt_one scale).mpr above)`,
        'obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one small dlt',
        'refine ⟨a, ha, hmono, N, ?_⟩',
        'intro n hn',
        'have tail := lt_of_le_of_lt (pow_le_pow_of_le_one dpos.le dlt.le hn) hN',
        'rw [total, mul_comm (d * (1 + d))]',
        'exact (div_lt_iff₀ scale).mp (by linarith only [tail])',
      ],
    },
  ],
  DiscreteStructures: [
    {
      level: 1,
      title: 'IMO 1974, Problem 6: Integral inputs with square value one',
      upstream: 'Imo1974P6.imo1974_p6',
      hint: /difference of the inputs/,
      tactics: [
        `have valueRoots (v : ℤ) :
    ({k : ℤ | P.eval k = v} : Set ℤ).Finite ∧
      {k : ℤ | P.eval k = v}.ncard ≤ P.natDegree := by
  let Q := P - Polynomial.C v
  have degree : Q.natDegree = P.natDegree := by
    dsimp [Q]
    apply Polynomial.natDegree_sub_eq_left_of_natDegree_lt
    rw [Polynomial.natDegree_C]
    exact hP
  have hQ : Q ≠ 0 := by
    intro h
    rw [← degree, h, Polynomial.natDegree_zero] at hP
    omega
  have rootSet : {k : ℤ | P.eval k = v} = ↑(Q.roots.toFinset) := by
    ext k
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ,
      Polynomial.IsRoot.def, Q, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero]
  rw [rootSet, Set.ncard_coe_finset]
  refine ⟨Finset.finite_toSet _, ?_⟩
  rw [← degree]
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' Q)`,
        'let positive : Set ℤ := {k : ℤ | P.eval k = 1}',
        'let negative : Set ℤ := {k : ℤ | P.eval k = -1}',
        `have split : {k : ℤ | P.eval k ^ 2 = 1} = positive ∪ negative := by
  ext k
  simp only [positive, negative, Set.mem_union, Set.mem_ofPred_eq, sq_eq_one_iff]`,
        'rw [split]',
        'by_cases nonempty : (positive ∪ negative).Nonempty',
        'have plus := valueRoots 1',
        'have minus := valueRoots (-1)',
        'have finite : (positive ∪ negative).Finite := plus.1.union minus.1',
        'obtain ⟨k₀, hk₀⟩ := nonempty',
        `obtain ⟨r, hr, least⟩ := Finset.exists_min_image finite.toFinset id
  ⟨k₀, finite.mem_toFinset.mpr hk₀⟩`,
        `have hrSign : P.eval r = 1 ∨ P.eval r = -1 := by
  simpa only [positive, negative, Set.mem_union, Set.mem_ofPred_eq] using
    (finite.mem_toFinset.mp hr)`,
        `have opposite (v : ℤ) (hSign : v = 1 ∨ v = -1) (hv : P.eval r = v) :
    {k : ℤ | P.eval k = -v}.ncard ≤ 2 := by
  have subset : {k : ℤ | P.eval k = -v} ⊆ ({r + 1, r + 2} : Set ℤ) := by
    intro k hk
    change P.eval k = -v at hk
    have kMember : k ∈ positive ∪ negative := by
      rcases hSign with hs | hs <;> simp [positive, negative, hk, hs]
    have hkLower : r ≤ k := least k (finite.mem_toFinset.mpr kMember)
    have hkNe : k ≠ r := by
      intro e
      subst k
      rw [hv] at hk
      rcases hSign with hs | hs <;> rw [hs] at hk <;> norm_num at hk
    have divisibility := Polynomial.sub_dvd_eval_sub k r P
    rw [hk, hv] at divisibility
    have hTwo : k - r ∣ (2 : ℤ) := by
      rcases hSign with hs | hs
      · have difference : -(1 : ℤ) - 1 = -(2 : ℤ) := by norm_num
        rw [hs, difference, dvd_neg] at divisibility
        exact divisibility
      · have difference : -(-1 : ℤ) - (-1) = 2 := by norm_num
        rwa [hs, difference] at divisibility
    have twoPositive : (0 : ℤ) < 2 := by norm_num
    have upper := Int.le_of_dvd twoPositive hTwo
    have pair : k = r + 1 ∨ k = r + 2 := by omega
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using pair
  have bound := Set.ncard_le_ncard subset ((Set.finite_singleton (r + 2)).insert (r + 1))
  rwa [Set.ncard_pair (by omega)] at bound`,
        'rcases hrSign with hrPos | hrNeg',
        `· have small : negative.ncard ≤ 2 := opposite 1 (Or.inl rfl) hrPos
  exact (Set.ncard_union_le positive negative).trans (Nat.add_le_add plus.2 small)`,
        `· have small : positive.ncard ≤ 2 := by
    simpa only [positive, neg_neg] using opposite (-1) (Or.inr rfl) hrNeg
  have total := (Set.ncard_union_le positive negative).trans (Nat.add_le_add small minus.2)
  simpa only [Nat.add_comm] using total`,
        'rw [Set.not_nonempty_iff_eq_empty] at nonempty',
        'rw [nonempty, Set.ncard_empty]',
        'omega',
      ],
    },
    {
      level: 2,
      title: 'IMO 1975, Problem 1: Pairing two sorted sequences',
      upstream: 'Imo1975P1.imo1975_p1',
      hint: /sum of squares of the second sequence/,
      tactics: [
        `have expand (z : ℕ → ℝ) :
    (∑ i ∈ Finset.Icc 1 n, (x i - z i) ^ 2) =
      (∑ i ∈ Finset.Icc 1 n, x i ^ 2) +
      (∑ i ∈ Finset.Icc 1 n, z i ^ 2) -
      2 * (∑ i ∈ Finset.Icc 1 n, x i * z i) := by
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_assoc, ← Finset.mul_sum]
  ring`,
        `have squares :
    (∑ i ∈ Finset.Icc 1 n, y (σ i) ^ 2) = ∑ i ∈ Finset.Icc 1 n, y i ^ 2 :=
  Equiv.Perm.sum_comp σ (Finset.Icc 1 n) (fun i => y i ^ 2) hσ`,
        `have products :
    (∑ i ∈ Finset.Icc 1 n, x i * y (σ i)) ≤ ∑ i ∈ Finset.Icc 1 n, x i * y i :=
  (AntitoneOn.monovaryOn hx hy).sum_mul_comp_perm_le_sum_mul hσ`,
        'rw [expand y, expand (fun i => y (σ i)), squares]',
        'linarith only [products]',
      ],
    },
    {
      level: 3,
      title: 'IMO 1975, Problem 2: Repeating remainders in a sequence',
      upstream: 'Imo1975P2.imo1975_p2',
      hint: /fixed term as a modulus/,
      tactics: [
        'intro i n₀',
        'have modulus := apos i',
        'have remainderNonneg (j : ℕ) : 0 ≤ a j % a i := Int.emod_nonneg _ (ne_of_gt modulus)',
        `let residue (j : ℕ) : Fin (a i).natAbs :=
  ⟨(a j % a i).toNat, by
    have less := Int.emod_lt_of_pos (a j) modulus
    have h₁ := Int.toNat_of_nonneg (remainderNonneg j)
    have h₂ := Int.natAbs_of_nonneg modulus.le
    omega⟩`,
        'obtain ⟨t, infinite⟩ := Finite.exists_infinite_fiber residue',
        'have unbounded := Set.Infinite.exists_gt (Set.infinite_coe_iff.mp infinite)',
        'obtain ⟨j, hj, hji⟩ := unbounded (max i n₀)',
        'obtain ⟨n, hn, hnj⟩ := unbounded j',
        'have hresJ : residue j = t := hj',
        'have hresN : residue n = t := hn',
        `have hmod : a j ≡ a n [ZMOD a i] := by
  have h := congrArg Fin.val (hresJ.trans hresN.symm)
  change (a j % a i).toNat = (a n % a i).toNat at h
  change a j % a i = a n % a i
  have hj₀ := remainderNonneg j
  have hn₀ := remainderNonneg n
  omega`,
        'obtain ⟨q, relation⟩ := Int.modEq_iff_dvd.mp hmod',
        'have hdiff : 0 < a n - a j := sub_pos.mpr (strictMono_nat_of_lt_succ ha hnj)',
        `have hq : 0 < q := by
  by_contra! h
  have hp := mul_nonpos_of_nonneg_of_nonpos modulus.le h
  omega`,
        'refine ⟨n, by omega, q.toNat, 1, j, ?_, by omega, by omega, by omega⟩',
        'simp only [Int.toNat_of_nonneg hq.le, Nat.cast_one, one_mul]',
        'linarith only [relation]',
      ],
    },
  ],
  LinearSystems: [
    {
      level: 1,
      title: 'IMO 1965, Problem 2: A homogeneous system',
      upstream: 'Imo1965P2.imo1965_p2',
      hint: /greatest absolute value/,
      tactics: [
        'obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j : Fin 3 => |x j|) Finset.univ_nonempty',
        'have hmax (j : Fin 3) : |x j| ≤ |x i| := hi j (Finset.mem_univ j)',
        'have hterm (j : Fin 3) : a i j * (x i)^2 ≤ (a i j * x j) * x i := by\n  by_cases h : i = j\n  · subst j\n    rw [pow_two, ← mul_assoc]\n  · have hn : a i j < 0 := by simpa only [if_neg h] using hab i j\n    have hprod : x j * x i ≤ (x i)^2 := by\n      calc\n        x j * x i ≤ |x j * x i| := le_abs_self _\n        _ = |x j| * |x i| := abs_mul _ _\n        _ ≤ |x i| * |x i| := mul_le_mul_of_nonneg_right (hmax j) (abs_nonneg _)\n        _ = (x i)^2 := by rw [abs_mul_abs_self, pow_two]\n    have hm := mul_le_mul_of_nonpos_left hprod hn.le\n    linarith only [hm]',
        'have hs := Finset.sum_le_sum (fun j _ => hterm j : ∀ j ∈ Finset.univ, _)',
        'rw [← Finset.sum_mul, ← Finset.sum_mul, heqs i] at hs',
        'simp at hs',
        'have hz : x i = 0 := by\n  by_contra hn\n  have hp := mul_pos (hc i) (sq_pos_of_ne_zero hn)\n  linarith only [hs, hp]',
        'intro j',
        'have hj := hmax j',
        'rw [hz, abs_zero] at hj',
        'exact abs_eq_zero.mp (le_antisymm hj (abs_nonneg _))',
      ],
    },
  ],
  FloorBounds: [
    {
      level: 1,
      title: 'USA 1975, Problem 1a: Two floors against two',
      upstream: 'Usa1975P1.usa1975_p1a',
      hint: /integer parts/,
      tactics: [...floorResidues,
        'have hx0 := Int.floor_nonneg.mpr hx',
        'have hy0 := Int.floor_nonneg.mpr hy',
        'omega',
      ],
    },
    {
      level: 2,
      title: 'USA 1975, Problem 1b: A factorial quotient',
      upstream: 'Usa1975P1.usa1975_p1b',
      hint: /Legendre/,
      tactics: [
        `have floors (x y : ℝ) : ⌊x⌋ + ⌊y⌋ + ⌊3*x+y⌋ + ⌊3*y+x⌋ ≤ ⌊5*x⌋ + ⌊5*y⌋ := by
${[...floorResidues, 'omega'].join('\n').split('\n').map(line => `  ${line}`).join('\n')}`,
        `have quotients (k : ℕ) : m/k + n/k + (3*m+n)/k + (3*n+m)/k ≤ (5*m)/k + (5*n)/k := by
  have h := floors ((m : ℝ)/k) ((n : ℝ)/k)
  have mixed (u v : ℕ) : 3 * ((u : ℝ)/k) + (v : ℝ)/k = ((3*u+v : ℕ) : ℝ)/k := by
    push_cast
    rw [← mul_div_assoc, ← add_div]
  have scaled (u : ℕ) : 5 * ((u : ℝ)/k) = ((5*u : ℕ) : ℝ)/k := by
    push_cast
    rw [mul_div_assoc]
  rw [mixed, mixed, scaled, scaled] at h
  simp only [Int.floor_div_natCast, Int.floor_natCast] at h
  exact_mod_cast h`,
        'apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp',
        'intro p',
        'by_cases hp : Nat.Prime p',
        'let b := Nat.log p (5 * (m+n)) + 1',
        `have legendre (s : ℕ) (hs : s ≤ 5 * (m+n)) :
    s.factorial.factorization p = ∑ i ∈ Finset.Ico 1 b, s / p^i := by
  apply Nat.factorization_factorial hp
  have h := Nat.log_mono_right (b := p) hs
  dsimp [b]
  omega`,
        'repeat rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply]',
        `rw [legendre m (by omega), legendre n (by omega), legendre (3*m+n) (by omega),
  legendre (3*n+m) (by omega), legendre (5*m) (by omega), legendre (5*n) (by omega)]`,
        'simp only [← Finset.sum_add_distrib]',
        'exact Finset.sum_le_sum fun i _ => quotients (p^i)',
        'rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]',
      ],
    },
  ],
  EqualityCases: [
    {
      level: 1,
      title: 'IMO 2008, Problem 2b: Infinitely many rational equality cases',
      upstream: 'Imo2008P2.imo2008_p2b',
      hint: /injective family/,
      tactics: [
        'let t (n : ℕ) : ℚ := (n : ℚ) + 1',
        `let f (n : ℕ) : ℚ × ℚ × ℚ :=
  (-(t n + 1) / (t n)^2, t n / (t n + 1)^2, -(t n * (t n + 1)))`,
        'have ht (n : ℕ) : 0 < t n := by dsimp [t]; positivity',
        `have hf : Function.Injective f := by
  intro m n h
  have he := congrArg (fun s : ℚ × ℚ × ℚ => s.2.2) h
  change -(t m * (t m + 1)) = -(t n * (t n + 1)) at he
  have hfactor : (t m - t n) * (t m + t n + 1) = 0 := by linarith only [he]
  have hpos : 0 < t m + t n + 1 := by linarith only [ht m, ht n]
  have hd := Or.resolve_right (mul_eq_zero.mp hfactor) (ne_of_gt hpos)
  have hcast : (m : ℚ) = (n : ℚ) := by dsimp [t] at hd; linarith only [hd]
  exact_mod_cast hcast`,
        'apply Set.infinite_of_injective_forall_mem hf',
        'intro n',
        'let u := t n',
        'have hu : 0 < u := ht n',
        'let x := -(u + 1) / u^2',
        'let y := u / (u + 1)^2',
        'let z := -(u * (u + 1))',
        'have h1 : 0 < u + 1 := by positivity',
        `have hx : x ≠ 1 := by
  have hxneg : x < 0 := by
    dsimp [x]
    rw [neg_div]
    exact neg_lt_zero.mpr (by positivity)
  exact ne_of_lt (lt_trans hxneg (by positivity))`,
        `have hy : y ≠ 1 := by
  apply ne_of_lt
  dsimp [y]
  apply (div_lt_iff₀ (by positivity)).2
  nlinarith only [hu, sq_nonneg u]`,
        `have hz : z ≠ 1 := by
  have hzneg : z < 0 := by dsimp [z]; exact neg_lt_zero.mpr (by positivity)
  exact ne_of_lt (lt_trans hzneg (by positivity))`,
        `have hp : x * y * z = 1 := by
  dsimp [x, y, z]
  field_simp <;> ring`,
        'refine ⟨x, y, z, rfl, hx, hy, hz, hp, ?_⟩',
        'have hx0 : x - 1 ≠ 0 := sub_ne_zero.mpr hx',
        'have hy0 : y - 1 ≠ 0 := sub_ne_zero.mpr hy',
        'have hz0 : z - 1 ≠ 0 := sub_ne_zero.mpr hz',
        'field_simp; dsimp [x, y, z]; field_simp <;> ring',
      ],
    },
    {
      level: 2,
      title: "IMO 1961, Problem 2a: A bound from Heron's formula",
      upstream: 'Imo1961P2.imo1961_p2a',
      hint: /Compare the squares/,
      tactics: [
        'have h3 : 0 ≤ (3 : ℝ) := by norm_num',
        `have hright : (4 * Real.sqrt 3 * T)^2 = 3 * (16 * T^2) := by
  rw [mul_pow, mul_pow, Real.sq_sqrt h3]
  ring`,
        `have hgap : (a^2 + b^2 + c^2)^2 - (4 * Real.sqrt 3 * T)^2 =
    2 * ((a^2 - b^2)^2 + (b^2 - c^2)^2 + (c^2 - a^2)^2) := by
  rw [hright, h_area]
  ring`,
        'apply nonneg_le_nonneg_of_sq_le_sq',
        'positivity',
        'linarith only [hgap, sq_nonneg (a^2 - b^2), sq_nonneg (b^2 - c^2), sq_nonneg (c^2 - a^2)]',
      ],
    },
    {
      level: 3,
      title: 'IMO 1961, Problem 2b: When the area bound is sharp',
      upstream: 'Imo1961P2.imo1961_p2b',
      hint: /sum of squared differences/,
      tactics: [
        'have h3 : 0 ≤ (3 : ℝ) := by norm_num',
        `have hright : (4 * Real.sqrt 3 * T)^2 = 3 * (16 * T^2) := by
  rw [mul_pow, mul_pow, Real.sq_sqrt h3]
  ring`,
        `have hgap : (a^2 + b^2 + c^2)^2 - (4 * Real.sqrt 3 * T)^2 =
    2 * ((a^2 - b^2)^2 + (b^2 - c^2)^2 + (c^2 - a^2)^2) := by
  rw [hright, h_area]
  ring`,
        'constructor',
        'intro he',
        'rw [he, sub_self] at hgap',
        `have hab : (a^2 - b^2)^2 = 0 := by
  linarith only [hgap, sq_nonneg (a^2 - b^2), sq_nonneg (b^2 - c^2), sq_nonneg (c^2 - a^2)]`,
        `have hbc : (b^2 - c^2)^2 = 0 := by
  linarith only [hgap, sq_nonneg (a^2 - b^2), sq_nonneg (b^2 - c^2), sq_nonneg (c^2 - a^2)]`,
        `exact ⟨(sq_eq_sq₀ (le_of_lt ha) (le_of_lt hb)).1 (sub_eq_zero.mp (sq_eq_zero_iff.mp hab)),
  (sq_eq_sq₀ (le_of_lt hb) (le_of_lt hc)).1 (sub_eq_zero.mp (sq_eq_zero_iff.mp hbc))⟩`,
        'rintro ⟨hab, hbc⟩',
        'rw [hab, hbc] at hgap ⊢',
        'have hzero : 2 * ((c^2 - c^2)^2 + (c^2 - c^2)^2 + (c^2 - c^2)^2) = 0 := by ring',
        'rw [hzero] at hgap',
        'apply (sq_eq_sq₀ (by positivity) (by positivity)).1',
        'exact sub_eq_zero.mp hgap',
      ],
    },
  ],
  FiniteSums: [
    {
      level: 1,
      title: 'USA 1999, Problem 4: A large term in a finite sum',
      upstream: 'Usa1999P4.usa1999_p4',
      hint: /two gaps/,
      tactics: [
        'classical',
        'by_contra! h',
        'have inhabited : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩',
        `have lower (i : Fin n) : 2 - (n : ℝ) < a i := by
  have other : (Finset.univ.erase i).Nonempty := by
    let j : Fin n := ⟨if i.val = 0 then 1 else 0, by split <;> omega⟩
    have different : j ≠ i := by
      intro e
      have ev := congrArg Fin.val e
      dsimp [j] at ev
      split at ev <;> omega
    exact ⟨j, Finset.mem_erase.mpr ⟨different, Finset.mem_univ j⟩⟩
  have positive := Finset.sum_pos (fun j _ => sub_pos.mpr (h j)) other
  have separate := Finset.sum_erase_add Finset.univ (fun j => 2 - a j) (Finset.mem_univ i)
  have total : ∑ j, (2 - a j) = (n : ℝ) * 2 - ∑ j, a j := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [total] at separate
  linarith only [positive, separate, hsum]`,
        `have pointwise (i : Fin n) : (a i)^2 < (4 - (n : ℝ)) * a i + (2 * (n : ℝ) - 4) := by
  have gaps := mul_pos (sub_pos.mpr (h i)) (sub_pos.mpr (lower i))
  linarith only [gaps]`,
        'have total := Finset.sum_lt_sum_of_nonempty inhabited (fun i _ => pointwise i)',
        `rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
  Fintype.card_fin, nsmul_eq_mul] at total`,
        'have hn4 : 4 ≤ n := by omega',
        'have hn4R : (4 : ℝ) ≤ n := by exact_mod_cast hn4',
        'have product := mul_nonneg (sub_nonneg.mpr hn4R) (sub_nonneg.mpr hsum)',
        'linarith only [product, total, hsq]',
      ],
    },
    {
      level: 2,
      title: 'USA 1981, Problem 5: A sum of rounded multiples',
      upstream: 'Usa1981P5.usa1981_p5',
      hint: /largest/,
      tactics: [
        `induction n using Nat.strong_induction_on with
| ind n ih =>
  by_cases hn : n = 0
  · subst n
    simp
  let f (k : ℕ) : ℝ := (⌊(k : ℝ) * x⌋ : ℝ) / k
  have hne : (Finset.Icc 1 n).Nonempty := ⟨n, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 n) f hne
  obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
  let q := n - m
  have hq : q < n := by omega
  have hsum : q + m = n := by omega
  have htail : ∑ k ∈ Finset.Ioc q n, f k ≤ (⌊(m : ℝ) * x⌋ : ℝ) := by
    calc
      ∑ k ∈ Finset.Ioc q n, f k ≤ ∑ _k ∈ Finset.Ioc q n, f m := by
        apply Finset.sum_le_sum
        intro k hk
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hk
        exact hmax k (Finset.mem_Icc.mpr ⟨by omega, hhi⟩)
      _ = (⌊(m : ℝ) * x⌋ : ℝ) := by
        have hcard : n - q = m := by omega
        rw [Finset.sum_const, Nat.card_Ioc, hcard, nsmul_eq_mul]
        have hm0 : (m : ℝ) ≠ 0 := by positivity
        dsimp [f]
        field_simp
  have hsplit : Finset.Icc 1 q ∪ Finset.Ioc q n = Finset.Icc 1 n := by
    ext k
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hdis : Disjoint (Finset.Icc 1 q) (Finset.Ioc q n) := by
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    exact (not_lt_of_ge (Finset.mem_Icc.mp hk).2) (Finset.mem_Ioc.mp hk').1
  have hadd : (⌊(q : ℝ) * x⌋ : ℝ) + (⌊(m : ℝ) * x⌋ : ℝ) ≤ ⌊(n : ℝ) * x⌋ := by
    have hargs : (q : ℝ) * x + (m : ℝ) * x = (n : ℝ) * x := by
      rw [← add_mul, ← Nat.cast_add, hsum]
    have hfloor := Int.le_floor_add ((q : ℝ) * x) ((m : ℝ) * x)
    rw [hargs] at hfloor
    exact_mod_cast hfloor
  change ∑ k ∈ Finset.Icc 1 n, f k ≤ _
  rw [← hsplit, Finset.sum_union hdis]
  exact (add_le_add (ih q hq) htail).trans hadd`,
      ],
    },
  ],
  ProductBounds: [
    {
      level: 1,
      title: 'USA 1997, Problem 5: A common denominator',
      upstream: 'Usa1997P5.usa1997_p5',
      hint: /sum of two cubes/,
      tactics: [
        `have bound (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    1 / (x^3 + y^3 + x*y*z) ≤ z / (x*y*z*(x+y+z)) := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hs : 0 ≤ z * (x+y) * (x-y)^2 := by positivity
  linarith only [hs]`,
        'have h₁ := bound a b c ha hb hc',
        'have h₂ := bound b c a hb hc ha',
        'have h₃ := bound c a b hc ha hb',
        'have e₂ : b*c*a*(b+c+a) = a*b*c*(a+b+c) := by ring',
        'have e₃ : c*a*b*(c+a+b) = a*b*c*(a+b+c) := by ring',
        'have p₂ : b*c*a = a*b*c := by ring',
        'have p₃ : c*a*b = a*b*c := by ring',
        'rw [e₂, p₂] at h₂',
        'rw [e₃, p₃] at h₃',
        `have total : c / (a*b*c*(a+b+c)) + a / (a*b*c*(a+b+c)) +
    b / (a*b*c*(a+b+c)) = 1 / (a*b*c) := by
  field_simp <;> ring`,
        'linarith only [h₁, h₂, h₃, total]',
      ],
    },
    {
      level: 2,
      title: 'IMO 2008, Problem 2a: A square in disguise',
      upstream: 'Imo2008P2.imo2008_p2a',
      hint: /squares of ratios/,
      tactics: [
        'have hx₀ : x-1 ≠ 0 := sub_ne_zero.mpr hx',
        'have hy₀ : y-1 ≠ 0 := sub_ne_zero.mpr hy',
        'have hz₀ : z-1 ≠ 0 := sub_ne_zero.mpr hz',
        `have e : x/(x-1) * (y/(y-1)) + y/(y-1) * (z/(z-1)) + z/(z-1) * (x/(x-1)) =
    x/(x-1) + y/(y-1) + z/(z-1) - 1 := by
  field_simp
  linarith only [h]`,
        'rw [← div_pow, ← div_pow, ← div_pow]',
        'linarith only [e, sq_nonneg (x/(x-1) + y/(y-1) + z/(z-1) - 1)]',
      ],
    },
    {
      level: 3,
      title: 'IMO 2000, Problem 2: Ratios around a cycle',
      upstream: 'Imo2000P2.imo2000_p2',
      hint: /successive ratios/,
      tactics: [
        `have bound (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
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
  linarith only [h₁, h₂]`,
        'have hca : 1/c = a*b := (div_eq_iff (ne_of_gt hc)).2 (Eq.symm habc)',
        "have hc' : c = 1/(a*b) := (eq_div_iff (by positivity)).2 (by linarith only [habc])",
        "rw [hca, hc']",
        `have he : (a-1+1/b)*(b-1+a*b)*(1/(a*b)-1+1/a) =
    (a*b-b+1)*(b-1+a*b)*(1-a*b+b)/(a*b*b) := by
  field_simp <;> ring`,
        'rw [he]',
        'apply (div_le_iff₀ (by positivity)).2',
        'linarith only [bound (a*b) b 1 (by positivity) hb (by positivity)]',
      ],
    },
    {
      level: 4,
      title: 'USA 2011, Problem 1: Balancing pair sums',
      upstream: 'Usa2011P1.usa2011_p1',
      hint: /quadratic constraint/,
      tactics: [
        `have bound (x y z : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hz : x^2+y^2+z^2+(x+y+z)^2 ≤ 4) :
    1/2 * (1 + (y+z)*(z+x)/(x+y)^2) ≤ (x*y+1)/(x+y)^2 := by
  field_simp
  linarith only [hz]`,
        `have mean (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    3 ≤ y*z/x^2 + z*x/y^2 + x*y/z^2 := by
  have cubes (u v w : ℝ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
      3*u*v*w ≤ u^3+v^3+w^3 := by
    have hs : 0 ≤ (u+v+w)*((u-v)^2+(v-w)^2+(w-u)^2) := by positivity
    linarith only [hs]
  field_simp
  linarith only [cubes (y*z) (z*x) (x*y) (by positivity) (by positivity) (by positivity)]`,
        'have h₁ := bound a b c ha hb h',
        'have h₂ := bound b c a hb hc (by linarith only [h])',
        'have h₃ := bound c a b hc ha (by linarith only [h])',
        'have hm := mean (a+b) (b+c) (c+a) (by positivity) (by positivity) (by positivity)',
        'linarith only [h₁, h₂, h₃, hm]',
      ],
    },
    {
      level: 5,
      title: 'IMO 2001, Problem 2: Bounding three radicals',
      upstream: 'Imo2001P2.imo2001_p2',
      hint: /common scale/,
      tactics: [
        `have bound (s x t : ℝ) (hs : 0 < s) (hx : 0 < x) (ht : 0 < t) :
    x*(3*s^2-t)/(2*s^3) ≤ x/Real.sqrt t := by
  have hd : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  apply (div_le_div_iff₀ (by positivity) hd).2
  have he : Real.sqrt t ^ 2 = t := Real.sq_sqrt (le_of_lt ht)
  have hsq : 0 ≤ x*(Real.sqrt t-s)^2*(Real.sqrt t+2*s) := by positivity
  have he' : x*Real.sqrt t * (Real.sqrt t ^ 2) = x*Real.sqrt t*t := by rw [he]
  linarith only [hsq, he']`,
        'let s : ℝ := a+b+c',
        'have hs : 0 < s := by positivity',
        'have h₁ := bound s a (a^2+8*b*c) hs ha (by positivity)',
        'have h₂ := bound s b (b^2+8*c*a) hs hb (by positivity)',
        'have h₃ := bound s c (c^2+8*a*b) hs hc (by positivity)',
        `have sumBound : 1 ≤ a*(3*s^2-(a^2+8*b*c))/(2*s^3) +
    b*(3*s^2-(b^2+8*c*a))/(2*s^3) + c*(3*s^2-(c^2+8*a*b))/(2*s^3) := by
  field_simp
  dsimp only [s]
  have hgap : 0 ≤ a*(b-c)^2 + b*(c-a)^2 + c*(a-b)^2 := by positivity
  linarith only [hgap]`,
        'linarith only [sumBound, h₁, h₂, h₃]',
      ],
    },
  ],
  Divisibility: [
    {
      level: 1,
      title: 'India 1998, Problem 1a: Multiplying quadratic forms',
      upstream: 'India1998P1.india1998_p1a',
      hint: /cross terms to cancel/,
      tactics: ['use a₁ * a₂ - 3 * b₁ * b₂, a₁ * b₂ + a₂ * b₁', 'ring'],
      wrongWitness: { tactics: ['use 0, 0', 'ring'], goal: /= 0 \^ 2 \+ 3 \* 0 \^ 2$/ },
    },
    {
      level: 2,
      title: 'India 1998, Problem 1b: Dividing quadratic forms by seven',
      upstream: 'India1998P1.india1998_p1b',
      hint: /Compare the residues/,
      wrongWitness: { tactics: ['use 0, 0', 'omega'], goal: /^0 \^ 2 \+ 3 \* 0 \^ 2 = n$/ },
      tactics: [
        `have cancel (u v : ℤ) (h : u^2 + 3*v^2 = 7*n) (hd : 7 ∣ u-2*v) :
    ∃ x y : ℤ, x^2 + 3*y^2 = n := by
  obtain ⟨y, hy⟩ := hd
  use v + 2*y, y
  have he : 7 * ((v + 2*y)^2 + 3*y^2) = 7*n := by
    linear_combination h - (u + 2*v + 7*y)*hy
  omega`,
        `have hh : ((a : ZMod 7)^2 + 3*(b : ZMod 7)^2) = 0 := by
  have hz := congrArg (fun t : ℤ => (t : ZMod 7)) hn
  push_cast at hz
  have hseven : (7 : ZMod 7) = 0 := by decide
  simpa [hseven] using hz`,
        'have hthree : (3 : ZMod 7) = -4 := by decide',
        `have hf : ((a : ZMod 7) - 2*b) * ((a : ZMod 7) + 2*b) = 0 := by
  rw [hthree] at hh
  linear_combination hh`,
        'have : Fact (Nat.Prime 7) := ⟨by norm_num⟩',
        'obtain h | h := mul_eq_zero.mp hf',
        'apply cancel a b hn',
        'apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp',
        'push_cast',
        'exact h',
        'apply cancel a (-b) (by simpa only [neg_sq] using hn)',
        'apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp',
        'push_cast',
        'linear_combination h',
      ],
    },
    {
      level: 3,
      title: 'USA 1974, Problem 1: No three-cycle',
      upstream: 'Usa1974P1.usa1974_p1',
      hint: /three absolute distances/,
      tactics: [
        'intro cycle',
        'obtain ⟨ha, hb, hc⟩ := cycle',
        'have hab : a - b ∣ b - c := by simpa only [ha, hb] using Polynomial.sub_dvd_eval_sub a b P',
        'have hbc : b - c ∣ c - a := by simpa only [hb, hc] using Polynomial.sub_dvd_eval_sub b c P',
        'have hca : c - a ∣ a - b := by simpa only [hc, ha] using Polynomial.sub_dvd_eval_sub c a P',
        'have e₁ := Int.natAbs_eq_of_dvd_dvd hab (dvd_trans hbc hca)',
        'have e₂ := Int.natAbs_eq_of_dvd_dvd hbc (dvd_trans hca hab)',
        'rw [Int.natAbs_eq_natAbs_iff] at e₁ e₂',
        'omega',
      ],
    },
    {
      level: 4,
      title: 'IMO 1986, Problem 1: An impossible set of squares',
      upstream: 'Imo1986P1.imo1986_p1',
      hint: /residues modulo sixteen/,
      tactics: [
        `have squareResidue (z : ℤ) :
    z^2 % 16 = 0 ∨ z^2 % 16 = 1 ∨ z^2 % 16 = 4 ∨ z^2 % 16 = 9 := by
  rw [pow_two, Int.mul_emod z z 16]
  have hlo : 0 ≤ z % 16 := Int.emod_nonneg _ (by decide)
  have hhi : z % 16 < 16 := Int.emod_lt_of_pos _ (by decide)
  interval_cases z % 16 <;> decide`,
        'by_cases hp : ∃ p : ℤ, p^2 = 2*d-1',
        'by_cases hq : ∃ q : ℤ, q^2 = 5*d-1',
        'use ⟨13, by simp⟩, ⟨d, by simp⟩',
        'constructor',
        'intro he',
        'exact h13 (Eq.symm (congrArg Subtype.val he))',
        'intro hr',
        'obtain ⟨p, hp⟩ := hp',
        'obtain ⟨q, hq⟩ := hq',
        'obtain ⟨r, hr⟩ := hr',
        'change r^2 = 13*d-1 at hr',
        'have ep := squareResidue p',
        'have eq := squareResidue q',
        'have er := squareResidue r',
        'rw [hp] at ep',
        'rw [hq] at eq',
        'rw [hr] at er',
        'omega',
        'use ⟨5, by simp⟩, ⟨d, by simp⟩',
        'exact ⟨fun he => h5 (Eq.symm (congrArg Subtype.val he)), hq⟩',
        'use ⟨2, by simp⟩, ⟨d, by simp⟩',
        'exact ⟨fun he => h2 (Eq.symm (congrArg Subtype.val he)), hp⟩',
      ],
    },
    {
      level: 5,
      title: 'IMO 1972, Problem 3: A factorial ratio',
      upstream: 'Imo1972P3.imo1972_p3',
      hint: /central binomial coefficient/,
      tactics: [
        'let F (m n : ℕ) := (Nat.factorial (2*m) * Nat.factorial (2*n)) / (Nat.factorial m * Nat.factorial n * Nat.factorial (m+n))',
        `induction n generalizing m with
| zero =>
  use Nat.choose (2*m) m
  have hb := Nat.choose_mul_factorial_mul_factorial (n := 2*m) (k := m) (by omega)
  have hm : 2*m-m = m := by omega
  rw [hm] at hb
  simp only [Nat.mul_zero, Nat.factorial_zero, mul_one, add_zero]
  rw [← hb]
  ring
| succ n ih =>
  zify
  use 4 * (F m n : ℤ) - (F (m+1) n : ℤ)
  rify
  dsimp only [F]
  rw [Nat.cast_div (ih m) (by positivity), Nat.cast_div (ih (m+1)) (by positivity)]
  have hn : 2 * (n+1) = (2*n).succ.succ := by omega
  have hs : m + (n+1) = (m+n).succ := by omega
  have hm : 2 * (m+1) = (2*m).succ.succ := by omega
  have ht : m+1+n = (m+n).succ := by omega
  rw [hn, hs, hm, ht]
  simp only [Nat.factorial_succ]
  push_cast
  field_simp
  ring`,
      ],
    },
    {
      level: 6,
      title: 'IMO 1982, Problem 4: Orbits of a cubic',
      upstream: 'Imo1982P4.imo1982_p4',
      hint: /Reduce the cubic modulo seven/,
      tactics: [
        'obtain ⟨x, y, h⟩ := hxy',
        'constructor',
        `intro he
have hz := congrArg (fun t : ℤ ↦ (t : ZMod 7)) h
rw [he] at hz
push_cast at hz
have hc : (2891 : ZMod 7) = 0 := by decide
rw [hc] at hz
have roots : ∀ a b : ZMod 7, a^3 - 3*a*b^2 + b^3 = 0 → a = 0 ∧ b = 0 := by decide
obtain ⟨hx, hy⟩ := roots (x : ZMod 7) (y : ZMod 7) hz
obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 7).1 hx
obtain ⟨v, hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y 7).1 hy
have hm : (343 : ℤ) ∣ (n : ℤ) := by
  use u^3 - 3*u*v^2 + v^3
  rw [← h, hu, hv]
  ring
rw [he] at hm
norm_num at hm`,
        `have notOrigin : ¬ (x = 0 ∧ y = 0) := by
  intro hz
  rw [hz.1, hz.2] at h
  norm_num at h
  omega
refine ⟨x, y-x, -y, y, -x, x-y, h, ?_, ?_, ?_, ?_, ?_⟩
· rw [← h]
  ring
· rw [← h]
  ring
· by_contra! he
  exact notOrigin ⟨by omega, by omega⟩
· by_contra! he
  exact notOrigin ⟨by omega, by omega⟩
· by_contra! he
  exact notOrigin ⟨by omega, by omega⟩`,
      ],
    },
    {
      level: 7,
      title: 'IMO 1974, Problem 3: A binomial sum modulo five',
      upstream: 'Imo1974P3.imo1974_p3',
      hint: /collect its square-root coefficient/,
      tactics: [
        'intro hd',
        'let s : Zsqrtd 8 := Zsqrtd.sqrtd',
        'let p : Zsqrtd 8 := (s + 1) ^ (2*n+1)',
        `have hs : s ^ 2 = (8 : Zsqrtd 8) := by
  rw [pow_two]
  exact Zsqrtd.dmuld`,
        `have hp (f : ℕ → Zsqrtd 8) (m : ℕ) :
    ∑ i ∈ Finset.range (2*m), f i = ∑ i ∈ Finset.range m, (f (2*i) + f (2*i+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he : 2 * (m + 1) = (2*m+1)+1 := by omega
    rw [he, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc]`,
        'let im : Zsqrtd 8 →+ ℤ := ⟨⟨Zsqrtd.im, rfl⟩, Zsqrtd.im_add⟩',
        `have him : p.im = ∑ k ∈ Finset.range (n + 1),
    (Nat.choose (2*n+1) (2*k+1) : ℤ) * 8 ^ k := by
  have he : 2*n+1+1 = 2*(n+1) := by omega
  dsimp only [p]
  rw [add_pow, he, hp]
  change im (∑ k ∈ Finset.range (n+1), _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  change (s^(2*k) * 1^(2*n+1-2*k) * ↑((2*n+1).choose (2*k)) +
    s^(2*k+1) * 1^(2*n+1-(2*k+1)) * ↑((2*n+1).choose (2*k+1))).im = _
  rw [pow_succ s (2*k), pow_mul s 2 k, hs]
  have h8 : (8 : Zsqrtd 8) = ((8 : ℤ) : Zsqrtd 8) := rfl
  rw [h8, ← Int.cast_pow]
  simp only [s, one_pow, mul_one, Zsqrtd.im_add, Zsqrtd.im_mul, Zsqrtd.re_mul,
    Zsqrtd.re_intCast, Zsqrtd.im_intCast, Zsqrtd.re_natCast, Zsqrtd.im_natCast,
    Zsqrtd.re_sqrtd, Zsqrtd.im_sqrtd]
  ring`,
        'have hz := (ZMod.natCast_eq_zero_iff _ 5).2 hd',
        'push_cast at hz',
        `have hz' : (p.im : ZMod 5) = 0 := by
  rw [him]
  push_cast
  have h8 : (2 : ZMod 5)^3 = 8 := by decide
  simpa only [pow_mul, h8] using hz`,
        `have hbase : (s+1).norm = -7 := by
  norm_num [s, Zsqrtd.norm_def, Zsqrtd.re_add, Zsqrtd.im_add]`,
        `have hnorm : p.norm = (-7)^(2*n+1) := by
  change Zsqrtd.normMonoidHom ((s+1)^(2*n+1)) = _
  rw [map_pow]
  change (s+1).norm ^ (2*n+1) = _
  rw [hbase]`,
        'have hc := congrArg (fun t : ℤ ↦ (t : ZMod 5)) hnorm',
        'rw [Zsqrtd.norm_def] at hc',
        'push_cast at hc',
        'have ht : (-7 : ZMod 5)^2 = -1 := by decide',
        `have hterm : (8 : ZMod 5) * (p.im : ZMod 5) * (p.im : ZMod 5) = 0 := by
  rw [hz']
  ring`,
        'rw [hterm, sub_zero, pow_succ, pow_mul, ht] at hc',
        'have hn : ∀ x : ZMod 5, x*x ≠ 1 * -7 ∧ x*x ≠ (-1) * -7 := by decide',
        'obtain h | h := neg_one_pow_eq_or (ZMod 5) n',
        'rw [h] at hc',
        'exact (hn (p.re : ZMod 5)).1 hc',
        'rw [h] at hc',
        'exact (hn (p.re : ZMod 5)).2 hc',
      ],
    },
  ],
  FunctionBounds: [
    {
      level: 1,
      title: 'IMO 1972, Problem 5: A bound from a functional equation',
      upstream: 'Imo1972P5.imo1972_p5',
      hint: /supremum/,
      tactics: [
        'let M := ⨆ x, ‖f x‖',
        'have upper (x : ℝ) : ‖f x‖ ≤ M := le_ciSup hf2 x',
        'obtain ⟨z, hz⟩ := hf3',
        'have positive : 0 < M := lt_of_lt_of_le (norm_pos_iff.mpr hz) (upper z)',
        'by_contra hn',
        'have hg : 1 < ‖g y‖ := lt_of_not_ge hn',
        'have gypos : 0 < ‖g y‖ := by linarith',
        `have improved (x : ℝ) : ‖f x‖ ≤ M / ‖g y‖ := by
  apply (le_div_iff₀ gypos).2
  have triangle := norm_add_le (f (x + y)) (f (x - y))
  rw [hf1, norm_mul, norm_mul] at triangle
  have two : ‖(2 : ℝ)‖ = 2 := by simp
  rw [two] at triangle
  linarith [upper (x + y), upper (x - y)]`,
        'have bound : M ≤ M / ‖g y‖ := ciSup_le improved',
        'have product := (le_div_iff₀ gypos).1 bound',
        'have larger := mul_lt_mul_of_pos_left hg positive',
        'linarith',
      ],
    },
    {
      level: 2,
      title: 'IMO 1968, Problem 5a: A repeated square-root step',
      upstream: 'Imo1968P5.imo1968_p5a',
      hint: /Every input is a shifted input/,
      tactics: [
        `have lower (x : ℝ) : 1/2 ≤ f x := by
  have step := (hf (x - a)).2
  rw [sub_add_cancel] at step
  linarith [Real.sqrt_nonneg (f (x - a) - (f (x - a))^2)]`,
        `have squareStep (x : ℝ) : (f (x + a) - 1/2)^2 = f x - (f x)^2 := by
  rw [(hf x).2, add_sub_cancel_left]
  exact Real.sq_sqrt (sub_nonneg.mpr (hf x).1)`,
        'refine ⟨a + a, by linarith, ?_⟩',
        'intro x',
        'rw [← add_assoc]',
        `have squares : (f (x + a + a) - 1/2)^2 = (f x - 1/2)^2 := by
  linarith only [squareStep x, squareStep (x + a)]`,
        `have distances := (sq_eq_sq₀ (sub_nonneg.mpr (lower (x + a + a)))
  (sub_nonneg.mpr (lower x))).mp squares`,
        'linarith only [distances]',
      ],
    },
    {
      level: 3,
      title: 'IMO 2011, Problem 3: Vanishing on a half-line',
      upstream: 'Imo2011P3.imo2011_p3',
      hint: /affine upper bound/,
      tactics: [
        `have affine (x t : ℝ) : f t ≤ (t - x) * f x + f (f x) := by
  have bound := hf x (t - x)
  rwa [add_sub_cancel] at bound`,
        `have pair (u v : ℝ) : u * f u + v * f v ≤ (2 * f u) * f v := by
  linarith [affine u (f v), affine v (f u)]`,
        `have lower (x : ℝ) (hx : x < 0) : 0 ≤ f x := by
  have bound : x * f x ≤ 0 := by linarith only [pair x (2 * f x)]
  exact nonneg_of_mul_nonpos_right bound hx`,
        `have upper (x : ℝ) : f x ≤ 0 := by
  by_contra hn
  have hp : 0 < f x := lt_of_not_ge hn
  let s := x - (f (f x) + 1) / f x
  let t := min (-1) s
  have ht : t < 0 := lt_of_le_of_lt (min_le_left (-1) s) (by linarith)
  have hst : t ≤ s := min_le_right (-1) s
  have scaled := mul_le_mul_of_nonneg_right hst hp.le
  have cancel : ((f (f x) + 1) / f x) * f x = f (f x) + 1 :=
    div_mul_cancel₀ _ hp.ne'
  dsimp [s] at scaled
  rw [sub_mul, cancel] at scaled
  linarith [affine x t, lower t ht]`,
        'intro x hx',
        'obtain h | rfl := hx.lt_or_eq',
        'exact le_antisymm (upper x) (lower x h)',
        'have hneg : f (-1) = 0 := le_antisymm (upper (-1)) (lower (-1) (by linarith))',
        'have bound := affine (-1) (-1)',
        'rw [hneg] at bound',
        'exact le_antisymm (upper 0) (by linarith)',
      ],
    },
    {
      level: 4,
      title: 'USA 2000, Problem 1: Too far below the midpoint',
      upstream: 'Usa2000P1.usa2000_p1',
      hint: /Pair each input with its negative/,
      tactics: [
        'intro impossible',
        'obtain ⟨f, hf⟩ := impossible',
        `have growth (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    2 * f 0 + 4 * (n : ℝ) * x ≤ f x + f (-x) := by
  induction n generalizing x with
  | zero =>
    have middle := hf x (-x)
    rw [add_neg_cancel, zero_div] at middle
    have nonnegative := abs_nonneg (x - (-x))
    push_cast
    linarith
  | succ n ih =>
    have right := hf x 0
    have left := hf (-x) 0
    rw [add_zero, sub_zero, abs_of_nonneg hx] at right
    rw [add_zero, sub_zero, abs_neg, abs_of_nonneg hx, neg_div] at left
    have half := ih (x / 2) (by linarith)
    push_cast
    linarith only [left, right, half]`,
        'obtain ⟨n, hn⟩ := exists_nat_gt (f 1 + f (-1) - 2 * f 0)',
        'have h := growth n 1 (by linarith)',
        'have nonnegative : 0 ≤ (n : ℝ) := Nat.cast_nonneg n',
        'linarith',
      ],
    },
    {
      level: 5,
      title: 'IMO 1977, Problem 6: The only possible function',
      upstream: 'Imo1977P6.imo1977_p6',
      hint: /natural lower bound/,
      tactics: [
        `have bound (k : ℕ) (n : ℕ+) (hn : k ≤ (n : ℕ)) : k ≤ (f n : ℕ) := by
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
    omega`,
        'have lower (n : ℕ+) : n ≤ f n := bound n n (by omega)',
        `have step (i : ℕ) : f i.succPNat < f (i + 1).succPNat := by
  exact lt_of_le_of_lt (lower (f i.succPNat)) (h i.succPNat)`,
        'have mono : StrictMono (fun i : ℕ => f i.succPNat) := strictMono_nat_of_lt_succ step',
        `have mono' : Monotone f := by
  intro x y hxy
  have hb : x.natPred ≤ y.natPred := PNat.natPred_monotone hxy
  have hc := mono.monotone hb
  simpa only [PNat.succPNat_natPred] using hc`,
        'intro n',
        'apply le_antisymm _ (lower n)',
        'by_contra hne',
        'have hp : n < f n := lt_of_not_ge hne',
        'have hk : (n : ℕ) < (f n : ℕ) := hp',
        `have hs : n + 1 ≤ f n := by
  change (n : ℕ) + 1 ≤ (f n : ℕ)
  omega`,
        "exact (not_lt_of_ge (mono' hs)) (h n)",
      ],
    },
    {
      level: 6,
      title: 'IMO 1987, Problem 4: An odd gap',
      upstream: 'Imo1987P4.imo1987_p4',
      hint: /numbers omitted by one application/,
      tactics: [
        'intro impossible',
        'obtain ⟨f, hf⟩ := impossible',
        `have injective : Function.Injective f := by
  intro x y hxy
  have hx := hf x
  rw [hxy, hf y] at hx
  omega`,
        "let R := f '' (Set.univ : Set ℕ)",
        'let A := (Set.univ : Set ℕ) \\ R',
        "let B := f '' A",
        'have subR : R ⊆ (Set.univ : Set ℕ) := Set.subset_univ R',
        "have sub : f '' R ⊆ R := Set.image_mono subR",
        "have hB : B = R \\ (f '' R) := Set.image_sdiff injective Set.univ R",
        String.raw`have union : A ∪ B = (Set.univ : Set ℕ) \ (f '' R) := by
  rw [hB]
  exact Set.sdiff_union_sdiff_cancel subR sub`,
        `have range : f '' R = Set.Ici 1987 := by
  ext x
  change x ∈ f '' (f '' (Set.univ : Set ℕ)) ↔ 1987 ≤ x
  simp only [Set.mem_image, Set.mem_univ, true_and, exists_exists_eq_and, hf]
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := hx
    omega
  · intro hx
    exact ⟨x - 1987, by omega⟩`,
        `have initial : A ∪ B = Set.Iio 1987 := by
  rw [union, range]
  ext x
  simp`,
        `have apart : Disjoint A B := by
  rw [hB]
  exact Set.disjoint_left.mpr (fun x hx hy => hx.2 hy.1)`,
        `have finite : (A ∪ B).Finite := by
  rw [initial]
  exact Set.finite_lt_nat _`,
        'obtain ⟨finA, finB⟩ := Set.finite_union.mp finite',
        `have count : (A ∪ B).ncard = 1987 := by
  rw [initial, ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]`,
        'rw [Set.ncard_union_eq apart finA finB] at count',
        'have equicard : B.ncard = A.ncard := Set.ncard_image_of_injective _ injective',
        'omega',
      ],
    },
  ],
  SquaredGaps: [
    {
      level: 1,
      title: 'IMO 1984, Problem 1: A cubic on the simplex',
      upstream: 'Imo1984P1.imo1984_p1',
      hint: /sum constraint/,
      tactics: [
        'obtain ⟨hx, hy, hz⟩ := h₀',
        'constructor',
        'have hxy : 0 ≤ x * y * (1 - z) := mul_nonneg (mul_nonneg hx hy) (by linarith)',
        'have hyz : 0 ≤ y * z * (1 - x) := mul_nonneg (mul_nonneg hy hz) (by linarith)',
        'have hzx : 0 ≤ z * x := mul_nonneg hz hx',
        'linarith only [hxy, hyz, hzx]',
        `have hform : x * y + y * z + z * x - 2 * x * y * z =
    x * (1 - x) + (1 - 2 * x) * (y * z) := by
  linear_combination x * h₁`,
        'rw [hform]',
        'by_cases h : 0 ≤ 1 - 2 * x',
        `have hcap : y * z ≤ (1 - x)^2 / 4 := by
  have hsum : 1 - x = y + z := by linarith
  rw [hsum]
  nlinarith only [sq_nonneg (y - z)]`,
        'have hmul := mul_le_mul_of_nonneg_left hcap h',
        'have hgap : 0 ≤ (x - 1 / 3)^2 * (x / 2 + 1 / 12) := by positivity',
        'linarith only [hmul, hgap]',
        'have hmul : (1 - 2 * x) * (y * z) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg hy hz)',
        'nlinarith only [hmul, sq_nonneg (x - 1 / 2)]',
      ],
    },
    {
      level: 2,
      title: 'USA 1975, Problem 2: Four cross distances',
      upstream: 'Usa1975P2.usa1975_p2',
      hint: /squared norm/,
      tactics: [
        'have h := sq_nonneg ‖(A + B) - (C + D)‖',
        'simp only [norm_sub_sq_real, norm_add_sq_real, inner_add_left, inner_add_right] at h ⊢',
        'linarith only [h]',
      ],
    },
    {
      level: 3,
      title: 'IMO 1995, Problem 2: Reciprocal squares',
      upstream: 'Imo1995P2.imo1995_p2',
      hint: /product constraint/,
      tactics: [
        `have bound (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxyz : x * y * z = 1) :
    1 / x - (1 / y + 1 / z) / 4 ≤ 1 / (x^3 * (y + z)) := by
  have hd : x * (y + z) = 1 / y + 1 / z := by
    field_simp
    linear_combination (y + z) * hxyz
  have he : 1 / (x^3 * (y + z)) = (1 / x)^2 / (1 / y + 1 / z) := by
    rw [← hd]
    field_simp <;> ring
  rw [he]
  apply (le_div_iff₀ (by positivity)).2
  nlinarith only [sq_nonneg (1 / x - (1 / y + 1 / z) / 2)]`,
        'have ba := bound a b c ha hb hc habc',
        'have hbc : b * c * a = 1 := by linear_combination habc',
        'have hca : c * a * b = 1 := by linear_combination habc',
        'have bb := bound b c a hb hc ha hbc',
        'have bc := bound c a b hc ha hb hca',
        `have hp : (1 / a) * (1 / b) * (1 / c) = 1 := by
  field_simp
  linarith only [habc]`,
        'have hw : (1 / 3 : ℝ) + 1 / 3 + 1 / 3 = 1 := by norm_num',
        `have ham := Real.geom_mean_le_arith_mean3_weighted (by positivity) (by positivity)
  (by positivity) (by positivity : 0 ≤ 1 / a) (by positivity : 0 ≤ 1 / b)
  (by positivity : 0 ≤ 1 / c) hw`,
        `rw [← Real.mul_rpow (by positivity) (by positivity),
  ← Real.mul_rpow (by positivity) (by positivity), hp, Real.one_rpow] at ham`,
        'linarith only [ba, bb, bc, ham]',
      ],
    },
    {
      level: 4,
      title: 'USA 1988, Problem 2: The spread of three roots',
      upstream: 'Usa1988P2.usa1988_p2',
      hint: /coefficients of degrees one and two/,
      tactics: [
        `have expanded : (X - C r) * (X - C s) * (X - C t) =
    X ^ 3 + C (-(r + s + t)) * X ^ 2 + C (r*s + s*t + t*r) * X + C (-(r*s*t)) := by
  simp only [map_neg, map_add, map_mul]
  ring`,
        'rw [expanded] at hroots',
        'have h₂ := congrArg (fun p : Polynomial ℝ => p.coeff 2) hroots',
        'have h₁ := congrArg (fun p : Polynomial ℝ => p.coeff 1) hroots',
        `norm_num only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
  Polynomial.coeff_X, Polynomial.coeff_C, reduceIte, MulZeroClass.mul_zero, mul_one, zero_add, add_zero] at h₂ h₁`,
        `have hval : a ^ 2 - 3 * b = r ^ 2 + s ^ 2 + t ^ 2 - (r*s + s*t + t*r) := by
  rw [← h₂, ← h₁]
  ring`,
        'constructor',
        'rw [hval]',
        'nlinarith only [sq_nonneg (r - s), sq_nonneg (s - t), sq_nonneg (r - t)]',
        'have spread : 0 ≤ r - t := by linarith',
        'apply (Real.sqrt_le_left spread).2',
        'rw [hval]',
        'nlinarith only [mul_nonneg (sub_nonneg.mpr hrs) (sub_nonneg.mpr hst)]',
      ],
    },
  ],
  CyclicBounds: [
    {
      level: 1,
      title: 'USA 1980, Problem 5: Fractions on the unit interval',
      upstream: 'Usa1980P5.usa1980_p5',
      hint: /common denominator/,
      tactics: [
        'obtain ⟨hx0, hx1⟩ := hx',
        'obtain ⟨hy0, hy1⟩ := hy',
        'obtain ⟨hz0, hz1⟩ := hz',
        'have hp : 0 ≤ (1 - x) * (1 - y) * (1 - z) := mul_nonneg (mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hy1)) (sub_nonneg.mpr hz1)',
        'have hs : 0 ≤ x + y + z := by positivity',
        'by_cases hzero : 0 = x + y + z',
        'have ex : x = 0 := by linarith',
        'have ey : y = 0 := by linarith',
        'have ez : z = 0 := by linarith',
        'rw [ex, ey, ez]',
        'norm_num',
        'have hpos : 0 < x + y + z := lt_of_le_of_ne hs hzero',
        'have bx : x / (y + z + 1) ≤ x / (x + y + z) := div_le_div_of_nonneg_left hx0 hpos (by linarith)',
        'have by\' : y / (z + x + 1) ≤ y / (x + y + z) := div_le_div_of_nonneg_left hy0 hpos (by linarith)',
        'have bz : z / (x + y + 1) ≤ z / (x + y + z) := div_le_div_of_nonneg_left hz0 hpos (by linarith)',
        'have hone : x / (x + y + z) + y / (x + y + z) + z / (x + y + z) = 1 := by rw [← add_div, ← add_div, div_self hpos.ne\']',
        'linarith only [bx, by\', bz, hone, hp]',
      ],
    },
    {
      level: 2,
      title: 'USA 2003, Problem 5: Three squared ratios',
      upstream: 'Usa2003P5.usa2003_p5',
      hint: /share of the total/,
      tactics: [
        'have bound (u v w : ℝ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :\n    (2*u+v+w)^2/(2*u^2+(v+w)^2) ≤ (4*u + (4/3)*(u+v+w))/(u+v+w) := by\n  apply (div_le_div_iff₀ (by positivity) (by positivity)).2\n  have hs : 0 ≤ (2*u-v-w)^2 * (5*u+v+w) := by positivity\n  linarith only [hs]',
        'have ba := bound a b c ha hb hc',
        'have bb := bound b c a hb hc ha',
        'have bc := bound c a b hc ha hb',
        'have es : b + c + a = a + b + c := by ring',
        'have et : c + a + b = a + b + c := by ring',
        'rw [es] at bb',
        'rw [et] at bc',
        'have hsum : (4*a + (4/3)*(a+b+c))/(a+b+c) + (4*b + (4/3)*(a+b+c))/(a+b+c) + (4*c + (4/3)*(a+b+c))/(a+b+c) = 8 := by\n  have hpos : 0 < a + b + c := by positivity\n  field_simp\n  <;> ring',
        'linarith only [ba, bb, bc, hsum]',
      ],
    },
    {
      level: 3,
      title: 'IMO 2005, Problem 3: Fifth powers and squares',
      upstream: 'Imo2005P3.imo2005_p3',
      hint: /sum of the three squares/,
      tactics: [
        'have bound (u v w : ℝ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hp : 1 ≤ u * v * w) :\n    (u ^ 2 - v * w) / (u ^ 2 + v ^ 2 + w ^ 2) ≤ (u ^ 5 - u ^ 2) / (u ^ 5 + v ^ 2 + w ^ 2) := by\n  apply (div_le_div_iff₀ (by positivity) (by positivity)).2\n  apply le_of_mul_le_mul_left _ hu\n  have hs : 0 ≤ (u ^ 3 - 1) ^ 2 * (v ^ 2 + w ^ 2) := by positivity\n  have ht : 0 ≤ (u * v * w - 1) * (u ^ 5 + v ^ 2 + w ^ 2) := mul_nonneg (sub_nonneg.mpr hp) (by positivity)\n  nlinarith only [hs, ht]',
        'have bx := bound x y z hx hy hz h',
        'have by\' := bound y z x hy hz hx (by nlinarith only [h])',
        'have bz := bound z x y hz hx hy (by nlinarith only [h])',
        'have es : y ^ 2 + z ^ 2 + x ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by ring',
        'have et : z ^ 2 + x ^ 2 + y ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by ring',
        'rw [es] at by\'',
        'rw [et] at bz',
        'have hsum : 0 ≤ (x ^ 2 - y * z) / (x ^ 2 + y ^ 2 + z ^ 2) + (y ^ 2 - z * x) / (x ^ 2 + y ^ 2 + z ^ 2) + (z ^ 2 - x * y) / (x ^ 2 + y ^ 2 + z ^ 2) := by\n  rw [← add_div, ← add_div]\n  apply div_nonneg _ (by positivity)\n  nlinarith only [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]',
        'linarith only [bx, by\', bz, hsum]',
      ],
    },
  ],
  PrimePatterns: [
    {
      level: 1,
      title: 'IMO 1959, Problem 1: Consecutive multiples',
      upstream: 'Imo1959P1.imo1959_p1',
      hint: /any common divisor must divide one/,
      tactics: [
        'intro n',
        "apply Nat.coprime_of_dvd'",
        'intro d _ ha hb',
        'obtain ⟨u, hu⟩ := ha',
        'obtain ⟨v, hv⟩ := hb',
        'have h : d * (3 * v) = d * (2 * u) + 1 := by\n  calc\n    d * (3 * v) = 3 * (d * v) := by ring\n    _ = 2 * (d * u) + 1 := by omega\n    _ = d * (2 * u) + 1 := by ring',
        'have hnot : ¬ 3 * v ≤ 2 * u := by\n  intro hle\n  have hmul := Nat.mul_le_mul_left d hle\n  omega',
        'have hlt : 2 * u < 3 * v := by omega',
        'exact ⟨3 * v - 2 * u, by rw [Nat.mul_sub_left_distrib]; omega⟩',
      ],
    },
    {
      level: 2,
      title: 'IMO 1969, Problem 1: Always composite',
      upstream: 'Imo1969P1.imo1969_p1',
      hint: /difference of squares/,
      tactics: [
        'let f (i : ℕ) := 4 * (i + 2) ^ 4',
        'have hf : StrictMono f := ((strictMono_id.add_const 2).nat_pow (by decide)).const_mul (by decide)',
        'apply Set.infinite_of_injective_forall_mem hf.injective',
        'intro i n',
        'let m : ℤ := (i : ℤ) + 2',
        'have hm : 2 ≤ m := by omega',
        'have hlarge (x : ℤ) : 1 < (x ^ 2 + m ^ 2).natAbs := by\n  have hx : 1 < x ^ 2 + m ^ 2 := by\n    nlinarith [sq_nonneg x, sq_nonneg (m - 2)]\n  exact_mod_cast lt_of_lt_of_le hx Int.le_natAbs',
        'change ¬ Nat.Prime (n ^ 4 + 4 * (i + 2) ^ 4)',
        "apply Int.not_prime_of_int_mul (hlarge (↑n - m)).ne' (hlarge (↑n + m)).ne'",
        'push_cast',
        'dsimp [m]',
        'ring',
      ],
    },
    {
      level: 3,
      title: 'IMO 1964, Problem 1b: Powers modulo seven',
      upstream: 'Imo1964P1.imo1964_p1b',
      hint: /increase its exponent by three/,
      tactics: [
        'intro hd',
        'have hz := (ZMod.natCast_eq_zero_iff (2 ^ n + 1) 7).2 hd',
        'push_cast at hz',
        'have hn : n = 3 * (n / 3) + n % 3 := by omega',
        'have hcycle : (2 : ZMod 7) ^ 3 = 1 := by decide',
        'rw [hn, pow_add, pow_mul, hcycle, one_pow, one_mul] at hz',
        'have hr : n % 3 < 3 := by omega',
        'interval_cases n % 3 <;> contradiction',
      ],
    },
  ],
}
