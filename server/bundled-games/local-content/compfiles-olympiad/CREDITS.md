# Credits and source pins

The game scaffold is adapted from Lean4Game’s `GameSkeleton` (see
[`LICENSE-GameSkeleton`](LICENSE-GameSkeleton)). Player-facing explanations and
hints are original to the game.

The upstream source is [Compfiles at
`d5377252e05b2a66b3d79974987dbe04e153f588`](https://github.com/dwrensha/compfiles/tree/d5377252e05b2a66b3d79974987dbe04e153f588).
Its Apache 2.0 license is reproduced in [`LICENSE`](LICENSE). Compfiles is not
an imported Lake dependency.

## Per-level attribution

| World and level | Source |
| --- | --- |
| Inequalities 1: Factor the gap | Original warm-up based on the polynomial gap in [Compfiles/Imo1964P2.lean](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1964P2.lean). |
| Inequalities 2: IMO 1964, Problem 2 | Adapts the statement and symmetry argument in [Compfiles/Imo1964P2.lean](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1964P2.lean) by using nonnegative inputs and the warm-up factorization. |
| Number Theory 1: Find the quotient | Extracts the divisibility witness from Sara Díaz Real’s proof in [Compfiles/Imo2001P6.lean](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo2001P6.lean) into a standalone warm-up. |
| Number Theory 2: IMO 2001, Problem 6 | Adapts Sara Díaz Real’s statement and prime-divisor argument in [Compfiles/Imo2001P6.lean](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo2001P6.lean) to reuse the warm-up. |
| Prime Patterns 1: IMO 1959, Problem 1 | Keeps Kevin Lacker’s statement from [Compfiles/Imo1959P1.lean](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1959P1.lean); the scaled-difference proof uses explicit divisibility witnesses. Compfiles credits [Mathlib Archive](https://github.com/leanprover-community/mathlib4/blob/master/Archive/Imo/Imo1959Q1.lean). |
| Prime Patterns 2: IMO 1969, Problem 1 | Keeps Kevin Lacker’s statement from [Compfiles/Imo1969P1.lean](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1969P1.lean); checks the fourth-power factorization locally and keeps the family and its properties inside the proof. Compfiles credits [Mathlib Archive](https://github.com/leanprover-community/mathlib4/blob/master/Archive/Imo/Imo1969Q1.lean). |
| Prime Patterns 3: IMO 1964, Problem 1b | Keeps the unconditional divisibility statement from [Compfiles/Imo1964P1.lean](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1964P1.lean) by David Renshaw, Anand Rao, and Harald Carlens. The game checks the three residues in `ZMod 7`. Part 1a depends on the upstream answer declaration and is not covered by this level. |
| Cyclic Bounds 1: USA 1980, Problem 5 | Keeps the statement from [Compfiles/Usa1980P5.lean](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Usa1980P5.lean) (Goedel-Prover-V2); bounds the sum by one after separating the all-zero case. |
| Cyclic Bounds 2: USA 2003, Problem 5 | Keeps Evan Chen’s statement from [Compfiles/Usa2003P5.lean](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Usa2003P5.lean); proves the cyclic estimate using a termwise bound checked inside the proof. |
| Cyclic Bounds 3: IMO 2005, Problem 3 | Keeps Manuel Candales’s statement from [Compfiles/Imo2005P3.lean](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo2005P3.lean); proves Boreico’s termwise bound by cross multiplication and a squared factor. |
| Squared Gaps 1: IMO 1984, Problem 1 | Keeps both bounds from [Compfiles/Imo1984P1.lean](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1984P1.lean) (InternLM-MATH LEAN Formalizer v0.1 and Hongyu Ouyang); splits on the sign of the coefficient of `y * z` and uses square bounds. |
| Squared Gaps 2: USA 1975, Problem 2 | Keeps Abdelmouksit Sagueni’s inner-product-space statement from [Compfiles/Usa1975P2.lean](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Usa1975P2.lean); expands the gap as the squared norm of the difference of the pair sums. |
| Squared Gaps 3: IMO 1995, Problem 2 | Keeps Zheng Yuan’s statement from [Compfiles/Imo1995P2.lean](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1995P2.lean); bounds each fraction by completing a square in reciprocals, then applies AM–GM. |
| Squared Gaps 4: USA 1988, Problem 2 | Keeps both bounds and the polynomial factorization from [Compfiles/Usa1988P2.lean](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Usa1988P2.lean) (Kimi K3); compares coefficients directly rather than differentiating. Compfiles credits [the Kalva contest archive](https://prase.cz/kalva/usa/usoln/usol882.html) for the mathematical argument. |

Compfiles credits the [Mathlib Archive proof](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Archive/Imo/Imo2001Q6.lean)
for IMO 2001 Problem 6. The game uses Mathlib but does not import that Archive module.

### Function Bounds

- **IMO 1972, Problem 5:** [pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1972P5.lean), copyright © 2020 Ruben Van de Velde and Stanislas Polu, Apache 2.0. The upstream file credits Mathlib’s Archive for its solution. This level retains the pinned boundedness hypothesis and norm bound, with original player instructions and a hand-written supremum proof using the norm triangle inequality. It does not import the Archive solution.
- **IMO 1968, Problem 5a:** [pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1968P5.lean), David Renshaw (2023). Expands the upstream abbreviation `P a f` into its two hypotheses: positive shift and the pointwise radicand and shift conditions. This is just unfolding and splitting a conjunction; the period conclusion is unchanged. Part 5b is a separate construction and is not covered by this level.
- **IMO 2011, Problem 3:** [pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo2011P3.lean), David Renshaw (2021). Keeps the statement and formalizes the affine-bound argument with an explicit input forcing the bound below zero. Compfiles credits the [official shortlist](https://www.imo-official.org/problems/IMO2011SL.pdf).
- **USA 2000, Problem 1:** [pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Usa2000P1.lean), David Renshaw (2023). Keeps the nonexistence statement and uses induction on the symmetric sum rather than normalizing the function. Compfiles credits an informal solution from Art of Problem Solving.

- **IMO 1977, Problem 6:** [pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1977P6.lean), Tian Chen (2021). Keeps the positive-natural statement and proves the lower bound by induction directly on bounds for positive inputs. Compfiles credits [Mathlib Archive](https://github.com/leanprover-community/mathlib4/blob/master/Archive/Imo/Imo1977Q6.lean).
- **IMO 1987, Problem 4:** [pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1987P4.lean), David Renshaw (2023). Keeps the nonexistence statement and counts the complementary ranges using finite set cardinalities.

### Divisibility and Integer Identities

- **India 1998, Problem 1a and 1b:** [pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/India1998P1.lean), David Renshaw (2023). The two levels keep the separate existential statements. Part 1a uses the conjugate form of the product identity; part 1b factors in `ZMod 7` and reconstructs both witnesses from one integer divisibility witness, allowing a sign change.
- **USA 1974, Problem 1:** [pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Usa1974P1.lean), Maximiliano Onofre Martínez (2025). Keeps the three-cycle exclusion and uses equality of the three absolute differences.
- **IMO 1986, Problem 1:** [pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1986P1.lean), Moritz Firsching (2023). Keeps the finite-set witnesses and proves the contradiction by reducing the three possible squares modulo sixteen.
- **IMO 1972, Problem 3:** [pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1972P3.lean), Hongyu Ouyang (2024). Keeps the exact natural-number divisibility statement and adapts the binomial base case and factorial recurrence into a local proof.

- **IMO 1982, Problem 4:** [pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1982P4.lean), InternLM-MATH LEAN Formalizer v0.1 and Goedel-Prover-V2 (2024). Keeps both the obstruction and the existence of three pairwise distinct representations. The proof checks the zeros modulo seven and writes out the three-element orbit.
- **IMO 1974, Problem 3:** [pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1974P3.lean), Roozbeh Yousefzadeh (2025). Keeps the exact binomial sum and adapts the norm argument by mapping the grouped expansion through an additive homomorphism. Compfiles credits [IMO Steps](https://github.com/roozbeh-yz/IMO-Steps/blob/main/imo_proofs/imo_1974_p3.lean).

### Products and Ratios

- **USA 1997, Problem 5:** [pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Usa1997P5.lean), Evan Chen (2025). Keeps the inequality and bounds each reciprocal using the same denominator.
- **IMO 2008, Problem 2a:** [pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo2008P2.lean), Manuel Candales (2021). Keeps the real inequality and obtains the square directly from the three ratios. Compfiles credits [Mathlib Archive](https://github.com/leanprover-community/mathlib4/blob/master/Archive/Imo/Imo2008P2.lean). Part 2b is playable separately in Equality Cases.
- **IMO 2000, Problem 2:** [pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo2000P2.lean), David Renshaw (2024). Keeps the statement and reduces it to a symmetric polynomial inequality proved by ordering the auxiliary variables.
- **USA 2011, Problem 1:** [pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Usa2011P1.lean), Evan Chen (2025). Keeps the statement and termwise comparison, proving the mean inequality through the sum-of-squares identity for three cubes. The upstream proof credits [Evan Chen’s contest notes](https://web.evanchen.cc/exams/USAMO-2011-notes.pdf).
- **IMO 2001, Problem 2:** [pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo2001P2.lean), Tian Chen (2021). Keeps the radical inequality and bounds each term using a square and a common scale. Compfiles credits [Mathlib Archive](https://github.com/leanprover-community/mathlib4/blob/master/Archive/Imo/Imo2001Q2.lean).

### Equality Cases

- **IMO 2008, Problem 2b:** [pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo2008P2.lean), Manuel Candales (2021). Unfolds `rationalSolutions` without changing its conditions. Uses the upstream parametrization but proves infinitude directly by injecting the natural numbers, with distinctness witnessed by the third coordinate.

- **IMO 1961, Problems 2a and 2b:** [pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1961P2.lean), copyright © 2025 lean-tom (with assistance from Gemini). The two levels retain their separate hypotheses, including the positive area assumption only in part (b). Both calculate the squared gap inside the proof, and part (b) uses nonnegativity to recover equality from equal squares.

### Finite Sum Bounds

- **USA 1999, Problem 4:** [pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Usa1999P4.lean), Kimi K3 (2026). Keeps the finite-sequence statement, including unrestricted signs, and uses a secant bound for the square. The upstream proof credits [Evan Chen’s contest notes](https://web.evanchen.cc/exams/USAMO-1999-notes.pdf).

- **USA 1981, Problem 5:** [pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Usa1981P5.lean), David Renshaw (2023). Keeps the pinned statement for all real inputs and the empty sum at zero. The proof splits off a block whose length is the index of a largest summand.

### Floors and Factorials

- **USA 1975, Problems 1a and 1b:** [pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Usa1975P1.lean), copyright © 2026 pacmanboss256, authors Pacmanboss256 and hillosanation. Both levels retain the pinned statements, including zero inputs for the natural-number divisibility claim. The floor proof bounds integer residues directly; part (b) retains the individual floors and compares prime exponents using Mathlib's Legendre formula. Compfiles credits Art of Problem Solving and [the Lean Zulip discussion](https://leanprover.zulipchat.com/#narrow/channel/217875-Is-there-code-for-X.3F/topic/Sylvester-Schur.3A.20.20p-adic.20valuation/near/525085669).

### Linear Systems

- **IMO 1965, Problem 2:** [pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1965P2.lean), David Renshaw (2024). Keeps all three hypotheses and chooses a maximal coordinate directly. The proof multiplies its row equation by that coordinate and bounds the sum term by term, without permuting the system.

### Products and Cycles

- **IMO 1967, Problem 3** keeps the integer products and all hypotheses from the Compfiles formalization, copyright © 2025 Roozbeh Yousefzadeh, Apache 2.0. The proof factors the differences, expresses the products over consecutive indices, and cancels the prime after adjoining it to the positive block. [Pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1967P3.lean), [IMO-Steps formalization credited by Compfiles](https://github.com/roozbeh-yz/IMO-Steps/blob/main/Lean_v20/imo_proofs/imo_1967_p3.lean).
- **IMO 1968, Problem 3** keeps John Maar’s zero-tail encoding of cycles on indices zero through `n` and all three cardinality statements. The proof sums completed squares. Copyright © 2024 The Compfiles Contributors, Apache 2.0. [Pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1968P3.lean).
- **IMO 1973, Problem 5** keeps the affine-map, composition, inverse, and individual fixed-point hypotheses. The proof uses surjectivity to compare the two compositions without writing down their inverses. InternLM-MATH LEAN Formalizer v0.1 and Shahar Blumentzvaig, copyright © 2024 The Compfiles Contributors, Apache 2.0. [Pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1973P5.lean).
- **IMO 1973, Problem 6** keeps all three strict bounds and constructs the same adjacent indices with named proofs of their range bounds. The proof increases a sequence of geometric weighted sums by a small uniform correction. Constantin Seebach, copyright © 2026 The Compfiles Contributors, Apache 2.0. [Pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1973P6.lean).

### Olympiad Methods

- **IMO 1963, Problem 5:** [pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1963P5.lean), Hongyu Ouyang (2024). Keeps the trigonometric identity and uses the sine of three times the angle to telescope.

- **IMO 1964, Problem 4:** [pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1964P4.lean), David Renshaw (2023). Keeps the two finite types and symmetric topic function. Applies the same finite-set pigeonhole argument twice.

- **IMO 1971, Problem 6:** [pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1971P6.lean), lean-tom with assistance from Gemini (2026). Unfolds the row, column and total sums, including the unchanged positive-size condition, and compares separate minima for rows and columns.

- **IMO 1971, Problem 3:** [pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1971P3.lean), InternLM-MATH LEAN Formalizer v0.1 and Constantin Seebach (2024). Keeps the infinite pairwise coprime set over positive exponents. The game swaps the arguments of `Nat.Coprime`, which preserves the claim by `Nat.coprime_comm`. The proof uses an extra factor of two to ensure growth. Compfiles credits [pf02’s solution](https://artofproblemsolving.com/wiki/index.php/1971_IMO_Problems/Problem_3).

- **IMO 1971, Problem 5:** [pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1971P5.lean), David Renshaw and Benpigchu (2024). Keeps the Euclidean-plane construction and uses the two translated neighbor sets directly to count neighbors in each copy.

### Trigonometry and Sums

- **IMO 1966, Problem 4.** Copyright © 2024 The Compfiles Contributors, author Pedro Duailibe. The level keeps the excluded angles and the empty sum case. It derives a local cotangent increment and sums it by induction. [Pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1966P4.lean)
- **IMO 1969, Problem 2.** Copyright © 2023 The Compfiles Contributors, author Roozbeh Yousefzadeh. The level keeps the nonzero weighted cosine sum and all zero hypotheses. Its proof eliminates one coefficient from the two equations for the roots. [Pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1969P2.lean)
- **IMO 1970, Problem 2.** Copyright © 2026 The Compfiles Contributors, author Kimi K3. The local `value` is the pinned finite digit sum with the fixed digit function captured. Both directions of the ratio comparison retain the digit bounds and the two nonzero leading digits. [Pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1970P2.lean)
- **IMO 1970, Problem 3.** Copyright © 2025 The Compfiles Contributors, author Tomas Ortega. The pinned sequence structure is equivalent to a sequence paired with a proof that its first term is one and a proof of monotonicity. The goal spells out those fields and expands the two uses of `ValidBounds` into the inequalities defining membership. It retains both the universal bound and eventual strict exceedance. [Pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1970P3.lean)

### Roots, Order and Remainders

- **IMO 1974, Problem 6.** Copyright © 2026 The Compfiles Contributors, author Kimi K3. The level keeps the exact cardinality bound for integer inputs and uses one sign-independent argument at the least input. [Pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1974P6.lean)
- **IMO 1975, Problem 1.** Copyright © 2022 Mantas Bakšys. The level keeps the interval, the antitone hypotheses and the permutation support. The proof expands the squared distances and uses the general Mathlib rearrangement inequality. Compfiles credits [Mathlib Archive](https://github.com/leanprover-community/mathlib4/blob/master/Archive/Imo/Imo1975Q1.lean). [Pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1975P1.lean)
- **IMO 1975, Problem 2.** Copyright © 2024 The Compfiles Contributors, authors InternLM-MATH LEAN Formalizer v0.1 and Shahar Blumentzvaig. The unbounded-index and positive-coefficient conditions are kept. The proof uses the infinite pigeonhole principle on a finite type of remainders. [Pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1975P2.lean)

### Counting and Recurrences

- **IMO 1976, Problem 5** keeps the integer bounds, nonzero witness, and every matrix hypothesis. The proof counts two boxes with a common cardinality calculation and subtracts two candidates with equal row sums. Kimi K3, copyright © 2026 The Compfiles Contributors, Apache 2.0. [Pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1976P5.lean), [solution credited by Compfiles](https://prase.cz/kalva/imo/isoln/isoln765.html).
- **IMO 1976, Problem 6** keeps the pinned recurrence and the exact real-power expression for the coerced floor. The proof uses local identities for the exponents and the bound on the smaller power. InternLM-MATH LEAN Formalizer v0.1, Aristotle-Harmonic, and David Renshaw, copyright © 2024 The Compfiles Contributors, Apache 2.0. [Pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1976P6.lean).
- **IMO 1979, Problem 1** keeps the positive numerator and denominator hypotheses. The proof cancels even denominators by induction, pairs the remaining denominators, and clears their common product. Copyright © 2023 David Renshaw, Apache 2.0. [Pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1979P1.lean), [solution credited by Compfiles](https://artofproblemsolving.com/wiki/index.php/1979_IMO_Problems/Problem_1).
- **IMO 1979, Problem 2** keeps both families of forbidden monochromatic triangles and the common-color conclusion. The proof uses adjacent equal cross edges and checks a finite overlap property for pairs of rows. Kimi K3, copyright © 2026 The Compfiles Contributors, Apache 2.0. [Pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1979P2.lean).

### Competition Arguments

- **IMO 1981, Problem 2:** [pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1981P2.lean), Constantin Seebach (2026). Keeps the multiset of minima and rational mean. Counts least-element insertions by a direct bijection.

- **IMO 1979, Problem 6:** [pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1979P6.lean), Constantin Seebach (2026). Uses the pinned octagon, stopping rule, and odd and even formulas. Replaces the two-step walk decomposition with a first-hop bijection.

### Geometric Scales and Polynomial Roots

- **Bulgaria 1998, Problem 3.** Copyright © 2023 David Renshaw. The level retains positivity only at positive inputs and the original inequality on all positive pairs. The proof uses explicit dyadic inputs. Compfiles credits the second solution in *Mathematical Olympiads 1998–1999*, edited by Titu Andreescu and Zuming Feng. [Pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Bulgaria1998P3.lean)
- **IMO 1976, Problem 2.** Copyright © 2026 The Compfiles Contributors, author Constantin Seebach. The iterate has the same base cases and composition rule as the pinned definition. The level retains both conclusions over the complex root multiset and constructs two interleaving families of real roots using cosine. [Pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1976P2.lean)

### Reciprocal Sums

- **Canada 1998, Problem 3.** David Renshaw (2023). The level retains the two scaled sums. Its proof bounds the even average above and bounds the difference of the sums below using the first pair of terms. [Pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Canada1998P3.lean)

### Polynomial Symmetries

- **Bulgaria 1998, Problem 8** keeps the recurrence and its commutative-ring hypothesis. The proof uses commuting shift operators. Copyright © 2023 David Renshaw, Apache 2.0. Compfiles credits Titu Andreescu and Zuming Feng’s *Mathematical Olympiads 1998–1999* for its proof. [Pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Bulgaria1998P8.lean).
- **Canada 1998, Problem 5** keeps the ordered natural inputs and both directions of the equivalence. The local recurrence definition omits the unused positivity proof argument and has the same base values and update. The hypotheses of the puzzle still require positivity. David Renshaw and Kimi K3, copyright © 2023 David Renshaw, Apache 2.0. [Pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Canada1998P5.lean).
- **Bulgaria 1998, Problem 11** keeps the natural-number equation and oddness conclusion. The proof isolates the obstruction to divisibility of the first parameter by four, then compares remainders. David Renshaw and Adam Kurkiewicz, copyright © 2023 The Compfiles Contributors, Apache 2.0. [Pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Bulgaria1998P11.lean).

### Order and Divisibility

- **EGMO 2023, Problem 1.** Copyright © 2025 The Compfiles Contributors, author Ansar Azharov. The level keeps both hypotheses on the neighbor ratios and the condition `3 ≤ n`. The proof compares the ratios at a maximum and a minimum directly. Compfiles credits [this video solution](https://www.youtube.com/watch?v=PNFh789P31E). [Pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Egmo2023P1.lean)
- **Hungary 1998, Problem 6.** Copyright © 2023 David Renshaw. The level keeps all 99 summands, both integer variables and the lower bound on the natural exponent. The proof expands the sum and uses divisibility by three and nine. Compfiles credits *Mathematical Olympiads 1998–1999* by Titu Andreescu and Zuming Feng. [Pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Hungary1998P6.lean)
- **CIIM 2022, Problem 6.** Copyright © 2024 David Renshaw, authors David Renshaw and Kimi K3. The level unfolds the pinned divisor-count function to the cardinality of `Nat.divisors`. It retains the positive factorial index and proves the multiplier bound by merging prime-power factors. [Pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/CIIM2022P6.lean)

### Triangle Angles

- **IMO 1974, Problem 2.** Copyright © 2026 The Compfiles Contributors, authors Thomas Hirtz, Farzad Jafarrahmani and Abdelmouksit Sagueni. The level preserves the affine-independent triangle, the weak betweenness condition, the geometric-mean equation and both directions of the angle criterion. The proof relates both sides to a shared side-length inequality. Compfiles credits SAGE for the initial formalization. [Pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1974P2.lean) · [SAGE paper cited by Compfiles](https://arxiv.org/abs/2609.35790)

### Infinite Descent

- **Bulgaria 1998, Problem 6** Keeps the three positivity assumptions and the pinned equation over the integers. The proof constructs a right triangle of square area and then descends on its hypotenuse. David Renshaw and Kimi K3, copyright © 2023 David Renshaw, Apache 2.0. [Pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Bulgaria1998P6.lean). Compfiles credits the informal solution in *Mathematical Olympiads 1998–1999*, edited by Titu Andreescu and Zuming Feng.

### Acute Triangles

- **IMO 1970, Problem 6** keeps the indexed Euclidean-plane configuration, noncollinearity hypothesis, acute-triangle predicate, and rational bound. The proof derives the four-point obstruction from inner products in an affine dependence, then counts incidences through four- and five-point sets. Copyright © 2024 David Renshaw, Apache 2.0. [Pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Imo1970P6.lean).

### Decimals and Finite Sets

- **USA 1988, Problem 1.** Copyright © 2026 The Compfiles Contributors, author Kimi K3. The level keeps both block lengths, the last-digit condition, reduced-fraction data and the exact rational formula. It tests the two prime divisors of ten on the cross product. [Pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Usa1988P1.lean)
- **USA 1988, Problem 3.** Copyright © 2026 The Compfiles Contributors, author Kimi K3. The level keeps the arbitrary function, range restriction, cardinality and avoidance condition. It compares the image of the extension map with the two subset counts. [Pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Usa1988P3.lean)

### USA Olympiad Arguments

- **USA 1989, Problem 2** Kimi K3, copyright © 2026 Kimi, Apache 2.0. Keeps the bounded graph, minimum degree, and exact endpoint count. Uses a direct incidence count. Compfiles credits [the repeat-slots argument](https://math.stackexchange.com/questions/3793869). [Pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Usa1989P2.lean).

- **USA 1989, Problem 3** David Renshaw and Kimi K3, copyright © 2026 David Renshaw, Apache 2.0. Keeps the monic polynomial, real coefficient condition, norm bound, and root inequality. Factors the evaluations at the two imaginary units directly. [Pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Usa1989P3.lean).

### Coprime Arrangements

- **USA 1990, Problem 3** preserves the odd positive starting value, the two injective cyclic arrangements, disjointness, full interval coverage, and each adjacent coprimality condition. The proof uses the two offset patterns credited by Compfiles and verifies each through a common interval construction. Kimi K3, copyright © 2026 The Compfiles Contributors, Apache 2.0. [Pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Usa1990P3.lean), [John Scholes’s solution credited by Compfiles](https://prase.cz/kalva/usa/usoln/usol903.html).

### Olympiad Constructions

- **USA 1991, Problem 2** Kimi K3, copyright © 2026 The Compfiles Contributors, Apache 2.0. Retains the nonempty subsets, the rational formula, and the zero case. The proof adds the empty set with zero contribution and derives a recurrence internally. [Pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Usa1991P2.lean).

- **USA 1991, Problem 3** Kimi K3, copyright © 2026 The Compfiles Contributors, Apache 2.0. Keeps the pinned zero-indexed tower via the same defining recursion. Uses the powers of two and Euler’s totient separately in a modulus induction. [Pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Usa1991P3.lean).

- **USA 1991, Problem 4** Pacmanboss256 and hillosanation, copyright © 2026 pacmanboss256, Apache 2.0. Keeps the positive integer inputs and weighted mean. Uses Bernoulli’s inequality; Compfiles credits Art of Problem Solving for its alternative proof. [Pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Usa1991P4.lean).

### Olympiad Sequences

- **USA 1992, Problem 2** Hongyu Ouyang, copyright © 2024 The Compfiles Contributors, Apache 2.0. Keeps the exact sum indexed through 88, with the final pair of angles at 88 and 89 degrees. The proof uses positivity on the relevant angle interval and a sine-subtraction telescoping identity. [Pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Usa1992P2.lean).

- **USA 1992, Problem 5** Kimi K3, copyright © 2026 The Compfiles Contributors, Apache 2.0. Keeps the pinned degree, root multiplicity condition, list length and polynomial recurrence. Evaluates the recurrence on scalars in a midpoint construction. Compfiles credits [the Kalva solution](https://prase.cz/kalva/usa/usoln/usol925.html). [Pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Usa1992P5.lean).

### Olympiad Identities

- **USA 1993, Problem 5** Kimi K3, copyright © 2026 The Compfiles Contributors, Apache 2.0. Unfolds both pinned averages without changing their index sets or denominators. Pairs interior terms using the monotonicity of consecutive ratios. Compfiles credits [the Kalva solution](https://prase.cz/kalva/usa/usoln/usol935.html). [Pinned Compfiles source](https://github.com/dwrensha/compfiles/blob/d5377252e05b2a66b3d79974987dbe04e153f588/Compfiles/Usa1993P5.lean).

For each future adaptation, add a link to the upstream Lean file at the pinned
revision and record what was adapted. Preserve the upstream file’s author and
copyright notices in the adapted Lean source and mark modifications. Check the
rights of any third-party wording or solution writeups separately.