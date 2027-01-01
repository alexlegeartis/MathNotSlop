# Polynomial density does not imply the modified Jackson inequality (2006)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 23 December 2026; revised 1 January 2027.

We disprove Doron S. Lubinsky's 2006 proposed modified Jackson inequality by constructing a positive smooth even weight dominated by a Gaussian for which polynomials are dense in weighted $L^2$. The estimate fails at every fixed degree and every positive tail radius, with an arbitrarily large finite derivative coefficient. We also prove that polynomial density gives the modified estimate if an anchored Hardy inequality holds.

[PDF](note.pdf) · [Proof](proof.md) · [TeX source](note.tex) · [Bibliography](refs.bib) · [Lean sources and verification](https://github.com/alexlegeartis/MathNotSlop/tree/3398a82ba193c9af2d939235949c3e5f790c98ec/results/analysis/lubinsky-modified-jackson-counterexample/lean)

Original [Remark (d), author manuscript p. 5 (2006)](https://lubinsky.math.gatech.edu/Research%20papers/WhichWeightsAdmitJackson05Annette.pdf#page=5). One smooth positive weight refutes the proposed coefficient-one tail estimate at $p=2$ for every fixed degree, positive tail radius and finite derivative coefficient. The Hardy companion is sufficient, not necessary, and includes both endpoint exponents.

## Verification

The Lean formalization checks the separated cutoffs, moment nondegeneracy and determinant cancellation, continuity and recursive choice of the weight, the orthogonality identity and quantitative quotient, Gaussian density transfer, and the complete sufficient-condition proof including the endpoint exponents and the diagonal sequence. The two main declarations expose only the classical external results actually used: Gaussian polynomial completeness [5, Proposition 8.1.3] in Theorem 1, and unweighted compact interval Sobolev embedding [1, Theorem 8.8(6),(7)] in Theorem 2. The positive theorem constructs an actual finite-error polynomial, not just an infimum in an auxiliary encoding of norms. All weighted, cutoff and tail manipulations are proved. No necessity is asserted for (5).

The earlier [SYK_CLT formalization of Gaussian polynomial and Hermite density](https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/01346940e67ed00d5b9773c7251ad23603ea73d4/SYK/Probability/GaussianChaos/PolynomialDensity.lean#L398) (8 October 2026) covers the generic fixed-Gaussian input after specializing to one coordinate and rescaling. The [Erdős 287 formalization of interval compactness](https://github.com/Galuisss/erdos-287-lean/blob/5c8d4de04cfcc78f4fe458a526186930c3f3a6ef/Erdos287/SpectralGap/IntervalH1Compact.lean#L24) for complex $C^1$ functions with $L^2$ budgets and the [Helly selection theorem](https://github.com/christoph-ke/christodoulou-1993-lean/blob/cf302e67ef10fe1d31fe82b70671c8187caf2686/ChristodoulouBV/ForMathlib/BoundedVariation/Helly.lean#L34) for bounded-variation functions are related compactness ingredients, not the full all-exponent interval input. These sources are not imported or replayed here. All fourteen modules were independently replayed and the eight reported axiom checks use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the original weight construction, revised the proof and prepared the matched formalization.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, two established inputs and formal coverage, independently replaying all fourteen modules. This is not human peer review.

## Revision history

The revision specifies separated cutoffs, uses determinant cancellation without division and transfers Gaussian polynomial density via bounded truncations. The Hardy argument includes the endpoint exponents and strict radius sequence. The mathematical conclusions of the [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis/lubinsky-modified-jackson-counterexample/note.pdf) are unchanged.
