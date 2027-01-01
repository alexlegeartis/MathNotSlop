# Sharp integrability assumptions for Carlson product inequalities (2003)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 23 December 2026; revised 1 January 2027.

We prove that the simplex conjectured by Larsson in 2003 is exactly the universal parameter region for his Carlson product inequality, including positive exponents below one and the infinite exponent. The obstruction comes from a lattice hyperplane on which both endpoint weights equal one. For a fixed triple of weights we also characterize validity by a weak norm after a change of measure when the endpoint exponents differ, and by strong norms on dyadic shells when they coincide.

[PDF](note.pdf) · [Proof](proof.md) · [TeX source](note.tex) · [Bibliography](refs.bib) · [Lean sources and verification](https://github.com/alexlegeartis/MathNotSlop/tree/202654840438378a8e44089172e2e1ef9a41d73f/results/analysis/larsson-carlson-product-simplex/lean)

[Larsson (2003), p. 78, Remarks 8–9](https://files.ele-math.com/articles/mia-06-06.pdf#page=24). The former is the exact universal product simplex question; the latter concerns fixed general weights in the stated reciprocal-exponent range. The product space hypotheses require $\sigma$-finite factors; general measures are addressed separately by uniform restriction tests. The 2006 monograph repeats the maximal-region question (Remark 6.7, p. 128) and observes measure-change invariance (§9.9, pp. 181–182); the unequal-power density choice applies that observation to equalize endpoint weights.

## Verification

The Lean formalization verifies both theorems with the actual product measure and extended Lebesgue norms, all stated powers including infinity, and the general-measure restrictions. The two established inputs are the sufficient implication of Larsson [1, Theorem 5] for positive finite product dimension and the two-function Hardy–Littlewood rearrangement inequality on $\sigma$-finite measure spaces [4, Lemma 2.1]. The latter is applied to nonnegative measurable functions raised to the positive power $p$. Product necessity and the equal-endpoint classification, including the arbitrary-measure cases, require neither input. Related prior Lean formalizations include the [Tau Ceti inequality for Schwarz rearrangement](https://github.com/TauCetiProject/TauCeti/blob/0cd6d2dfa0234c34a906974f211ac745f8479110/TauCeti/MeasureTheory/Function/SchwarzRearrangement.lean#L648) and its use in a [formalization of the real-line version](https://github.com/google-deepmind/formal-papers-2022/blob/3945eb921d3385b07ded8c4eca6bd2645f624f10/arxiv/2204.00148/Papers/arxiv_2204_00148/ThresholdAndRearrangement.lean#L549). These are not the arbitrary-measure Carlson classification and are not imported. Nineteen modules were independently replayed and thirteen axiom reports use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the proofs and Lean code under Alexey Kravatskiy’s direction.

## AI Reviewers

AI reviewers checked the question, proof, inputs and Lean coverage. No human peer review.

## Revision history

The revised proof uses a countable atomic example and a finite lattice box. It clarifies the hypotheses and local tests without changing the conclusions. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis/larsson-carlson-product-simplex/note.pdf).

