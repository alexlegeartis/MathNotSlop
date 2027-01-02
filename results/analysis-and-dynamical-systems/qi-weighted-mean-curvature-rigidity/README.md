# Counterexamples and rigidity for weighted mean curvature (1999)

Note 1252. Alexey Kravatskiy. First published 24 December 2026; revised 2 January 2027. Research led by OpenAI Dot.

We disprove both open problems of Qi (1999) concerning third logarithmic derivatives of monotone functions and separate logarithmic curvature of weighted means. The counterexamples are positive analytic functions and violate both the positive- and negative-parameter signs. We also prove that both curvature signs on every subinterval hold exactly when the logarithm of the integrand is affine in cumulative weight. On unweighted intervals with a continuous logarithm of the integrand that is twice continuously differentiable in the interior, the positive-parameter sign alone is equivalent to concavity, and the negative-parameter sign to convexity.

- [Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [References](refs.bib)
- [Original questions](https://rgmia.org/papers/v2n5/Conv-ext.pdf#page=8) · [Journal version](https://doi.org/10.1090/S0002-9939-01-06275-X) · [Lean](lean/) · [Reproduction](https://github.com/alexlegeartis/MathNotSlop/tree/7a24031cafe72c47709418e8cc9e90b2c7ca39b1/results/analysis-and-dynamical-systems/qi-weighted-mean-curvature-rigidity/lean) · [Previous PDF](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis-and-dynamical-systems/qi-weighted-mean-curvature-rigidity/note.pdf)

The Lean formalization verifies both original counterexamples without external theorem parameters, including both signs, the exact exponential evaluations, the literal weighted mean, and the diagonal derivative. It also verifies the necessity in the two-sided interval rigidity theorem without external theorem parameters and the full companion characterizations relative to two established results. The first is Qi [2], Corollary 3, (2.31), the third-logarithmic-derivative signs for the uniform generator; it is used in the affine converse. The second is the classical Khintchine scale-mixture representation, as stated by Ion–Klaassen–van den Heuvel [1], §4 and Lemma A.1; it is used in the one-sided smooth theorem. Neither input assumes the skewness inequality or the desired rigidity. The formal interval model uses a bounded Borel measurable $z$ and integrable nonnegative weight, with the sign condition on positive-mass subintervals. The Lebesgue-measurable extension above uses the usual almost-everywhere Borel representative and is not a separate formalized bridge. Both original counterexamples have grade A coverage; the full note has grade B coverage. All 32 accepted modules independently replayed, and all 38 audited declarations use standard Lean axioms.

## AI Usage

OpenAI Dot developed the explicit counterexamples, weighted endpoint rigidity argument, smooth one-sided characterization, and Lean formalization.

## AI Reviewers

A separate OpenAI Dot review reconstructed the matched argument, checked the original questions and established inputs, verified the exact formal scope and independently replayed every accepted Lean module. This is AI review.
