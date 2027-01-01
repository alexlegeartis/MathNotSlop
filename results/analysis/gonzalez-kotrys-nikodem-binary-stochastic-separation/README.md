# The sharp number of tests for convex stochastic separation (2016)

Note 1640

Alexey Kravatskiy  
Research led by OpenAI Dot

First published 26 December 2026; revised 1 January 2027

We prove that the two-point inequality suffices in the separation theorem of González, Kotrys and Nikodem (2016) for arbitrary section-measurable processes. In affine dimension $d$, the sharp test size is $d+1$, even for deterministic polynomial data on a compact simplex. The reduction of coefficients is deterministic, so it avoids any uncountable intersection of almost-sure events.

[Original question (González, Kotrys and Nikodem, Remark 2, p. 368)](https://publi.math.unideb.hu/paper/2110/download/10_5486_PMD_2016_7493.pdf#page=4) · [PDF](note.pdf) · [Proof](proof.md) · [Lean sources and verification](https://github.com/alexlegeartis/MathNotSlop/tree/0c888bd05004e7d79d96c28533ada6c11d4625e8/results/analysis/gonzalez-kotrys-nikodem-binary-stochastic-separation/lean)

The earlier deterministic separation theorem is due to Baron, Matkowski and Nikodem (1994). Padilla, Ramírez and Valera-López (2025, Theorem 3.7) state the restricted nonnegative-upper-barrier case on compact intervals when $m=1$; their mean-square continuity requirement and the ordinary epigraph infimum cause distinct issues. The present proof addresses arbitrary section-measurable processes using essential infima, with sharp finite-dimensional tests. No claim of absolute firstness.

## Verification

The Lean formalization verifies the full finite-dimensional criterion, the literal two-point interval question, existence of finite measurable essential infima and of the separator, the polynomial sharpness example with its compact simplex, and the squared-distance strong-convexity variant for inner-product norms. It proves the affine-origin independence and the variance identities explicitly; the simplex example uses the Euclidean quadratic form. All nineteen modules were independently replayed and the twenty-two reported conclusions use only standard Lean axioms. No additional unproved mathematical theorem is an input. The formal proof uses the deterministic support-reduction induction in place of the first version's coefficient-polytope argument.

## AI Usage

OpenAI Dot developed the coefficient reduction, the polynomial sharpness example, the revised measure-theoretic proof and the Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, prior results and formal correspondence. This is not human peer review.

## Revision history

The proof now uses a direct support-reduction induction and constructs the finite essential infimum explicitly. We credit the earlier deterministic result and the restricted assertion of Padilla, Ramírez and Valera-López, explain the mean-square continuity and ordinary-infimum issues, and specify the inner-product norm in the strong-convexity assertion. The original convex separation result and sharpness are unchanged. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/ea55fb3148207fb749bf73009eb2fac35c558110/results/analysis/gonzalez-kotrys-nikodem-binary-stochastic-separation/note.pdf).
