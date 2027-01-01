# Nonuniqueness of isotropic random measures with exact scale invariance (2009/2010)

Note 2568 · Alexey Kravatskiy · Research led by OpenAI Dot

First published 30 December 2026; revised 1 January 2027.

We prove that exact local scaling with a common scalar multiplier does not determine a homogeneous isotropic random measure, even up to independent nontrivial scalar factors. For every $0<\gamma<1$, two randomly rotated products of one-dimensional Gaussian chaoses have the same lognormal multiplier. One has a Lebesgue coordinate; both coordinates of the other are singular. Their laws cannot be identified by such factors. This answers the unicity problem of Rhodes and Vargas (2010), posed in 2009.

[PDF](note.pdf) · [Proof](proof.md) · [TeX source](note.tex) · [Bibliography](refs.bib) · [Lean sources and verification](https://github.com/alexlegeartis/MathNotSlop/tree/de3afe83af202b000aaa87b2807d401b5cf619d4/results/probability-and-statistics/rhodes-vargas-exact-scale-nonuniqueness/lean)

[Rhodes and Vargas (2010), Open problem 1, p. 242](https://emis.de/ft/42735#page=2): the exact local common-scalar stochastic scaling law does not ensure uniqueness even after independent nontrivial scalar multiplication. Both examples are homogeneous isotropic random positive Radon measures with mean planar Lebesgue measure and the same normalized lognormal multipliers, for all 0<γ<1. The 2009 precursor is credited, and the 2010 nonvacuous formulation is answered. No classification of ergodic solutions, covariance kernels or global star-scale laws is claimed.


## Verification

The Lean formalization verifies the complete two-dimensional result: actual Radon measures and measurable products and pushforwards, mean Lebesgue measure, homogeneity and isotropy, positivity on the ball, normalized Gaussian multiplier and the joint exact scaling law. It checks the null-carrier separation and the passage from equality of jointly indexed evaluations to equality of laws of restricted measures, for finite nonnegative independent factors, provided the right factor is not identically zero. Five established inputs remain explicit: the one-dimensional chaos properties [3, 5, 9], ordinary Gaussian probability, addition and exponential moments [6, p. 90], Haar existence on $O(2)$ [4, Theorem 2.10], the standard Borel theorem for Radon measure spaces [6, Theorem A2.3(i),(iv)], and the general equal-law coupling theorem [6, Theorem 6.10 and Corollary 6.11]. The classical cone limit and its one-dimensional properties are not constructed in Lean.

Related library results include Mathlib's [Gaussian formulas](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Probability/Distributions/Gaussian/Real.lean#L495), [Haar measure](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Haar/Basic.lean#L583) and [conditional distribution](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Probability/Kernel/CondDistrib.lean#L64), and PaperLib's [regularized-chaos results](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/SpinGlassConformalKPZ/GaussianMultiplicativeChaos.lean#L337) with first and second moments of regularized chaos and the radial $L^2$ threshold. These give classical ingredients, not the full one-dimensional input or the equivalence obstruction. They do not discharge the explicit inputs as stated here; the Haar library is used separately for invariance of Lebesgue measure. All twenty modules were independently replayed and the twenty-three reported conclusions use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the original product construction, the geometric separation and formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, established inputs, formal coverage and prior results. This is not human peer review.

## Revision history

The same randomly rotated products are distinguished by a shorter deterministic null-carrier comparison and a general equal-law coupling, replacing the earlier local-translation argument. The exact source hypotheses and the five classical inputs are now explicit. The conclusion is unchanged. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/6fa2e0de02db7fa7024dcdeea5fccb5affad9a5a/results/probability-and-statistics/rhodes-vargas-exact-scale-nonuniqueness/note.pdf).
