# Distance powers need not be locally DC in uniformly convex spaces (2015)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 26 December 2026; revised 1 January 2027.

We disprove the suggested uniformly convex-space case of a question of Borwein and Giladi (2015). In each of two examples a nonempty closed set is both a difference of convex sets and the zero set of a nonnegative difference of continuous convex functions. No positive power of its distance is locally a difference of finite convex functions at a common point outside the set. The first example is compact in real $\ell_p^3$ for every $1<p<2$; the second is bounded and closed in real $\ell_2$ with an equivalent uniformly convex, uniformly smooth norm that is Fréchet $C^\infty$ away from zero.

[PDF](note.pdf) · [Proof](proof.md) · [TeX source](note.tex) · [Bibliography](refs.bib) · [Lean sources and verification](https://github.com/alexlegeartis/MathNotSlop/tree/2418761b9c458763cf58318c4b5d7df4ec05e821/results/analysis/borwein-giladi-uniformly-convex-distance-power-dc/lean)

The [original Question 3, p. 8 of the 2015 preprint](https://arxiv.org/pdf/1510.04471v1#page=8) asks for classes such as uniformly convex spaces; the counterexamples disprove that suggested class, not the existence of an affirmative class. Both examples work for every positive exponent; the ordinary Hilbert-positive case is classical.

## Verification

The Lean formalization verifies the common divergent-gap obstruction, both DC-set constructions and the Hilbert squared-distance representation, the compact $\ell_p^3$ example, the smooth supremum norm construction, its uniform convexity and its uniform smoothness from a common modulus, the distance peak estimates, and the transport to the actual equivalent Banach norm and its distance. It permits arbitrary positive exponents and finite convex decompositions even without continuity in the negative statements.

Five established results are explicit theorem inputs: classical uniform convexity and uniform smoothness of the finite $\ell_p$ norm [4]; the smooth maximum [1, Lemma 1]; uniform smoothness of absolute sums and of the auxiliary $p$-sum of two Hilbert factors [5, Theorem 6.4] (real form as above); and the local scalar composition theorem [7, 2] for the positive Hilbert companion. These inputs include no distance obstruction or construction of the counterexample. Mathlib already formalizes the [uniform convexity of real inner-product spaces](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/InnerProductSpace/Convex.lean#L36), a classical ingredient rather than the renorming or distance obstruction. Fifteen modules were independently replayed and the twenty-three reported axiom checks use only standard Lean axioms.

## AI Usage

OpenAI Dot developed both counterexamples, the revised constructions and their formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, established inputs and formal coverage, independently replaying the fifteen modules. This is not human peer review.

## Revision history

The revision replaces the quadratic testing curve by a straight line and the earlier smooth cutoff construction by locally coincident norms built with a smooth maximum. It adds verification. The results of the [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis/borwein-giladi-uniformly-convex-distance-power-dc/note.pdf) are unchanged.
