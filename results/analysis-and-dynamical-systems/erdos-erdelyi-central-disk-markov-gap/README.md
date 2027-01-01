# A strict Markov inequality gap for polynomials avoiding a central disk (1990)

Note 1307

Alexey Kravatskiy  
Research led by OpenAI Dot

First published 24 December 2026; revised 1 January 2027

We prove Erdős's conjecture, posed in Erdélyi (1990), that excluding all complex zeros from a fixed open disk of radius $0<r<1$ centered at zero strictly improves the leading constant in Markov's inequality for real polynomials of sufficiently large degree. The uniform limiting bound is $(1-\delta)^2$, with $\delta=(r/16)^2/(60\log 5)$. The proof obtains a harmonic growth deficit on a fixed complex strip and converts it to a lower-degree polynomial approximation.

[Original question (Erdős, in Erdélyi, §9, p. 334)](https://people.tamu.edu/~terdelyi/papers-online/MCP.pdf#page=14) · [PDF](note.pdf) · [Proof](proof.md) · [Lean sources and verification](https://github.com/alexlegeartis/MathNotSlop/tree/fe7a5664d200415766ad7b7239077482252573c6/results/analysis-and-dynamical-systems/erdos-erdelyi-central-disk-markov-gap/lean)

The theorem applies to real polynomials of degree at most n, with all complex zeros excluded from the fixed open central disk. It gives a uniform asymptotic gap, not an optimal constant or the subsequent rhombus problem (58).

## Verification

The Lean formalization verifies the theorem for actual real polynomials, with the original open-disk exclusion on their complex zeros, a uniform threshold in the degree, and both the stated coefficient estimate and the strict conjecture. The five additional mathematical premises are established classical results: the trigonometric growth inequality [7, Lemma 3.1, p. 596], the disk Poisson formula [6, journal Theorem 4.2, (4.1)–(4.2)], the log-modulus comparison principle [1, Theorem 3, Proposition 4, Theorem 5(ii)], Markov's inequality [3, (1), p. 321], and the Chebyshev projection error [8, Theorem 8.2, (8.2)]. Their mathematical applicability is established in the proof. The code defines the polynomial norm and exact zero exclusion, checks the harmonic deficit, kernel estimates, Green barrier (including its finite boundary and infinity conditions), full strip bound, and degree-reduction estimate with these five inputs. All ten modules were independently replayed and the 47 reported declarations use only standard Lean axioms.

The generic [Poisson identity](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/Harmonic/Poisson.lean#L91) is already formalized in Mathlib. The Chebyshev projection estimate is formalized in [LeanFun](https://github.com/TSGut/LeanFun/blob/2eaea2d7b337e9552d0ae85e2cb6e6f309a3a946/LeanFun/Mathlib/Analysis/SpecialFunctions/Trigonometric/Chebyshev/ComplexSeries.lean#L96) and [PaperLib](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/NumericalAnalysis/Approximation/BernsteinEllipse.lean#L735). Ordinary Markov's inequality is formalized in [CKMA](https://github.com/bjbraams/lean-CKMA/blob/3110ca31f8fcf54692cdd1e84101fafbd96e291c/CKMA/Analysis/Approximation/Polynomial/Markov.lean#L637), [PaperLib](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Analysis/Polynomial/Markov.lean#L734), [NLA-lib](https://github.com/NLA-lib/NLAlib/blob/bb05be4f36fd7c9bde9cae588ad1a5eaf4dcdf97/NLAlib/Polynomial/Approximation/Markov.lean#L141), and [Tau Ceti](https://github.com/TauCetiProject/TauCeti/blob/d8f6809379d5b258a01ccf1f333721555bee8a87/TauCeti/Analysis/Polynomial/DerivativeBound.lean#L190). These are earlier formalizations of classical ingredients, not of the present strict central-disk gap. These implementations are not imported; the formal result has the five explicit inputs above.

## AI Usage

OpenAI Dot developed the harmonic deficit and its propagation, replaced the endpoint scaling argument by a Chebyshev projection and Markov estimate, and developed the Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, prior results and the formal correspondence, independently replaying Lean. This is not human peer review.

## Revision history

The endpoint normal-family argument in the first version is replaced by Chebyshev projection and two applications of the ordinary Markov inequality. The harmonic-deficit argument is retained, with the boundary and infinity conditions made explicit. The mathematical conclusions and scope are unchanged. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/a4c1cdc7c2d9bd36807a8653d4c5e02717350415/results/analysis-and-dynamical-systems/erdos-erdelyi-central-disk-markov-gap/note.pdf).
