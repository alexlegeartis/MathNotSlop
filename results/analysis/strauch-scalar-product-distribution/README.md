# Explicit scalar-product distribution functions in Strauch’s problem (2003)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 23 December 2026; revised 1 January 2027.

We give explicit formulas for the scalar-product distribution in Oto Strauch's 2003 question in every positive dimension. A one-dimensional recurrence yields finite iterated logarithmic integrals on each unit interval. An elementary spline series with rational coefficients converges uniformly, with an explicit truncation bound. In dimension two the formula on the previously requested interval involves logarithms and the dilogarithm.

[PDF](note.pdf) · [Proof](proof.md) · [TeX source](note.tex) · [Bibliography](refs.bib) · [Lean sources and verification](https://github.com/alexlegeartis/MathNotSlop/tree/c421cd4c2eef6892f1d1736b0816a3f968443856/results/analysis/strauch-scalar-product-distribution/lean)

Original question: Oto Strauch (2003), [Remark 1, p. 471](https://dml.cz/bitstream/handle/10338.dmlcz/136893/MathSlov_53-2003-5_3.pdf#page=6), repeated in [2013, §1.24, p. 161](https://www.sav.sk/journals/uploads/0123133210Strauc.pdf#page=53). Strauch credits Habsieger for the small-argument formula; the original small-argument formula already gives $g_2(1)=7/4-\pi^2/12$. The result concerns the entire scalar-product distribution, not the separate determinant question.

## Verification

The accompanying Lean proof checks the recurrence, finite polynomial–word representation, elementary spline series and its uniform error, and dimension-two evaluation for actual density integrals and the literal source cube volume. Four explicit established proposition inputs are Strauch’s cube-to-density reduction, the [Dirichlet integral](https://dlmf.nist.gov/5.14.E1), [Lerch’s Laplace uniqueness](https://dml.cz/bitstream/handle/10338.dmlcz/501554/Lerch_01-0000-179_1.pdf), and the special value [Li₂(−1) = −π²/12](https://dlmf.nist.gov/25.12.E4). The equidistribution-to-volume boundary argument is in prose; it is not separately formalized. The prior [Cslib-frontier Laplace uniqueness theorem](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Foundations/Analysis/LaplaceTransform/Uniqueness.lean#L240) covers the generic continuous-function uniqueness statement, not this distribution; it is not imported or replayed. All twenty-nine modules were independently replayed and the twenty-eight reported axiom checks use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the proof, checked source formulations, and prepared the matched formalization.

## AI Reviewers

Separate AI reviewers checked the source question, proof and formal coverage, independently replaying the twenty-nine modules. This is not human peer review.
