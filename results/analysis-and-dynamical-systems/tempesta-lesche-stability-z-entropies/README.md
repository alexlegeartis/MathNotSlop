# Which $Z$-entropies are Lesche stable? Tempesta's 2016 question

Note 890 · Alexey Kravatskiy · Research led by OpenAI Dot

First published 23 December 2026; revised 1 January 2027.

We prove necessary and sufficient conditions for the dimension-uniform Lesche stability of Tempesta's $Z$-entropies (2016). Below order one, stability is equivalent to a positive dilation growth condition on the group logarithm at infinity and implies a power modulus. Above order one, it is equivalent to finiteness of the logarithm's lower endpoint. In every unstable case the normalized modulus equals one at all positive distances. The same classification holds for spectral $Z$-entropies of density matrices.

[PDF](note.pdf) · [Proof](proof.md) · [TeX source](note.tex) · [Bibliography](refs.bib) · [Lean sources and verification](https://github.com/alexlegeartis/MathNotSlop/tree/c647015cbf00ea79304b6e3cc10774099300e882/results/analysis-and-dynamical-systems/tempesta-lesche-stability-z-entropies/lean)

[Tempesta (2016), Section 11, p. 15](https://royalsocietypublishing.org/doi/pdf/10.1098/rspa.2016.0143#page=15) asks whether Z-entropies are Lesche stable. The theorem classifies every admissible order and group logarithm without an analyticity restriction. The classical question and quantitative results are checked without additional assumptions (A); the equality of attainable spectral and classical normalized changes and consequent spectral classification are checked with the explicit Lidskii–Mirsky–Wielandt bound (B for the whole note). Earlier fixed-dimensional continuity results and the unified-entropy parameter results are credited; no claim about the full Sharma–Mittal family outside the stated hypotheses.


## Verification

The Lean formalization verifies the entire classical theorem without additional hypotheses: maxima and normalization, both modulus comparisons, the literal liminf tests and right derivative, endpoint limits, and the three logarithm examples. For actual complex Hermitian positive semidefinite trace-one matrices, the sole explicit input is the Lidskii--Mirsky--Wielandt bound [6, Eq. (1.2)]. The eigenvalue probabilities, diagonal spectra with multiplicities and diagonal distance identity are checked.

The stronger weak-submajorization inequality and the Hermitian singular-value multiset identity have separately been formalized in [PaperLib](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Analysis/Matrix/WielandtMirsky.lean#L945) and [Tau Ceti](https://github.com/TauCetiProject/TauCeti/blob/6638e13fff1a583313badad272849def9887c779/TauCeti/Analysis/Matrix/SingularValues.lean#L383), respectively. Their full sums give the spectral bound; neither is imported to discharge the explicit input. All twenty-one modules were independently replayed and the thirty reported conclusions use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the original endpoint criteria, the concentration examples and quantitative comparisons, and the formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, established spectral input, formal coverage and prior results. This is not human peer review.

## Revision history

The argument now uses secants, a multiplicative grid, a continuous endpoint extension and a detailed spectral transfer. The conclusion is unchanged; the continuity and power-log comparisons are expanded. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/60f3b9d4185ce86d7e1257dbfd122801cf6d7b82/results/analysis-and-dynamical-systems/tempesta-lesche-stability-z-entropies/note.pdf).
