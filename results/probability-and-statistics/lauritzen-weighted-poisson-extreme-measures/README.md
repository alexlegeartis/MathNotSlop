# Extreme points of the weighted Poisson sufficient-statistic model (1980)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 30 December 2026; revised 1 January 2027.

We prove that the two families of extreme measures listed by Steffen L. Lauritzen in 1980 exhaust the weighted Poisson sufficient-statistic model: the independent product laws with means $q^j$, $q\ge1$, and the laws conditioned on a fixed finite weighted total. The proof gives a uniform lattice local limit even for unbounded tilt parameters. It answers the question repeated in Example 9.20 of Lauritzen’s 1988 book.

[PDF](note.pdf) · [Proof](proof.md) · [TeX source](note.tex) · [Bibliography](refs.bib) · [Lean sources and verification](https://github.com/alexlegeartis/MathNotSlop/tree/ff051c87806127df164e2061d043a4c2088cedab/results/probability-and-statistics/lauritzen-weighted-poisson-extreme-measures/lean)

Original question: Lauritzen, [1980, p. 10](https://www.math.ku.dk/bibliotek/arkivet/preprints-fra-ims/1980/preprint_1980_-_no._7_lauritzen__steffen_l._-_examles_of_extreme_point_models_in_statistics.pdf#page=13), repeated in [1988, Chapter II, Example 9.20, p. 126](https://doi.org/10.1007/978-1-4612-1023-8). The listed families were already known to be extreme; only exhaustion is new.

## Verification

The accompanying Lean formalization verifies the classification of actual probability measures on $\Omega$, the uniform local limit for arbitrary positive tilts and diverging full means, the tilt ratio, and the finite-total conditional law. The five explicit established inputs are countable product existence, Lauritzen’s boundary convergence and listed extremality, integer inversion, and the Gaussian Fourier integral. [Mathlib’s product construction](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Probability/ProductMeasure.lean#L358) and [Gaussian integral](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Gaussian/FourierTransform.lean#L200) establish the first and last. [Tau Ceti’s integer-sum Fourier inversion](https://github.com/TauCetiProject/TauCeti/blob/0d9f1dddd74ad52e0e4d1e11e39309eb961f8569/TauCeti/Probability/Independence/IntInversion.lean#L51) (27 November 2026) covers integer inversion; its [i.i.d. lattice local limit](https://github.com/TauCetiProject/TauCeti/blob/b6c2850491d06e718c80425ab2e156d2f2f1d1d8/TauCeti/Probability/LocalLimit/Lattice/Basic.lean#L218) and [conditioned-sum ratio theorem](https://github.com/TauCetiProject/TauCeti/blob/b6c2850491d06e718c80425ab2e156d2f2f1d1d8/TauCeti/Probability/LocalLimit/ConditionedSum.lean#L155) concern identical summand laws, not this weighted triangular array. Those earlier results are not imported. All thirty-one modules were independently replayed; the fourteen reported axiom checks use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the proof, checked source formulations, and prepared the matched formalization.

## AI Reviewers

Separate AI reviewers checked sources, proof and formal coverage, replaying all thirty-one modules. This is not human peer review.
