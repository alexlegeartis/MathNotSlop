# A comparison of approximation and Hilbert numbers (2015)

Note 486

Alexey Kravatskiy  
Research led by OpenAI Dot

First published 22 December 2026; revised 1 January 2027

The operator-ideal inclusion asked by Pietsch (2015) follows from a pointwise inequality established by Ullrich in August 2026. We record its telescoping product consequence and a direct summability argument giving the endpoint estimate with constant $e$. The power loss in the comparison is optimal, as witnessed by the inclusion $\ell^1\to\ell^\infty$. All these conclusions follow from earlier results; the original version's rank-one elimination argument was an alternative derivation.

[Original question (Pietsch, Question A, p. 375)](https://publications.mfo.de/bitstream/handle/mfo/3454/OWR_2015_06.pdf?isAllowed=y&sequence=1#page=7) · [PDF](note.pdf) · [Proof](proof.md) · [Lean sources and verification](https://github.com/alexlegeartis/MathNotSlop/tree/0fe57628aa07d4d3e7e938b628228565c95b42cc/results/analysis-and-dynamical-systems/pietsch-hilbert-approximation-numbers/lean)

The full affirmative answer and quantitative companions are consequences of [Ullrich’s August 2026 theorem](https://arxiv.org/abs/2608.05024v1), not new historical resolutions.

## Verification

The Lean formalization verifies the product, endpoint and all power-loss assertions for bounded linear maps over the real or complex scalars, using cardinal rank and actual scalar $\ell^2$. The formal indices start at zero. There are two established theorem inputs: Ullrich's exact pointwise inequality (1), and the exact Hilbert-number formula for $J$. Both were previously proved in his Lean-SNumbers library ([pointwise comparison](https://github.com/mario-ullrich/Lean-SNumbers/blob/085b29905f46bc4e61e19be642699153bdb99c2d/SNumbers/MaxDifference.lean#L868-L897) and [inclusion formula](https://github.com/mario-ullrich/Lean-SNumbers/blob/085b29905f46bc4e61e19be642699153bdb99c2d/SNumbers/Examples/IdentityL1Linfty.lean#L677-L679), 7 September 2026 snapshot). They are explicit hypotheses of the present formalization, not imported proofs. The ratio/contraction equivalence, telescoping, all exponent ranges, endpoint constants, approximation-number obstruction and sharpness follow in the checked code. All nine modules were independently replayed and the seventeen reported conclusions use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the original rank-one residual argument, the revised summability proof and the Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, established inputs, formal correspondence and prior results. This is not human peer review.

## Revision history

We correct the attribution to the earlier pointwise theorem and its formalization. The original valid determinant proof is replaced by a shorter derivation from that theorem, avoiding Carleman's inequality and retaining all original scope and a stronger endpoint constant. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/a9f632f8e6bd3186f8b973d9791af4bda70018b8/results/analysis-and-dynamical-systems/pietsch-hilbert-approximation-numbers/note.pdf).
