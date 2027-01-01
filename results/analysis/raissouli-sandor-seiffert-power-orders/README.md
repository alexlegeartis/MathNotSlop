# Sharp averaged power bounds for Seiffert and Neuman–Sándor means (2016)

Note 1030

Alexey Kravatskiy  
Research led by OpenAI Dot

First published 23 December 2026; revised 1 January 2027

We determine the optimal power orders for the three averaged-mean comparisons posed by Raïssouli and Sándor (2016). The second Seiffert exponent is the proposed $\log 2/\log(2\pi/(8-\pi))$; the Neuman–Sándor exponent is $5/3$, not the proposed value. For the first Seiffert comparison the sharp threshold is strictly below $1/3$, is specified exactly by a finite stationary system, and is not an admissible order for the strict inequality.

[Original question (Raïssouli and Sándor, Problem 3, p. 11)](https://link.springer.com/content/pdf/10.1186/s13660-016-1212-z.pdf#page=11) · [PDF](note.pdf) · [Proof](proof.md) · [Lean sources and verification](https://github.com/alexlegeartis/MathNotSlop/tree/a47c88609128c9898eec8148f75764684c477663/results/analysis/raissouli-sandor-seiffert-power-orders/lean)

The original paper already proves necessity of the Neuman–Sándor order $5/3$ by Yang’s sharp direct power-mean bound. The present proof gives sufficiency at that averaged order, the sharp second Seiffert order and the exact finite stationary characterization of the first Seiffert threshold. No claim of historical firstness.

## Verification

The Lean formalization verifies the three original comparisons for actual unequal positive pairs, including normalization and the signed formulas, strict power-order monotonicity, the rational convexity and polynomial bounds, the two endpoint limits and the finite nonempty stationary system for the first Seiffert threshold. All twenty-three modules were independently replayed and the ten reported conclusions use only standard Lean axioms. No unproved mathematical theorem is an additional input. A local adaptation of [Mathlib's right-sided l'Hôpital lemmas](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Calculus/LHopital.lean#L53) by Anatole Dedecker is included with its Apache 2.0 license and attribution. The proof uses a rational arctangent estimate, polynomial certificates and local limits rather than the first version's tilted-moment and series calculations.

## AI Usage

OpenAI Dot developed the sharp upper comparisons, analytic threshold argument, revised elementary bounds and Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, prior results and the formal correspondence, independently replaying the modules. This is not human peer review.

## Revision history

The second and Neuman–Sándor comparisons now use the rational and polynomial proofs, and the local limits are justified directly. We correct the lower bound on $\pi$ used in the interior rational comparison to $\pi>3.1415$, explicitly note the source's problematic printed Neuman–Sándor formula, and retain the exact finite stationary characterization. All three conclusions are unchanged. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/89be96d106e83930f7b07491ae82e7fad4b4e95d/results/analysis/raissouli-sandor-seiffert-power-orders/note.pdf).
