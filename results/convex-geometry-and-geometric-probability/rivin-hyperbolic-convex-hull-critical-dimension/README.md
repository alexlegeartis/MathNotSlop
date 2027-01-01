# Critical-dimensional ideal sets with finite hyperbolic hull volume (2007/2009)

Note 1365 · Alexey Kravatskiy · Research led by OpenAI Dot

First published 25 December 2026; revised 1 January 2027.

We prove that for every integer $m\ge1$ there is a compact ideal set of Hausdorff dimension $m$ and zero $m$-dimensional Hausdorff measure in hyperbolic space of dimension $2m+1$, whose convex hull has nonempty interior and finite positive volume. Its ideal boundary is exactly the given set. This answers Rivin's Question 9.2 (2007/2009) in dimension three.

[PDF](note.pdf) · [Proof](proof.md) · [TeX source](note.tex) · [Bibliography](refs.bib) · [Lean sources and verification](https://github.com/alexlegeartis/MathNotSlop/tree/3b58c7f517ee81874c18d3722877f1f12c17333a/results/convex-geometry-and-geometric-probability/rivin-hyperbolic-convex-hull-critical-dimension/lean)

[Rivin (2007/2009), Question 9.2, preprint p. 16 / VOR p. 1312](https://arxiv.org/pdf/0801.0077v1#page=16) asks for an ideal set of Hausdorff dimension one with finite hyperbolic hull volume. The theorem supplies a positive-volume, nondegenerate example with zero critical measure, and extends it to all odd dimensions 2m+1, m≥1. MacMahon’s 2026 results for continua, positive length, and single planar self-similar sets are distinct; here the set is assembled from countably many subcritical sets. No even-dimensional endpoint or general classification is claimed.


## Verification

The Lean formalization verifies the complete theorem in the upper half-space and Klein coordinate models: actual Hausdorff measures, compactness, dimension transfer, exact supporting constraints and ideal boundary, positive finite volume for the actual weighted Lebesgue measure and nonempty interior. The Riemannian metric construction itself is not formalized. The sole explicit established input is Hutchinson's compact invariant-set existence and dimension theorem for internally separated affine similarities [1, §§3.1(3), 3.2(1), 5.3(1)]; all hypotheses are verified for our maps.

The dimension formula under the open-set condition has also been formalized in [PaperLib](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Dynamics/IteratedFunctionSystem/OpenSetCondition/EuclideanMoran.lean#L472), and the digit-restricted special case in [Tau Ceti](https://github.com/TauCetiProject/TauCeti/blob/6d66d00c2e2a2244b6ed6bd155aec6847ecf84cd/TauCeti/Topology/MetricSpace/IteratedFunctionSystem/DigitRestricted.lean#L189). Rescaling by $a_n$ gives our digits $2e$ in base $2^L$, so the latter covers the dimension calculation. These are ingredient results; neither is imported to discharge the explicit input. All eighteen modules were independently replayed and the eighteen reported conclusions use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the original construction, the alternative argument and the formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, established input, formal coverage and prior results. This is not human peer review.

## Revision history

The alternative proof replaces the earlier nonstationary Cantor construction and Klein shell integral by a countable union of subcritical self-similar sets and estimates using supporting hemispheres. It retains the full odd-dimensional theorem and makes the vanishing of the critical measure explicit in every odd dimension. The earlier optional observation about ideal tetrahedra is not needed for this proof. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/a2ec9c653bc624277d88de4ee1576da6fc869dbd/results/convex-geometry-and-geometric-probability/rivin-hyperbolic-convex-hull-critical-dimension/note.pdf).
