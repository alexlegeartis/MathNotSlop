# The polar sine-transform volume conjecture of Maresch and Schuster (2011)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 25 December 2026; revised 1 January 2027.

We establish the sharp polar volume maximum conjectured by Maresch and Schuster (2011): among even isotropic measures on the sphere, the polar of the sine-transform body has largest volume precisely for cross measures. We prove a stronger moment comparison through Gaussian pairings and an isotropic Eulerian-graph bound, derived from the two-spanning-tree theorem. The companion minimum conjecture for the nonpolar body is not addressed.

[PDF](note.pdf) · [Proof](proof.md) · [TeX source](note.tex) · [Bibliography](refs.bib) · [Lean sources and verification](https://github.com/alexlegeartis/MathNotSlop/tree/85d918ef42191c5a6f5fdd6d6c5919c48619ba21/results/convex-geometry-and-geometric-probability/maresch-schuster-polar-sine-volume/lean)

The [original polar conjecture, p. 14 after Theorem 4.3](https://dmg.tuwien.ac.at/schuster/sine.pdf#page=14) asks for the maximum polar volume precisely at even cross measures in dimension at least three. The companion minimum for the nonpolar sine-transform body is separate and is not addressed. The planar polar inequality is already classical; the moment comparison is stronger.

## Verification

The Lean formalization verifies the anchored finite weighted graph bound with distinct parallel edges and loops, contraction of two-edge cuts, termwise comparison of pairing graphs, exact cubature passage to mixed moments for arbitrary finite isotropic measures, literal characterization of the half-Dirac cross measures, all deficit moments, strict second-moment equality criterion and the volume of the actual polar sublevel set for $n\ge2$.

Five established inputs remain explicit: the multigraph Nash-Williams–Tutte criterion [7; 8]; polynomial cubature [1, Theorem 2 and Remark 3]; the ordinary spherical polar-coordinate and Gaussian-pairing formulas [6; 3]; and the two scalar binomial series (see [NIST DLMF, Eq. 4.6.7](https://dlmf.nist.gov/4.6.E7), with the square-root endpoint obtained by monotone convergence). The arbitrary-measure matrix graph auxiliary follows in prose from full polynomial cubature; the actual general-measure mixed moments and polar theorem are verified with the stated inputs.

Prior Lean developments include the [Gaussian Wick–Isserlis formula in Tau Ceti](https://github.com/TauCetiProject/TauCeti/blob/cd41bffcb343151b3e58c89392e206b11fe78c1c/TauCeti/Probability/Distributions/Gaussian/Wick.lean#L52) and Juan Pablo Traverso Gianini's [Nash-Williams–Tutte theorem in LeanPool](https://github.com/LeanPool/lean-pool/blob/51313807534a39e058e6267ea2468b0e1b226f95/LeanPool/NashWilliamsTutte/Theorems.lean#L42), the latter for simple graphs. Our application allows multigraphs; the earlier formalizations do not give the spherical moment comparison or polar extremizer characterization, and are not imported or replayed. Twenty-six modules were independently replayed and the nine reported axiom checks use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the graph and moment comparison, the revised proof and its Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, established inputs and formal coverage, independently replaying the twenty-six modules. This is not human peer review.

## Revision history

The revision strengthens the anchored graph bound, makes exact cubature and strictness explicit, and adds verification. The results of the [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/convex-geometry-and-geometric-probability/maresch-schuster-polar-sine-volume/note.pdf) are unchanged.
