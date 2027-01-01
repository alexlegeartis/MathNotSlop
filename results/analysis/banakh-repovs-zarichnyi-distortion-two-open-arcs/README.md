# The distortion threshold for open arcs in de Groot metric spaces (2009)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 23 December 2026; revised 1 January 2027.

We prove that an interval embedded with distortion less than two in a locally connected metric space with de Groot's property $\mathrm{GP}_1$ is open. This answers Problem 1.9 of Banakh, Repovš and Zarichnyi (2009). Two translations of nearest parameters on a compact subarc force two nearest points to lie farther apart than the distance to the subarc. Near the interior of the subarc, this distance is locally constant wherever positive, which yields openness. The threshold is sharp by the authors' triode example.

[PDF](note.pdf) · [Proof](proof.md) · [TeX source](note.tex) · [Bibliography](refs.bib) · [Lean sources and verification](https://github.com/alexlegeartis/MathNotSlop/tree/6863191e4bf1494f65f86d6886c5417756e60c3f/results/analysis/banakh-repovs-zarichnyi-distortion-two-open-arcs/lean)

[Banakh, Repovš and Zarichnyi, Problem 1.9, p. 645](https://repovs.splet.arnes.si/files/2022/09/sdarticle8.pdf#page=3) asked whether the openness result for similarity embeddings extends to distortion less than two in a locally connected GP₁ space. Their stronger NP₁ case and triode sharpness example are prior; the present theorem requires only GP₁.


## Verification

The Lean formalization verifies the theorem for arbitrary locally connected metric spaces, with the original four-point predicate, the extended ratio-product distortion and the actual open-embedding conclusion. It also verifies the reparameterized triode example, including its metric, Nagata property, local connectedness, exact distortion and non-openness. No additional mathematical assumptions are used. Ten modules were independently replayed; twelve axiom reports use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the nearest-parameter argument, revised proof and its formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof and formal coverage, independently replaying ten modules. This is not human peer review.

## Revision history

This revision replaces the midpoint and rescaling argument by a direct two-step contradiction with both original Lipschitz constants. It also derives those constants from finite distortion and verifies the reparameterized sharpness example. The main theorem is unchanged. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/afd9e7084e08c0d84fb12b09bfb97b565366d521/results/analysis/banakh-repovs-zarichnyi-distortion-two-open-arcs/note.pdf).
