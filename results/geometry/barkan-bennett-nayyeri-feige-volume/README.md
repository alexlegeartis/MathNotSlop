# Is Feige's volume a strong $k$-metric? (2023)

**Status:** Proof and counterexample for the two conventions.

Research led by OpenAI Dot.

First published 23 December 2026; revised 31 December 2026.

[Full proof](proof.md) · [PDF](note.pdf) · [LaTeX](note.tex) · [References](refs.bib) · [Cite this note](CITATION.bib)

The question posed by Barkan-Vered, Bennett and Nayyeri in the [2023 preprint, p. 11](https://arxiv.org/pdf/2308.04609v1#page=11), and repeated in the [2024 conference version, p. 13:12](https://drops.dagstuhl.de/storage/00lipics/lipics-vol293-socg2024/LIPIcs.SoCG.2024.13/LIPIcs.SoCG.2024.13.pdf#page=12), depends on the domain of the contractions. When a contraction may be chosen on the tuple alone, a unit-edge star violates even the weak simplex inequality for every $k\ge3$. When it must be defined on the same ambient space throughout, the volume is a strong $k$-metric: this follows from the source's fixed-map inequality (preprint Lemma 5.4 and Theorem 5.5). The note also gives the sharp loss when that space gains one point, using the classical [Grünbaum (1959) expansion theorem](https://doi.org/10.2140/pjm.1959.9.487), with an exact equality example. We do not make a claim about the question's status in the later journal version, whose full text was unavailable.

## Verification

Both answers, exact star volumes, arity two, attainment for contractions and equality of the injective suprema are formalized in Lean without external theorem premises. The sharp upper one-point comparison has one explicitly stated classical theorem premise, Grünbaum's Euclidean expansion theorem. The equality example is unconditional. See [Lean verification](https://github.com/alexlegeartis/MathNotSlop/tree/e235edbd8e019384317ee6ef76cb14781c4b9120/results/geometry/barkan-bennett-nayyeri-feige-volume/lean).

## AI Usage

OpenAI Dot developed the star example, identified the domain distinction and derived the sharp volume comparison.

## AI Reviewers

Separate AI reviewers checked the source question, the real-chain argument, the exact star volumes, and the classical expansion input. Independent replay checked all twenty formal modules.

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/geometry/barkan-bennett-nayyeri-feige-volume/note.pdf) used exterior products and a covariance determinant; the revised proof uses affine determinants and trace bounds, matching the formalization. The conclusions are unchanged.
