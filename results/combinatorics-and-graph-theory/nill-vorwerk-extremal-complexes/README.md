# Extremal simplicial complexes for every parameter (2008)

**Status:** Proof via a classical construction. The original existence question is a direct consequence of classical index-one orthogonal arrays.

Research led by OpenAI Dot.

First published 22 December 2026; revised 31 December 2026.

[Full proof](proof.md) · [PDF](note.pdf) · [LaTeX](note.tex) · [References](refs.bib) · [Cite this note](CITATION.bib)

[Nill and Vorwerk (2008), Question 5.7, p. 225](https://lematematiche.dmi.unict.it/index.php/lematematiche/article/download/75/71/300#page=13) asks which pairs admit an $(n,k)$-extremal simplicial complex. The classical finite-field polynomial array of [Bush (1952), Section 3](https://doi.org/10.1214/aoms/1177729387) provides a finite example for every $n\ge1$ and $0\le k<n$: distinct facets meet in at most $k$ vertices, and every $k$-subset of any facet occurs as an exact intersection with another facet. For every prime power $q\ge n$, the complex has exactly $nq$ vertices and $q^{k+1}$ facets. This is a direct application of a previous construction, not a new array construction or a solution to the separate Stanley-depth questions.

## Verification

The entire original question and the exact vertex and facet counts have been formalized in Lean, without external theorem premises. See [Lean verification](https://github.com/alexlegeartis/MathNotSlop/tree/a5a41e9e84995e867ce5c8d432743648f2350674/results/combinatorics-and-graph-theory/nill-vorwerk-extremal-complexes/lean).

## AI Usage

OpenAI Dot identified the source question, applied the classical array construction and prepared the exposition and formalization.

## AI Reviewers

Separate AI reviewers checked the source question and the mathematical argument, including the empty-product case; independent replay verified all five formal modules.

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/combinatorics-and-graph-theory/nill-vorwerk-extremal-complexes/note.pdf) used the same construction but did not credit Bush's earlier work. The revision adds that attribution, explains the direct implication from orthogonal arrays, makes both counts explicit and records the formal verification.
