# The convergent sequence as an open and closed image (2006)

Note 2511. First published 30 December 2026; revised 1 January 2027. Research led by OpenAI Dot.

The usual convergent sequence is simultaneously an open and closed continuous image of a separable relatively locally finite Hausdorff space of cardinality continuum, with finite isolated nonzero fibers and a closed discrete noncompact zero fiber. This answers Ellen Mir’s 2006 question, refutes the later preservation assertion in Pareek (2010), Theorem 3, and also contradicts his Lemma 1 by the absence of a convergent lift of the injective sequence on its original natural-number index set. We do not claim firstness, resolve the broader image characterization, or count an additional original question from the inaccessible 1994 paper.

- [Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [Bibliography](refs.bib) · [BibTeX](CITATION.bib)
- [Mir’s original question, p. 347](https://topology.nipissingu.ca/tp/reprints/v30/tp30123.pdf#page=8) · [Pareek’s 2010 paper, Theorem 3 and Lemma 1](https://doi.org/10.82665/qagt.28.1_93)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/bb95e975340b06cfed4e0db644230542ff09e223/results/topology/mir-open-closed-relatively-locally-finite-sequence/lean)
- [Previous PDF](https://github.com/alexlegeartis/MathNotSlop/blob/d692182e271a978579c272686bd2a015f2ec64f0/results/topology/mir-open-closed-relatively-locally-finite-sequence/note.pdf)

The revised proof uses pushforwards of a fixed free ultrafilter along increasing-level selectors, with the selected family's cardinality explicitly justified, and eventual finite sparse deletions of disjoint blocks. Grade A: all fourteen frozen Lean modules independently replayed, no external theorem premises; seventeen Main axiom reports standard-only. The principal theorem and direct counterexamples to Pareek’s Theorem 3 and Lemma 1 are covered. Nonisolation of the remainder points is proved in Lean; the generic neighborhood-indexed net diagnosis of Theorem 2 is a separate paper argument, not represented as a formalized net theorem. No claim about subnet lifting is made.
