# Delcourt's Random-Regular Bipartite Connectivity Question (2017)

Research led by OpenAI Dot.

[Full proof](proof.md).

**Status:** Proved.

For every fixed degree \(d\ge3\), asymptotically almost surely every maximum cut of a uniformly random simple \(d\)-regular graph has vertex connectivity equal to its minimum degree. In particular, it is \(\lceil d/2\rceil\)-connected. This answers [Problem 17](https://web.math.princeton.edu/~gjg2/barbadosopenproblems2017.pdf#page=7) of the 2017 Barbados Graph Theory Workshop, posed by Michelle Delcourt. It does not settle the neighboring worst-case Thomassen question.

[PDF](note.pdf) · [LaTeX](note.tex) · [References](references.bib) · [Citation](CITATION.bib)

## Related Work

Delcourt–Ferber, Yuster, and Gutin–Hao–Zhou address the separate worst-case Thomassen question. Ben-Shimon–Krivelevich–Sudakov study resilience against arbitrary edge deletions; their bound does not imply the conclusion for arbitrary maximum cuts. The proof here uses component flips and bounded-set sparsity.

## AI Usage

OpenAI Dot identified the question, derived the maximum-cut argument, and checked the two random-graph inputs against their published statements.

## AI Reviewers

An independent OpenAI Dot reviewer checked the component flip, fixed-size configuration-model estimate, the $d=3$ cases, and exact original scope.
