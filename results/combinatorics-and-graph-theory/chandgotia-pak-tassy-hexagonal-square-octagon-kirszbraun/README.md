# Kirszbraun Graphs for the Hexagonal and Square-Octagon Lattices (2018)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

Nishant Chandgotia, Igor Pak and Martin Tassy, [*Kirszbraun-type theorems for graphs*](https://doi.org/10.1016/j.jctb.2018.11.007), *Journal of Combinatorial Theory, Series B* 137 (2019), 10–24, ask in [Section 6.1, p. 9, arXiv v2 (2018)](https://arxiv.org/pdf/1710.11007v2#page=9):

> It would be interesting to find characterizations for other bipartite domain graphs such as the hexagonal and the square-octahedral lattice.

The [2017 predecessor](https://arxiv.org/pdf/1710.11007v1#page=7) names the triangular and hexagonal lattices. We address both lattices named together in 2018, not the triangular lattice.

## Result and scope

A graph is hexagonal-lattice Kirszbraun if and only if a fixed collection of arithmetic ball-intersection conditions, each involving at most six balls, holds. For the square-octagon lattice the corresponding bound is eight. The conditions depend only on the radii and distances between the ball centers and are explicit finite disjunctions of linear tests and congruences. They characterize both nonexpansive extensions and bipartition-preserving homomorphism extensions, including when the target is infinite. The key is a finite-witness theorem for isometric subgraphs of integer lattices. In particular, both properties of a finite target graph are decidable in polynomial time. This answers the joint question posed by Chandgotia, Pak and Tassy in 2018.

The classical embeddings of both lattices into integer lattices are due to [Deza–Shtogrin (2002)](https://doi.org/10.1016/S0012-365X(01)00074-7), with the square-octagon case already in [their 1996 work](https://doi.org/10.1070/RM1996v051n06ABEH003004). The finite-witness argument extends the source's full-grid mechanism, and the target-only tests show ordinary Helly bounds are not necessary. No optimal arity or time bound, or separate faster square-lattice recognition bound, is claimed.

## Proof

- [Research note](note.pdf)
- [Markdown proof](proof.md)
- [LaTeX source](note.tex)
- [Bibliography](refs.bib)

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared this note.

## AI Reviewers

Two independent OpenAI Dot reviewers checked the original question, the mathematical arguments, the relevant prior work and the stated scope. The second review was blinded to the first review's verdict.
