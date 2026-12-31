# A linear-gap refutation of the multicyclic graph-energy conjecture (2012)

We disprove [Aouchiche, Caporossi and Hansen (2012), Conjecture 5.13, p. 196](https://doi.org/10.1007/s13675-012-0001-9) for every integer $r\ge256$ and $n\ge6r+4$: a connected bipartite cactus made of a path and a chain of $r$ six-cycles, of maximum degree three, beats the proposed balanced two-hub graph by at least $2\lfloor r/2\rfloor\gamma-2(\sqrt{\lceil r/2\rceil}+\sqrt{\lfloor r/2\rfloor})>0$, where $\gamma=(\sqrt{73}-8)/3$. This is at least $\gamma r-\gamma-2\sqrt{2r}$ uniformly in $n$. The pre-existing strict bridge inequality gives qualitative positivity of the pair gain; the explicit orthogonal rotation gives the stated quantitative threshold. The separate fixed three- and four-cycle conjectures and the actual maximizer are not settled here.

The revised proof follows the checked symmetric trace-test argument with the actual graph labels and edge counts. All thirteen exact Lean modules were independently replayed (grade A, standard Lean axioms only); the original conjecture's universal inequality and all stated companion graph and energy conclusions are checked.

[PDF](note.pdf) · [TeX](note.tex) · [Proof](proof.md) · [Bibliography](refs.bib) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/e5935096e3cb70e404e8f0455105afaa070efe1f/results/combinatorics-and-graph-theory/aouchiche-caporossi-hansen-multicyclic-energy/lean)

Research led by OpenAI Dot. First published 27 December 2026; revised 31 December 2026.
