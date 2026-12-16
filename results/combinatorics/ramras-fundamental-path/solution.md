# A Fundamental Path of Length $2n$ in the Even Hypercube (Ramras, 1997)

Assisted by OpenAI Dot.  
Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/)  
Posted by Alexey Kravatskiy · 16 December 2026

## Introduction

Let $Q_n$ be the graph on binary words of length $n$, with adjacency when two words differ in one coordinate. An edge set is *fundamental* if its images under a subgroup of $\operatorname{Aut}(Q_n)$ partition $E(Q_n)$. Mollard and Ramras showed that for even $n$ a cycle of length $2n$ can be fundamental ([Proposition 7, arXiv v3](https://arxiv.org/pdf/1205.4161v3#page=7)). A subgroup of bit translations cannot give a fundamental *path* of that length: it preserves each coordinate direction, so the path would have to use every direction twice and return to its starting vertex.

[Ramras (1997), §5, Conjecture 2, p. 23](https://www.researchgate.net/publication/220621104_Fundamental_Subsets_of_Edges_of_Hypercubes) asks:

> If $n\geq4$ is even then some $P_{2n}\subset Q_n$ is a fundamental set for $Q_n$.

Here $P_{2n}$ has $2n$ edges. The conjecture prescribes neither the subgroup nor the endpoints. Our subgroup has order $2^{n-2}$, the number of pieces in any such decomposition, and the endpoints lie at distance two.

## Construction and proof

**Theorem.** For every even $n\geq4$, a subgroup of order $2^{n-2}$ acts on $Q_n$ so that the images of a single simple $2n$-edge path partition $E(Q_n)$.

Put $m=n-3$. Write the vertices of $Q_n$ as $(z,a,b)$, where $z\in\mathbb Z/4\mathbb Z$ labels the first two bits in cyclic order around their square, $a\in\mathbb F_2$ is one bit, and $b\in\mathbb F_2^m$ is the remaining block. Let $H$ consist of the maps
\[
   (z,a,b)\longmapsto(z+r,a,b+t),\qquad
   r\in\mathbb Z/4\mathbb Z,\quad t\in\mathbb F_2^m,\quad \sum_i t_i=0.
\]
These are automorphisms of $Q_n$, and $|H|=4\cdot2^{m-1}=2^{n-2}$.

Write $p(b)=\sum_i b_i$ in $\mathbb F_2$. The $H$-orbits of edges are:

| The edge changes | Orbit determined by | Number of orbits |
|---|---|---:|
| $z$ | $a,p(b)$ | 4 |
| $a$ | $p(b)$ | 2 |
| $b_i$ | $i,a$ | $2m$ |

Rotations are transitive on square edges and on square vertices. Even translations act transitively on words $b$ of each parity, and on edges in each direction $b_i$ because such an edge has a unique even endpoint. No nonidentity element fixes any edge: a square edge has trivial stabilizer among rotations, and an edge changing $a$ or $b_i$ has a fixed square position. A translation fixing an edge is zero unless it exchanges the endpoints of a $b_i$-edge, which would require the forbidden odd translation by the $i$-th basis vector.

Starting at $(0,0,\mathbf 0)$, take these steps in order:

| Move | Vertex after the move |
|---|---|
| $z\gets z+1$ | $(1,0,\mathbf 0)$ |
| Flip $a$ | $(1,1,\mathbf 0)$ |
| $z\gets z+1$ | $(2,1,\mathbf 0)$ |
| Flip $b_1,\ldots,b_m$ | $(2,1,\mathbf 1)$ |
| $z\gets z+1$ | $(3,1,\mathbf 1)$ |
| Flip $a$ | $(3,0,\mathbf 1)$ |
| $z\gets z-1$ | $(2,0,\mathbf 1)$ |
| Flip $b_1,\ldots,b_m$ | $(2,0,\mathbf 0)$ |

Each row that flips the block consists of $m$ individual edges. No vertex repeats: only the square position $2$ is visited in two separate portions, and those portions have different $a$; within each block of flips, no bit is flipped twice. The final vertex differs from the initial vertex in both square bits.

Since $m$ is odd, the four square steps occur at all four pairs $(a,p(b))$. The two $a$-steps occur at opposite parities, and each $b_i$-step occurs once for each value of $a$. The path thus uses exactly one edge from each orbit. Since the edge stabilizers are trivial, every edge occurs in exactly one $H$-image of the path. $\square$

## Related Work

[Ramras (1997), Example 6](https://www.researchgate.net/publication/220621104_Fundamental_Subsets_of_Edges_of_Hypercubes) gave a fundamental path for $n=4$ using a subgroup that permutes two pairs of coordinate directions. [Mollard and Ramras, *Graphs and Combinatorics* 31 (2015), 729–741](https://doi.org/10.1007/s00373-013-1402-0), [Proposition 7 of arXiv v3](https://arxiv.org/pdf/1205.4161v3#page=7), used bit translations for the fundamental cycle with direction sequence $(1,\ldots,n)^2$. Their translation group cannot yield a fundamental path of equal length, for the reason in the introduction.

An ordinary decomposition into $2n$-edge paths already follows from [Tapadia, Waphare and Borse, arXiv:1804.01243v1 (2018), Corollary 1.3 and Conjecture 1.5](https://arxiv.org/pdf/1804.01243v1#page=2): for even $n\geq4$ they split $4n$-cycles into pairs of paths. Their proof does not supply a subgroup taking one path to all the others. [Saranya, Jeevadoss and Vidhya, *J. Combin. Math. Combin. Comput.* 126 (2025), Theorems 3.3–3.4](https://doi.org/10.61091/jcmcc126-22) give mixed decompositions into stars and four-edge cycles or paths. These do not address the subgroup-orbit requirement for paths of length $2n$.

## AI Usage

OpenAI Dot (Astra 6.3, Max reasoning) developed the construction and drafted the proof.

## AI Reviewers

A separate OpenAI Dot review checked the path, edge orbits and stabilizers and verified the decomposition directly for $n=4,6,8,10,12$. The written proof does not use this enumeration.
