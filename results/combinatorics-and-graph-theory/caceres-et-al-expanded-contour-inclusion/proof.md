# A counterexample to the expanded-contour inclusion (2005)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

A connected graph on thirteen vertices has an eccentric vertex of one of its contour vertices that lies on no geodesic joining two contour vertices. This disproves the expanded-contour inclusion asked by Cáceres et al. in 2005 and repeated in 2006. An explicit distance matrix certifies the counterexample. In this graph the second geodetic closure of the contour is still the entire vertex set.

## Original question

Let $G=(V,E)$ be a finite simple connected graph. Write $d(x,y)$ for the shortest-path distance and $e(x)=\max_{y\in V}d(x,y)$ for the eccentricity of $x$. The *contour* of $G$ is

$$
C=\mathrm{Ct}(G)=\{x\in V:e(x)\ge e(y)\text{ for every neighbor }y\text{ of }x\}.
$$

For $S\subseteq V$, let $\mathrm{Ecc}_G(S)=\{w\in V:d(x,w)=e(x)\text{ for some }x\in S\}$, and let $I[S]$ be the set of vertices on at least one geodesic with endpoints in $S$, with $I[x,y]=I[\{x,y\}]$. Write $\Omega(G)=C\cup\mathrm{Ecc}_G(C)$ for the expanded contour.

[Cáceres et al. (2005)](https://web.mat.upc.edu/ignacio.m.pelayo/research/ENDM05.pdf#page=5), immediately after Proposition 3.3 on p. 29, ask whether

$$
\mathrm{Ecc}_G(C)\subseteq I[C]
\tag{1}
$$

holds for every connected graph. Since $C\subseteq I[C]$, this is equivalent to $\Omega(G)\subseteq I[C]$, the formulation in their [2006 article](https://doi.org/10.1016/j.disc.2005.12.012), Section 3.1 after Corollary 21 and in Remark 22 ([author manuscript, PDF p. 12](https://web.mat.upc.edu/carlos.seara/data/publications/articles/paperDM5.pdf#page=12)). [Brešar, Kovše and Tepeh (2011)](https://doi.org/10.1007/978-0-8176-4789-6_8), Section 8.5, p. 212, repeat the latter formulation as open. The separate question whether $I[I[C]]=V$ for every graph is not addressed here.

**Theorem.** There is a connected simple graph with thirteen vertices and seventeen edges for which $\mathrm{Ecc}_G(C)\not\subseteq I[C]$.

## Proof

Use the vertex set $\{0,1,\ldots,12\}$ and the edge set consisting of the following unordered pairs:

$$
\begin{aligned}
 &(0,2),(0,12),(1,4),(1,11),(2,3),(2,8),(2,11),\\
 &(3,5),(3,8),(4,5),(4,9),(5,6),(6,7),(6,8),\\
 &(7,10),(9,12),(10,11).
\end{aligned}
$$

The graph is connected. In row and column order $0,1,\ldots,12$, its distance matrix is

$$
D=\begin{pmatrix}
0&3&1&2&3&3&3&4&2&2&3&2&1\\
3&0&2&3&1&2&3&3&3&2&2&1&3\\
1&2&0&1&3&2&2&3&1&3&2&1&2\\
2&3&1&0&2&1&2&3&1&3&3&2&3\\
3&1&3&2&0&1&2&3&3&1&3&2&2\\
3&2&2&1&1&0&1&2&2&2&3&3&3\\
3&3&2&2&2&1&0&1&1&3&2&3&4\\
4&3&3&3&3&2&1&0&2&4&1&2&5\\
2&3&1&1&3&2&1&2&0&4&3&2&3\\
2&2&3&3&1&2&3&4&4&0&4&3&1\\
3&2&2&3&3&3&2&1&3&4&0&1&4\\
2&1&1&2&2&3&3&2&2&3&1&0&3\\
1&3&2&3&2&3&4&5&3&1&4&3&0
\end{pmatrix}.
$$

For a direct verification, each row indexed by $x$ has its unique zero at $x$, differs by at most one across each listed edge, and every positive entry has a neighbor entry exactly one less. The first edge condition bounds the row value at $y$ above by the length of any path from $x$ to $y$. The second constructs a path of that exact length by descending to the unique zero. Thus the matrix gives precisely the shortest-path distances.

The row maxima are

$$
(e(0),\ldots,e(12))=(4,3,3,3,3,3,4,5,4,4,4,3,5).
$$

Comparison with the edge list shows that $C=\{1,7,8,12\}$. Indeed, these four vertices have no neighbor of greater eccentricity. For each of the remaining vertices, a neighbor with strictly greater eccentricity is given by

$$
\begin{gathered}
0\mapsto 12,\quad 2\mapsto 0,\quad 3\mapsto 8,\quad
4\mapsto 9,\quad 5\mapsto 6,\\
6\mapsto 7,\quad 9\mapsto 12,\quad 10\mapsto 7,\quad
11\mapsto 10.
\end{gathered}
$$

Take $w=3$. We have $d(1,3)=3=e(1)$ and $1\in C$, so $w\in\mathrm{Ecc}_G(C)$. For all six distinct pairs of contour vertices, the distance and the sum of distances through $w$ are

| $(x,y)$ | $d(x,y)$ | $d(x,3)+d(3,y)$ |
|---|---:|---:|
| $(1,7)$ | 3 | 6 |
| $(1,8)$ | 3 | 4 |
| $(1,12)$ | 3 | 6 |
| $(7,8)$ | 2 | 4 |
| $(7,12)$ | 5 | 6 |
| $(8,12)$ | 3 | 4 |

Every inequality is strict. Repeated endpoints cannot witness $w$ either, because $w\notin C$. Hence $w$ is on no shortest path between two vertices of $C$, so $w\notin I[C]$. This disproves (1). $\square$

In fact, the same matrix gives $I[C]=V\setminus\{3\}$. For example, $2\in I[1,8]$ and $5\in I[7,12]$, and $3\in I[2,5]$. Hence $I[I[C]]=V$ for this graph. The counterexample therefore does not refute the two-iteration assertion.

## Relation to earlier results

The expanded contour is always geodetic by [Cáceres et al. (2006)](https://doi.org/10.1016/j.disc.2005.12.012), Theorem 18. Their Remark 22 gives a graph where $\mathrm{Ecc}_G(C)\not\subseteq C$ and $\mathrm{Ecc}_G(V)\not\subseteq I[C]$, but nevertheless $\Omega(G)\subseteq I[C]$. Neither of those weaker failures yields the one above. Their Theorem 24 treats contours whose nonperipheral vertices have equal eccentricities. Our graph has nonperipheral contour vertices of eccentricities 3 and 4.

The related convex-hull and iteration results of [Cáceres et al. (2005)](https://doi.org/10.1016/j.disc.2005.03.020) and their [result on chordal graphs (2008)](https://web.mat.upc.edu/carlos.seara/data/publications/articles/Geodeticity.pdf) concern the geodeticity of the contour or the behavior of its iterated closures, not the expanded-contour inclusion. [Artigas et al. (2013)](https://www.professores.uff.br/dartigas/wp-content/uploads/sites/156/2017/10/pdfArtigas-OntheContourofGraphs.pdf) determine when the diameter forces the contour to be geodetic, and exhibit graphs of larger diameter where it is not. The four smallest graphs with non-geodetic contour illustrated by [Oliveira and Artigas (2015), Figure 1](https://proceedings.sbmac.org.br/sbmac/article/download/528/534/1067) do not give (1)'s failure: in each the unique missing vertex $d$ is not an eccentric vertex of any contour vertex. Further constructions with non-geodetic contours appear in [Dantas, Silva and Artigas (2015)](https://proceedings.sbmac.org.br/sbmac/article/download/523/529/1057) and [Artigas et al. (2015)](https://doi.org/10.21711/231766362015/rmc447).

In [Oliveira's 2016 thesis](https://rgc.uff.br/wp-content/uploads/sites/25/2022/01/OliveiraArtigasMonografia.pdf), Theorem 2 and Figures 3.3–3.4, pp. 11–12, the ladder examples are enlarged using twin vertices. The missing copies of $d$ and the eccentric vertices outside the contour (copies of the lower vertex next to the right endpoint) play different roles. The thesis also gives computational results about the geodeticity of the contour and its second closure, pp. 15–17; see also [Artigas et al. (2018)](https://doi.org/10.1111/itor.12290). Those results address different properties from (1). We claim neither a smallest counterexample nor any stronger assertion about the number of iterations.

## AI Usage

OpenAI Dot found the explicit graph, developed its distance certificate, checked the historical question and related literature, and prepared this note.

## AI Reviewers

An independent OpenAI Dot researcher recomputed the distances and the contour and eccentricity sets using a separate breadth-first search, verified the hand-checkable certificate, and checked the original formulation and related literature. No formalization or human review is claimed.

[Bibliography](refs.bib)
