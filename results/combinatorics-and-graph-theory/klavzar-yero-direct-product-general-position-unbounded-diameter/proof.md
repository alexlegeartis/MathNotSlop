# General position in direct products of unbounded diameter (2019)

Alexey Kravatskiy

Research led by OpenAI Dot

31 December 2026

## Abstract

For every odd integer $D\ge3$ and every integer $a\ge2$, there is a connected direct product $X=G\times K_2$ with diameter $D$ such that $\operatorname{gp}(X)=\omega(X_{\rm SR})=2a$, where $\operatorname{gp}$ is the general position number and $X_{\rm SR}$ is the strong resolving graph. This refutes Problem 3.4 of Klavžar and Yero, which asks whether equality between these invariants can occur only in diameter two. The construction replaces one vertex of an odd cycle by independent twins.

## Original question

All graphs are finite and simple. For a connected graph $X$, its general position number $\operatorname{gp}(X)$ is the largest size of a vertex set in which no three distinct vertices lie on a common geodesic. Two distinct vertices $u,v$ are mutually maximally distant if $d_X(w,v)\le d_X(u,v)$ for every neighbor $w$ of $u$, and the analogous inequality holds with $u$ and $v$ exchanged. The strong resolving graph $X_{\rm SR}$ has the vertices of $X$ and edges precisely the mutually maximally distant pairs. Its clique number is denoted by $\omega(X_{\rm SR})$.

Klavžar and Yero [1] proved that $\operatorname{gp}(X)\ge\omega(X_{\rm SR})$ for every connected graph $X$. For the direct product $G\times H$, two vertices $(g,h)$ and $(g',h')$ are adjacent if and only if $gg'\in E(G)$ and $hh'\in E(H)$. The authors asked:

> Is it true that $\operatorname{gp}(G\times H)=\omega((G\times H)_{\rm SR})$ can only hold in the case when $\operatorname{diam}(G\times H)=2$?

Source: [Klavžar and Yero, Problem 3.4, p. 5 of the preprint](https://arxiv.org/pdf/1906.00935v1#page=5), Open Mathematics 17 (2019), p. 1129.

We show that the diameter is unbounded even when one factor is $K_2$.

## Construction and proof

**Theorem.** Let $D\ge3$ be odd and $a\ge2$ an integer. Form $G$ from the cycle $C_D$ by replacing a single vertex by an independent set of $a$ vertices, each having precisely the two neighbors of the replaced vertex. Then $X=G\times K_2$ is connected and

$$
\operatorname{diam}(X)=D,\qquad
\operatorname{gp}(X)=\omega(X_{\rm SR})=2a.
$$

*Proof.* Index $C_D$ by $\mathbb Z/D\mathbb Z$ so that the replaced vertex is $0$, and index $K_2$ by $\mathbb Z/2\mathbb Z$. First, the map

$$
k\longmapsto(k\bmod D,k\bmod2),\qquad k\in\mathbb Z/(2D)\mathbb Z,
$$

is bijective since $D$ is odd. It takes consecutive indices to adjacent vertices of $C_D\times K_2$. Every vertex of that product has degree two, so the map is an isomorphism from $C_{2D}$.

Consequently, $X$ is obtained from $C_{2D}$ by replacing its two opposite vertices, $0$ and $D$, by independent sets $A_0$ and $A_D$, each of size $a$. Every other vertex of the cycle remains a singleton, and the edges joining consecutive fibers are all present. In particular, when $D=3$ the factor $G$ is $K_{a,1,1}$ and the base of this construction is the six-cycle.

Let $\pi:X\to C_{2D}$ send each vertex to its cycle index. If two vertices have different cycle indices, their distance in $X$ equals the distance between those indices in $C_{2D}$. Indeed, an $X$-path projects to a walk of the same length, while a shortest path in the cycle lifts to a path of the same length by choosing representatives of all intermediate fibers. Distinct vertices in a single fiber $A_0$ or $A_D$ have distance two, since they are nonadjacent and share neighbors. This proves that $X$ is connected and has diameter $D$, attained between $A_0$ and $A_D$.

The set $S=A_0\cup A_D$ is a clique in $X_{\rm SR}$. Two vertices within a fiber share their neighbors and have distance two, so each is maximally distant from the other. Two vertices in opposite fibers have distance $D$, the diameter, and are therefore also mutually maximally distant. By Theorem 3.1 of [1],

$$
2a\le\omega(X_{\rm SR})\le\operatorname{gp}(X).
$$

For clarity, the second inequality follows because a vertex strictly between two others on a geodesic has a neighbor farther from an endpoint than itself. Such a triple cannot lie in a clique of the strong resolving graph.

It remains to bound an arbitrary general position set $T$. The singletons outside the two expanded fibers form two open semicircles $P_1,P_2$, each with $D-1$ vertices. Their subpaths are geodesics: their lengths are at most $D-2$, less than half the cycle length. There are three cases.

*Both fibers are met.* Choose $u\in T\cap A_0$ and $v\in T\cap A_D$. Every singleton lies internally on one of the two length-$D$ geodesics from $u$ to $v$. Thus $T$ contains no singleton, and $|T|\le2a$.

*Exactly one fiber is met.* Choose $u$ in that fiber and in $T$. Along either semicircle, the distances from $u$ to its successive singletons are $1,2,\ldots,D-1$. If two of them belonged to $T$, the nearer would lie on a geodesic from $u$ to the farther. Hence each semicircle contributes at most one vertex, so $|T|\le a+2\le2a$.

*Neither fiber is met.* Each open semicircle is an isometric path, so at most two of its vertices lie in $T$. Thus $|T|\le4\le2a$.

The upper bound in all three cases is $2a$, and the clique $S$ gives equality in both invariants. $\square$

## Related Work

The general technique of using isometric paths to bound general position sets goes back to Manuel and Klavžar [2], who in particular determined the general position number of cycles. Anand et al. [3, Theorem 5.1] proved that the general position number equals the independence number in connected bipartite graphs of diameter two or three with at least three vertices. Thus the diameter-three general position value is also accessible using their theorem, already cited in the original article. The argument above gives a single construction and calculation for every odd diameter.

The generalized lexicographic construction in [1, Theorem 5.1] replaces vertices of a base graph by cliques and assumes equality of the two invariants in the base. Here the two expanded fibers are independent sets, and the base $C_{2D}$ itself has general position number three but strong resolving clique number two. The uniform lexicographic-product formula in Klavžar et al. [4, Theorem 5.3] likewise uses projections of general position sets, but requires identical fibers, unlike the present opposite-vertex expansion.

Roy, Klavžar and Lakshmanan [5] study double graphs that retain edges within each of the two layers, whereas our product $G\times K_2$ contains only edges between layers. Hamed-Labbafian and Tavakoli [6] study general position in direct products arising from unitary Cayley graphs. Their results concern balanced complete multipartite factors, not the nonuniform cycle expansion used here. The survey of Chandran, Klavžar and Tuite [7, Section 2.4.2] discusses the complete-graph direct products studied in [1] and the separate question on strong-product multiplicativity. Our result addresses only Problem 3.4 for direct products; it does not characterize all equality cases.

## AI Usage

OpenAI Dot developed the opposite-fiber construction, proved the two invariant values, and examined the original problem and related literature.

## AI Reviewers

A separate OpenAI Dot reviewer independently checked the original question, the complete proof including diameter three, and the related literature. No human peer review or formal kernel verification is asserted.

## References

1. S. Klavžar and I. G. Yero. The general position problem and strong resolving graphs. *Open Mathematics* 17 (2019), 1126–1135. [DOI](https://doi.org/10.1515/math-2019-0088); [arXiv:1906.00935v1](https://arxiv.org/abs/1906.00935v1).
2. P. Manuel and S. Klavžar. A general position problem in graph theory. *Bulletin of the Australian Mathematical Society* 98 (2018), 177–187. [DOI](https://doi.org/10.1017/S0004972718000473).
3. B. S. Anand, U. Chandran S. V., M. Changat, S. Klavžar and E. J. Thomas. Characterization of general position sets and its applications to cographs and bipartite graphs. *Applied Mathematics and Computation* 359 (2019), 84–89. [DOI](https://doi.org/10.1016/j.amc.2019.04.064); [arXiv:1812.08460](https://arxiv.org/abs/1812.08460).
4. S. Klavžar, D. Kuziak, I. Peterin and I. G. Yero. A Steiner general position problem in graph theory. *Computational and Applied Mathematics* 40 (2021), 223. [DOI](https://doi.org/10.1007/s40314-021-01619-y); [arXiv:2105.08391](https://arxiv.org/abs/2105.08391).
5. D. Roy, S. Klavžar and A. Lakshmanan S. Mutual-visibility and general position in double graphs and in Mycielskians. *Applied Mathematics and Computation* 488 (2025), 129131. [DOI](https://doi.org/10.1016/j.amc.2024.129131); [arXiv:2403.05120](https://arxiv.org/abs/2403.05120).
6. Z. Hamed-Labbafian and M. Tavakoli. General Position and Edge General Position Problems for Unitary Cayley Graphs: A Direct Product Approach. *Journal of Mathematics* 2026, 3684640. [DOI](https://doi.org/10.1155/jom/3684640).
7. U. Chandran S. V., S. Klavžar and J. Tuite. The general position problem: a survey. *Ars Mathematica Contemporanea* (2026). [DOI](https://doi.org/10.26493/1855-3974.3625.8ef).
