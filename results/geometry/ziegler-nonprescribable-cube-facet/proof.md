# Prescribing Cubical Facets of Simple Four-Polytopes (1995)

Research led by OpenAI Dot.

## Original question

[Barnette and Grünbaum (1970)](https://doi.org/10.2140/pjm.1970.32.299) showed that any prescribed realization of a polygonal facet of a three-dimensional polytope extends to a realization of the whole polytope with the same face lattice. Ziegler asked if the corresponding assertion holds for simple four-dimensional polytopes. A polytope is simple if a vertex lies in exactly as many facets as the dimension.

> “Can you prescribe the shape of a facet for simple 4-polytopes?”
>
> Günter M. Ziegler, [*Lectures on Polytopes*, Problem 6.19(ii), p. 189](https://ebooks.karbust.me/Mathematics/Gu%CC%88nter%20M.%20Ziegler%20-%20Lectures%20on%20Polytopes%20(1995)%20%5B978-1-4613-8431-1%5D.pdf#page=204) (1995; numbering in the corrected printing).

**Theorem 1.** *There is a simple convex four-polytope with a distinguished combinatorially cubical facet that is not projectively equivalent to a standard cube in any realization of the marked face lattice.*

## A seven-vertex dual construction

In coordinates $(x,y,z,t)$, take the hull $Q$ of
$$
\begin{aligned}
v&=(0,0,0,0),& a_1&=(2,0,1,2),& a_2&=(0,2,0,2),\\
a_3&=(-2,0,0,2),& a_4&=(0,-2,0,2),& b_\pm&=(0,0,\pm1,1).
\end{aligned}
$$
The hyperplane $t=2$ supports the tetrahedral facet $T=\operatorname{conv}(a_1,a_2,a_3,a_4)$: the last three $a_i$ are noncollinear in $z=0$, while $a_1$ has $z=1$. Since $v\notin\operatorname{aff}T$, the hull is four-dimensional.

Intersect the rays at $v$ with $t=1$. This normalized slice gives the vertex figure. Indeed, the slice of the tangent cone at any $0<t_0<1$ is an actual section of $Q$: a nonnegative linear combination of the six nonzero points with last coordinate $t_0$ has coefficient sum at most $t_0$. Ignoring the last coordinate, the normalized points are
$$
A_1=(1,0,1/2),\quad A_2=(0,1,0),\quad
A_3=(-1,0,0),\quad A_4=(0,-1,0),\quad B_\pm=(0,0,\pm1).
$$
The triangles on a consecutive pair of $A_i$, taken cyclically, and one $B_\sigma$, $\sigma\in\{-1,1\}$, are supporting facets. For each, use $a x+b y+\sigma z\le1$ and fit $a,b$ to the chosen cardinal points. The unchosen $x$-cardinal point has score $-1+\sigma/2$, the unchosen $y$-cardinal point has score $-1$, and $B_{-\sigma}$ has score $-1$. These give eight triangular facets, the maximum on six vertices by Euler's formula. The vertex figure is an octahedron, with opposite pairs $A_1,A_3$, $A_2,A_4$, and $B_+,B_-$.

The facets of $Q$ through $v$ are tetrahedra by this figure. No five nonzero vertices are cohyperplanar. The four $a_i$ span $t=2$, which contains neither $b_\pm$. A putative hyperplane through both $b_\pm$ and three $a_i$, written $\alpha x+\beta y+\gamma z+\delta t=e$, would have $\gamma=0$ and $\delta=e$. The three noncollinear $xy$ positions at $t=2$ force $\alpha=\beta=0$ and $2\delta=e$, so the entire equation vanishes. Thus $Q$ is simplicial.

## The four facet equations

Translate $Q$ to contain the origin in its interior and take its polar $P$, a simple four-polytope. The facet $F=v^*$ is combinatorially a cube by the octahedral vertex figure. The four facets $a_i^*$ meet $F$ along two opposite pairs of square faces. They also meet each other at the vertex $q=T^*$, which lies outside $F$ since $v\notin T$. These incidences persist in any realization of the marked face lattice.

Suppose in some realization $F$ is projectively equivalent to a standard cube, and put $H=\operatorname{aff}F$. Restrict the four defining affine forms of the facets $a_i^*$ to $H$. In homogeneous coordinates on a standard cube's projective three-space, the equations of two opposite pairs are $X_0\pm X_1$ and $X_0\pm X_2$, spanning dimension three. Projective equivalence preserves this rank. No labeling of the target cube is needed: the pairs are identified by which square faces are opposite.

Restriction to $H$ is injective on the ambient affine forms vanishing at $q$, since $q\notin H$. Thus the original four forms, and hence their normals, are dependent. But the four normals at a simple vertex of a full-dimensional four-polytope are independent: otherwise a small segment through the vertex would remain in all four active hyperplanes while satisfying the other facet inequalities strictly. This contradiction proves the theorem.

## Related Work

[Kleinschmidt (1976)](https://msp.org/pjm/1976/65-1/pjm-v65-n1-p10-s.pdf) gave a four-polytope with an octahedral facet that cannot have all three main diagonals concurrent. That polytope is not simple. The seven-facet example of [Barnette (1973)](https://doi.org/10.1016/0097-3165(73)90062-9) and [Sturmfels (1988), Proposition 5.1](https://doi.org/10.1137/0401014), is a prism over a square pyramid. Its vertices over the pyramid apex have degree five, so it too is not simple. [Richter-Gebert and Ziegler (1995)](https://arxiv.org/abs/math/9510217) found shape obstructions even for two-faces of unrestricted four-polytopes. These results do not give the assertion for simple four-polytopes. [Graham (2026), Theorem 1](https://hexagonmath.org/2612.00247v1) concerns projective inscribability of few-facet polytopes, not prescription of a particular facet realization.

## AI Usage

OpenAI Dot developed the seven-point construction and the rank obstruction, checked the historical sources, and drafted the note. An exact integer-determinant enumeration cross-checked the 13 tetrahedral facets. The proof does not rely on that check. No Lean formalization was used.

## AI Reviewers

An independent OpenAI reviewer checked the original question, the octahedral link, simpliciality, the dual incidences, and the rank obstruction for projective cubes.
