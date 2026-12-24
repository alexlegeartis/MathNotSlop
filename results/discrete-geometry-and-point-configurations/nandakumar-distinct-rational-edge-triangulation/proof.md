# The question

Nandakumar's 2020 MathOverflow question [@nandakumar] asks for a triangulation of the whole Euclidean plane with distinct rational edge lengths between $1$ and some fixed rational $R>1$. He explicitly requires the tiling to be edge-to-edge, so each edge belongs to exactly two triangles. The two posted answers give an infinite strip and an incomplete hexagonal construction. We settle the basic question, not the suggested further equal-area, equal-perimeter, or integer-length variants.

::: theorem
**Theorem 1**. *For every real $R>1$, there is a locally finite edge-to-edge triangulation of $\mathbb R^2$ with rational-coordinate vertices, in which all edges have distinct rational lengths in $(1,R)$. It may be chosen as the image of an equilateral tessellation by a piecewise affine bi-Lipschitz homeomorphism arbitrarily close to the identity.*
:::

# Proof

#### Three anchors.

By Corvaja, Turchet and Zannier [@ctz Theorem 1.1 of the preprint], for any three noncollinear rational-coordinate points $p_1,p_2,p_3$, the set of points at rational distances from all three is dense in $\mathbb R^2$. The quadratic form in their theorem has rational coefficients and represents $1$, because the two differences between the anchors form a $\mathbb Q$-basis of $\mathbb Q^2$. Every such point has rational coordinates: subtracting its squared-distance equations gives two independent linear equations with rational coefficients and right-hand sides. For at most two prescribed rational anchors, add dummy rational anchors to obtain a noncollinear triple.

#### A shell order.

Fix $1<L<R$. Write the vertices of the equilateral triangular tessellation of side $L$ as $v_{ij}=i(L,0)+j(L/2,\sqrt3 L/2)$, with $i,j\in\mathbb Z$. Neighbor differences are the six vectors $\pm(1,0),\pm(0,1),\pm(1,-1)$ in index coordinates. The shell $$\max\{|i|,|j|,|i+j|\}=r$$ is a hexagonal cycle of $6r$ vertices for $r\ge1$. At a corner there is one inward neighbor, two same-shell neighbors, and three outward neighbors. At any other shell vertex these counts are $2,2,2$. This follows by symmetry from the side $i=r$, $-r<j<0$, whose two inward neighbors are $(r-1,j),(r-1,j+1)$, and the corner $(r,0)$, whose sole inward neighbor is $(r-1,0)$.

Enumerate the origin first and the positive shells in increasing order. On each shell, proceed cyclically from the vertex just after a corner, finishing at that corner. Except for the last corner, there is at most one earlier same-shell neighbor; the last corner has two earlier same-shell neighbors but only one inward neighbor. Thus every vertex has at most three earlier neighbors.

#### Choosing the vertices.

Take $$0<\varepsilon<\min\{L/8,(L-1)/2,(R-L)/2\}.$$ Choose the perturbed vertices in the shell order. Every chosen vertex is rational and within distance $\varepsilon$ of its original location. Require distinct chosen vertices, no three collinear, and all currently assigned edge lengths rational and mutually distinct. These conditions can be maintained inductively. The at-most-three earlier neighbors of the next vertex are noncollinear if three, and can be padded to a noncollinear rational triple otherwise. By the three-anchor result, points at rational distances from the necessary neighbors and with rational coordinates are dense. Only finitely many closed nowhere dense sets must be avoided: previous vertices, lines through pairs of previous vertices, circles centered at earlier neighbors with radii equal to already assigned edge lengths, and perpendicular bisectors of pairs of earlier neighbors. Their complement in the new vertex's open $\varepsilon$-ball contains a nonempty open set. Choose a rational-distance point there.

Every edge is assigned once, at its later vertex. All final edge lengths are rational and distinct, and each lies in $(L-2\varepsilon,L+2\varepsilon)\subset(1,R)$.

#### The global tessellation.

Extend the vertex assignment affinely on each triangle to a continuous map $F=\mathrm{id}+d$. On each original triangle with vertices $v_0,v_1,v_2$, the linear part of $d$ is the product of the difference matrix $$[d(v_1)-d(v_0)\quad d(v_2)-d(v_0)]$$ and the inverse of $[v_1-v_0\quad v_2-v_0]$. The first factor has operator norm at most $2\sqrt2\varepsilon$ by its Frobenius norm. The second has norm $\sqrt2/L$ by the Gram eigenvalues $L^2/2,3L^2/2$. Hence $d$ has Lipschitz constant at most $4\varepsilon/L<1$ on each triangle, and globally by cutting any segment at its finitely many triangle crossings.

It follows that $F$ is bi-Lipschitz onto its image. For each $y\in\mathbb R^2$, the map $x\mapsto y-d(x)$ is a contraction on the complete plane, so it has a fixed point and $F(x)=y$. This proves surjectivity and makes $F$ a global homeomorphism. Its affine image of each triangle is nondegenerate; all intersections and edge incidences are preserved, and the images cover the plane. The tessellation is locally finite by the homeomorphism and local finiteness of the original one. Taking $\varepsilon$ arbitrarily small gives the claimed closeness.

# Antecedents

The arithmetic input is classical for the particular shell order used here. Berry [@berry] proved the density assertion when the squared distances between the three noncollinear anchors are rational and at least one of those distances is rational. In our order a predecessor triple always contains an earlier edge: the two inward neighbors of a noncorner are adjacent; at the last corner its inward neighbor is adjacent to both same-shell neighbors. With fewer than three prescribed anchors one can choose a dummy rational anchor a nonzero rational horizontal or vertical displacement from an actual anchor, off the line through the prescribed pair if necessary, and complete the triple. Geelen, Guo and McKinnon [@ggm Lemma 3.1] used Berry's theorem and rational-coordinate subtraction to perturb finite graphs of bounded degree. The later theorem of Corvaja--Turchet--Zannier removes the need to find the earlier rational edge.

The contribution here is the infinite shell construction with avoidance of all previous lengths, together with a global uniform perturbation estimate ensuring an exact tiling rather than just arbitrarily large finite drawings. No claim is made about pairwise rational distances between all vertices or general finite planar graphs. Targeted searches of the literature, the live question and the Left to Solve solved export (83,688 rows checked on 24 December 2026) found no earlier full answer to the stated bounded edge-to-edge problem.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot (Astra 6.2 Ultra) developed the shell construction and proof, located the arithmetic antecedents, and checked the original question and priority sources.

# AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot review independently verified the source question, the real-density theorem, the shell order, the finite avoidance argument and the global piecewise affine contraction estimate.
