# The problem

In the conclusion of his 2010 paper [@hasan10 §4], Hasan asks for a characterization and efficient recognition of biprojective polyhedra, and for a nontrivial class of examples. The notion is also discussed in [@hasan13]. For a full-dimensional convex three-polytope $P$, call a projection direction admissible if it is parallel to none of the facets of $P$. Write $s(u)$ for the number of sides of its shadow along an admissible unit direction $u$. Biprojectivity means that the range of $s$ consists of two distinct integers. The tetrahedron, rectangular pyramid, and octahedron supply the pairs $(3,4)$, $(4,5)$ and $(4,6)$ respectively [@hasan13].

::: theorem
**Theorem 1**. *The only possible differences of the two shadow sizes are $1,2,4$, and each occurs. Every consecutive pair $(k,k+1)$ with $k\ge3$ occurs, and there are examples of arbitrarily large size for each gap. Further, biprojectivity has the exact local characterization below and can be recognized in $O(e^2\log e)$ arithmetic and comparison operations, using $O(e^2)$ space, given a polyhedron with $e$ edges and its facet incidences.*
:::

# Spherical jumps

For an outward facet normal $n_f$, admissibility says $n_f\cdot u\ne0$. The silhouette count is $$s(u)=\sum_{fg}\mathbf 1_{\{(n_f\cdot u)(n_g\cdot u)<0\}},
\tag{1}$$ where the sum has one term for each edge, with its two incident facets $f,g$. Indeed, every exposed shadow edge lifts to a nondegenerate edge of $P$: its exposing vector is orthogonal to $u$, so neither a facet nor a point can project onto that edge. For a polyhedral edge, the interior of its normal cone meets $u^\perp$ exactly when its adjacent outward facet normals have opposite signs on $u$. This also proves the converse and prevents overcounting.

The distinct great circles $H=n_f^\perp\cap S^2$ partition the sphere into chambers. Fix a unit representative $n$ for each $H$. At a point $u$ on an open arc of $H$ between arrangement vertices, let $J_H(u)$ be the jump of $s$ from its negative to its positive side. Only the one or two facets with normals $n_f=\sigma_f n$ change their signs, and such opposite facets cannot share an edge. Their contributions are $$J_f(u)=-\sigma_f\sum_{g:\,f\cap g\text{ is an edge}}
                 \operatorname{sgn}(n_g\cdot u).
\tag{2}$$ The projection of $n_g$ onto the plane of $f$ is an outward conormal to their common polygon edge. When moving along $H$, its sign changes exactly at the edge direction. A convex polygon has at most two parallel edges; if there are two, their outward conormals are opposite and their contributions cancel. Thus crossing any arrangement vertex along $H$ changes $J_f$ by $0$ or $\pm2$, even when several circles concur. Consequently successive arc values of $J_H$ differ by an even integer of absolute value at most $4$.

Since $s(-u)=s(u)$, we have $J_H(-u)=-J_H(u)$. If the two sizes differ by $D>0$, every jump is $0,\pm D$. Some jump is nonzero because chamber adjacency is connected. On that circle, its value must change somewhere before the antipode. Any nonzero change is one of $\pm D,\pm2D$ and must be even with magnitude at most $4$. This proves $D\in\{1,2,4\}$.

# An explicit gap-four prismatoid

Put $\delta=1/10$, $n_j=(\cos(j\pi/3),\sin(j\pi/3))$ for $0\le j<6$, and $$T=\{x\in\mathbb R^2:n_j\cdot x\le 1+\delta(-1)^j\ \forall j\}.$$ All six inequalities define edges. On the $j$th supporting line, write $x=(1+\delta(-1)^j)n_j+r t_j$ with unit tangent $t_j$. The neighboring constraints give $|r|\le(1-3\delta(-1)^j)/\sqrt3$; the remaining constraints are strict on this segment. In particular $T$ and $-T$ have identical normal fans.

Define $P=\operatorname{conv}((T,1)\cup(-T,-1))$. Its horizontal slice at height $z$ is the Minkowski combination $(1+z)T/2+(1-z)(-T)/2$. The common fan shows that the six lateral inequalities are $n_j\cdot x-\delta(-1)^jz\le1$; each defines a quadrilateral facet. Together with the two bases they define exactly the eight facets.

An admissible direction $u=(u_{xy},u_z)$ has $u_z\ne0$. Projecting along $u$ onto the horizontal plane preserves the side count of the orthogonal shadow. The resulting polygon is the hull of $T+a$ and $-T-a$, with $a=-u_{xy}/u_z$. At the six edge normals their support differences are $$q_j=2(\delta(-1)^j+a\cdot n_j)\ne0,\qquad q_{j+3}=-q_j .$$ The winning polygon contributes one edge at each $n_j$. In each intervening open angular sector the two polygons each expose a fixed vertex; their support difference is linear in the normal. The sector angle is $\pi/3$, so exactly one additional bridge edge occurs when the endpoint signs differ, and none otherwise. Hence the total is six plus the number of cyclic sign changes among the $q_j$.

There are an odd number of sign changes in the first three transitions (including the step to $q_3$), and the last three have the same number. This gives exactly $8$ or $12$ sides. The choice $a=0$ gives $12$, and a sufficiently large vector not perpendicular to any $n_j$ gives $8$.

# Unbounded families

Let $A$ be any full-dimensional three-polytope and $S$ a nonzero segment parallel to none of its edges. Set $B=A+S$. Every facet normal of $A$ persists in $B$ by support-face addition, so a $B$-admissible $u$ is $A$-admissible. It is not parallel to $S$: otherwise an exposed edge of the projected $A$ lifts to an edge of $A$ independent of $S$, whose Minkowski sum with $S$ is a facet of $B$ parallel to $u$.

Also, no edge of projected $A$ is parallel to projected $S$. Such an edge has a planar exposing normal orthogonal to projected $S$, and its lifted exposed edge plus $S$ would again be a facet of $B$ parallel to $u$. In the plane, adding a nonparallel segment to a polygon adds exactly two sides. Thus $$s_B(u)=s_A(u)+2 .$$ Every old admissible count holds on an open chamber, which cannot be covered by the finitely many new excluded circles, so the new range is exactly the old range shifted by $2$. Iteration gives unbounded families for gaps $1,2,4$. Starting respectively with the tetrahedron and rectangular pyramid gives every consecutive pair with smaller size at least three. We obtain, for instance, all pairs $(8+2j,12+2j)$ for $j\ge0$; we do not claim a classification of the smaller size for each nonconsecutive gap.

# A local characterization and recognition

Construct the chamber adjacency graph of the great-circle arrangement. Each open arc determines an edge between its two adjacent chambers and its signed jump is given by (2). Contract all zero-jump edges. Orient the remaining edges in the increasing-count direction, recording the magnitudes.

::: theorem
**Theorem 2**. *The polyhedron is biprojective if and only if the contracted graph has an edge, all recorded magnitudes agree, and at each vertex all incident edges are incoming or all are outgoing.*
:::

::: proof
*Proof.* Necessity follows from the two values. For sufficiency the contracted graph is connected, and zero contractions preserve the chamber count. Every source has all neighboring sinks exactly $D$ higher, and every sink has all neighboring sources exactly $D$ lower. Thus all sources have the same count and all sinks another, with both present. Computing (1) in one chamber recovers the actual pair. ◻
:::

There are $O(e)$ distinct circles. Enumerate pairwise intersections, group coincident vertices, sort the distinct intersection points cyclically per circle, and sort incident tangent directions at vertices to construct the embedded arrangement. This costs $O(e^2\log e)$ exact operations and $O(e^2)$ space, including concurrent intersections. There are $O(e^2)$ arcs and chambers. The initial jump sums over all circles cost $O(e)$ by the sum of face degrees. As one sweeps each circle, update them at the sorted edge-direction events, with each polyhedral edge giving only constantly many updates. The final zero-component contraction and source/sink checks are linear in the arrangement size. This gives the asserted recognition bound on the real-arithmetic model. No bit-complexity, near-linear-time, or complete combinatorial enumeration claim is made.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot generated the proof, checked the primary questions and related literature, and wrote this note.

# AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot review independently checked the exact source scope, silhouette and jump formulas, parallel and concurrent cases, gap-four prismatoid, Minkowski additions and graph recognition argument. No formal verification or human refereeing is claimed.
