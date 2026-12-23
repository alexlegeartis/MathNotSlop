# Original question

Eddie Grove asked for a function $t(n)$ such that every convex $n$-gon admits a vertex-only triangulation with at least $t(n)$ different triangle areas:

> “I want a function $t(n)$ as large as possible (linear would be ideal).” *Grove, [*Special Triangulations of Convex Polygons*, March 6, 1990](https://www-dev.ics.uci.edu/~eppstein/junkyard/tri-diff-areas.html)*

Here the $n$ vertices are the extreme points of the polygon. We answer the linear-order question, not the exact finite optimum or Grove’s separate question about three forced equal areas.



**Theorem 1**. *Let $t_*(n)$ be the largest integer such that every convex $n$-gon has a vertex-only triangulation with that many distinct triangle areas. For $n\ge4$, $$\left\lceil\frac{n-2}{3}\right\rceil
 \le t_*(n) \le
 \left\lfloor\frac{3n-7}{4}\right\rfloor.$$ The lower bound holds already for a fan from one vertex. For $n=3$ one has $t_*(3)=1$.*



# Average the collisions over all fans

List the vertices $v_i$ counterclockwise, with cyclic indices, and set $e_i=v_{i+1}-v_i$. For any apex $v$, the signed area of the triangle based on edge $i$ is $$A_i(v)=\tfrac12\det(e_i,v-v_i).$$ At a vertex $v_k$, these values are the $n-2$ positive areas in its fan and two zeros for the incident edges. Directed boundary edges have distinct directions: the exterior angles are strictly positive and the total turn is $2\pi$. For $i\ne j$, the equality $A_i(v)=A_j(v)$ therefore describes an affine line, not the entire plane. A line contains at most two vertices, since each is extreme. If the two edges are adjacent, their common vertex lies on the equality line but yields two zero areas, so there is at most one valid apex for that pair.

There are $n$ adjacent pairs of edges. Summing the equal-positive-area pairs over all $n$ fans gives at most $2\binom n2-n=n(n-2)$ pairs. Some fan therefore has at most $m=n-2$ such pairs. If its area multiplicities are $m_1,\dots,m_s$, then $$\sum_{j=1}^s m_j=m,\qquad
 \sum_{j=1}^s m_j^2
 =m+2\sum_{j=1}^s \binom{m_j}{2}\le3m.$$ Cauchy–Schwarz gives $m^2\le s\sum_j m_j^2$, so $s\ge m/3$, as desired.

# A regular-polygon upper bound

Triangulate a regular $n$-gon, with $n\ge4$. Let $e$ be the number of ear triangles, which have two boundary sides, and $b$ the number of triangles with no boundary side. The triangle-adjacency dual tree has degrees one, two, and three according as a triangle has two, one, or zero boundary sides. Thus $b=e-2$, and there are $n-2e$ triangles with exactly one boundary edge. All ears share one area.

The circular gaps of a triangle with one boundary edge are $1,a,b'$, where $a,b'\ge2$ and $a+b'=n-1$. Triangles with the same unordered gaps are congruent by rotations and reflections. There are $k=\lfloor(n-3)/2\rfloor$ possible unordered pairs $\{a,b'\}$. The number of distinct areas in the triangulation is at most $$1+(e-2)+\min(n-2e,k)
 =\min(n-e-1,e+k-1)
 \le \left\lfloor\frac{n+k}{2}\right\rfloor-1
 =\left\lfloor\frac{3n-7}{4}\right\rfloor.$$ This bound need not be attained.

# Related Work

Grove’s posting (Grove 1990) is preserved in Eppstein’s Geometry Junkyard. Distinct-area results for triangles chosen from a point set, such as Pinchasi’s theorem (Pinchasi 2008), need not put those triangles in a common triangulation. We did not find an earlier proof of the linear-order triangulation bound in targeted searches; this is not an absolute priority claim.

# AI Usage

OpenAI Dot derived the affine collision-line count for all fans and the upper bound from the dual tree of a regular-polygon triangulation.

# AI Reviewers

An independent OpenAI reviewer checked the source scope, collision counting, the area-multiplicity bound, and the regular-polygon calculation. No formal verification is claimed.





Grove, Eddie. 1990. “Special Triangulations of Convex Polygons.” sci.math posting, March 6, 1990; archived by David Eppstein in The Geometry Junkyard. <https://www-dev.ics.uci.edu/~eppstein/junkyard/tri-diff-areas.html>.





Pinchasi, Rom. 2008. “The Minimum Number of Distinct Areas of Triangles Determined by a Set of $n$ Points in the Plane.” *SIAM Journal on Discrete Mathematics* 22 (2): 828–31. <https://doi.org/10.1137/07068299X>.




