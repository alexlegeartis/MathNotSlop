# The question

Uehara specifies a polygon $P$ and a polyhedron $Q$ with the same surface area and asks to “determine whether $Q$ can be folded from $P$ or not” (Uehara 2020, Open Problem 4.1.1, p. 59). A folding here is static: a continuous, surjective, piecewise Euclidean-isometric map from the simple polygonal disk $P$ onto the polyhedral surface $Q$, with no positive-area multiple coverage. Boundary points may be identified. The same no-gap, no-overlap convention is explicit in the subsequent work (Kamata et al. 2023; Kamata 2023). There is no prescribed crease pattern and no requirement of a continuous rigid folding motion.

Triangulate the finite embedded polyhedral surface $Q$, and fix a triangulation of $P$ with no added vertices. The target triangulation does not change the intrinsic metric. In an existing folding we can initially refine along the inverse images of target triangle edges so that every source triangle maps into a single target triangle. This first refinement is finite, since one may intersect each rigid image with the fixed target mesh and pull back the resulting polygonal pieces. We do not assume a bound on its size.



**Theorem 1**. *Let $h>0$ be the smallest altitude and $s>0$ the smallest sine of a corner angle among the target triangles. Let $D$ be the largest diameter among the fixed source triangles, and let $n$ be the number of source corners. Choose integers $$m>6D/h,\qquad k=2+\lceil 8/s\rceil.$$ If $P$ folds onto $Q$, there is a certificate with at most $3k(n-2)m^2$ paired source and target triangles, each pair related by an isometry. Existence of such a certificate is a finite semialgebraic test.*



# A small source triangle lies in one target star

For each target mesh vertex $v$, let $\lambda_v$ be its continuous piecewise affine barycentric coordinate, zero on triangles not incident to $v$. Its gradient norm on every triangle is at most $1/h$. For any source segment contained in $P$, the slope of $\lambda_v\circ f$ in absolute value is at most $1/h$ on each of its finitely many affine pieces, hence on the entire segment in the Lipschitz sense.

Subdivide each fixed source triangle by the parallel barycentric $m$-mesh, into $m^2$ triangles of diameter at most $D/m$. In any one resulting closed triangle $T$, choose $x_0\in T$, and take a vertex $v$ with $\lambda_v(f(x_0))\ge 1/3$. For all $x\in T$, the segment from $x_0$ to $x$ gives $$\lambda_v(f(x))\ge 1/3-|x-x_0|/h>1/6.$$ Thus $f(T)$ lies in the single open vertex star $U_v=\{\lambda_v>0\}$. The punctured star consists of cyclically glued radial sectors, in polar coordinates with angle taken modulo the total angle $\Theta_v$ around $v$. The radius is bounded above by the opposite side of the triangle in each sector. In the angular cover, where the angle is real, the map $(r,\theta)\mapsto r(\cos\theta,\sin\theta)$ is a local isometry.

# A bound on the local refinement

At a source interior point mapped to a metrically regular target point, use a small Euclidean chart in the target. Two adjacent source pieces have chart maps agreeing on their shared segment. If the Euclidean motions were distinct, they would differ by reflection across the segment, and their images would overlap on an open set. Thus the chart maps agree throughout a small source disk.

If a source interior point maps to $v$, use a small source disk centered at that point and the cone about $v$. The disk is divided by rays of the finite refinement at its center. In angular coordinates its sectors give a continuous map from the source circle of angles to the target circle of circumference $\Theta_v$, with slopes $+1$ or $-1$. A change of sign would overlap two open radial sectors. Therefore the map winds with constant sign; it winds exactly once, since otherwise open radial sectors would again be covered more than once. Its domain circumference is $2\pi$, so $\Theta_v=2\pi$. In this case the whole star has a single injective planar development.

Suppose first that $f(T^\circ)$ avoids $v$. It lifts to the angular cover because $T^\circ$ is simply connected. Composing with development gives a single Euclidean motion on $T^\circ$: this holds locally by the nonoverlap argument, and the local motions agree on open intersections. The developed open triangle does not contain the origin and is contained in an open half-plane bounded by a line through the origin. Its continuous real argument therefore ranges over an interval of length at most $\pi$. Consecutive lifted sectors have widths at least $s$, since a triangle corner angle is at least its sine. At most $2+\lceil\pi/s\rceil$ sectors can meet that interval in positive length. This includes cases in which the origin is on the developed boundary or a developed side lies along a radial edge.

If $f(T^\circ)$ contains $v$, we have already seen that $\Theta_v=2\pi$. The planar development of the whole star composed with $f$ is again a single Euclidean motion on $T^\circ$, including at the apex. There are at most $2\pi/s$ sectors. In both cases the number is at most $k$. Each sector is a wedge of angle less than $\pi$. Its closed intersection with the developed triangle is a convex polygon with at most five sides, and its positive-area part can be triangulated with at most three triangles. Pull the pieces back to $T$. The map on each piece agrees with a rigid placement into a target triangle, also on the boundary by continuity. The closures of the positive-area pieces cover $T$, so grazing a sector creates no extra piece. Summing gives $3k(n-2)m^2$.

# The finite test

For each possible number of pieces up to the bound and each tuple of target triangle labels, introduce the three planar source vertices and three target vertices of each piece. Target vertices are given by barycentric coordinates in the labelled target triangle. One may also assign each piece a label in the fixed source mesh. Impose these conditions:

1.  All triangles are nondegenerate, contained in the indicated regions, and have matching corresponding squared side lengths.

2.  The source triangles cover $P$ with pairwise disjoint interiors; the target triangles cover $Q$ with pairwise disjoint relative interiors.

3.  If a point belongs to two closed source triangles, its two barycentric affine images on $Q$ agree.

All conditions are polynomial predicates with finitely many real quantifiers. For instance, for the last, universally quantify two points of the closed coefficient simplex, and require equality of their source interpolations to imply equality of the target interpolations. Membership in a triangle is itself expressed by nonnegative barycentric coordinates. Thus this condition handles subsegments and partial edge contacts, not just edge-to-edge triangulations.

A true formula gives a continuous isometric-on-pieces map with the required exact coverage and no positive-area overlap. All multiple identifications are on the boundary of $P$: any source interior point has a Euclidean chart of its image by the apex argument, and a distinct preimage would map a small positive-area piece into that chart neighborhood, contradicting nonoverlap. Conversely the construction above gives a formula witness for every folding. Real quantifier elimination decides the formulas and can recover a witness with algebraic coordinates when the input is algebraic. More generally the finite criterion works with exact real parameters and effective polynomial sign tests. It does not give a computational efficiency guarantee.

# Related Work

The box algorithm (Mizunashi, Horiyama, and Uehara 2020) and the stamping algorithms (Kamata et al. 2023; Kamata 2023) give exact, faster results on special target classes. In particular Kamata’s thesis treats commensurate convex targets and tetramonohedra; its Lemma 10 bounds how often a boundary edge of the source can roll across target faces in that commensurate setting. Here the star argument bounds a two-dimensional source piece without angle or length commensurability and allows either sign of curvature. The Alexandrov algorithm of Kane, Price and Demaine (Kane, Price, and Demaine 2009) approximates an embedding from a *supplied* metric; the metric gluing is not specified in the problem here. Results on common unfoldings of two solids (Demaine and Kamata 2026) leave the planar polygon unspecified. Neither that problem nor the adjacent Open Problem 4.1.2 is answered by our test.

# AI Usage

OpenAI Dot developed the small-mesh bound, angular development argument and finite decision test, checked the primary and related sources, and drafted the note.

# AI Reviewers

An independent OpenAI reviewer checked the star localization, local nonoverlap and orientation arguments, the angular lift and piece count, and the exact folding feasibility conditions.





Demaine, Erik D., and Tonan Kamata. 2026. “Almost All Pairs of Convex Polyhedra Have No Common Unfolding.” <https://arxiv.org/abs/2612.05415>.





Kamata, Tonan. 2023. “Research on Folding and Unfolding Between Polygons and Polyhedra.” PhD thesis, Japan Advanced Institute of Science; Technology. <https://hdl.handle.net/10119/18417>.





Kamata, Tonan, Akira Kadoguchi, Takashi Horiyama, and Ryuhei Uehara. 2023. “Efficient Folding Algorithms for Convex Polyhedra.” *Discrete & Computational Geometry* 70: 1499–1522. <https://doi.org/10.1007/s00454-022-00415-7>.





Kane, Daniel, Gregory N. Price, and Erik D. Demaine. 2009. “A Pseudopolynomial Algorithm for Alexandrov’s Theorem.” In *Algorithms and Data Structures (WADS 2009)*, 5664:435–46. Lecture Notes in Computer Science. Springer. <https://erikdemaine.org/papers/Alexandrov_WADS2009/>.





Mizunashi, Koichi, Takashi Horiyama, and Ryuhei Uehara. 2020. “Efficient Algorithm for Box Folding.” *Journal of Graph Algorithms and Applications* 24 (2): 89–103. <https://doi.org/10.7155/jgaa.00520>.





Uehara, Ryuhei. 2020. “Common Nets of (Regular) Polyhedra.” In *Introduction to Computational Origami: The World of New Computational Geometry*, 59–76. Springer Nature Singapore. <https://doi.org/10.1007/978-981-15-4470-5_4>.




