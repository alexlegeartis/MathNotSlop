# Question and scope

Shermer’s *Visibility Product Characterization*, recorded at CCCG 2002 (Demaine and O’Rourke 2002, 2), asks to characterize the set of mutually visible point pairs in a polygon, construct it algorithmically, and identify uses. Take $P$ to be the closed region of a simple polygon and put $$V(P)=\{(p,q)\in P^2:[p,q]\subseteq P\}.$$ We include boundary segments and pairs touching reflex vertices. Exact integration of the volume of $V(P)$, the visibility probability after normalization, is prior work (Buchin et al. 2019); the issue here is the full set rather than just its four-dimensional volume.



**Theorem 1**. *For an $n$-vertex polygon, $V(P)$ is a union of its diagonal and $O(n^3)$ semialgebraic pieces that can be constructed in $O(n^3\log n)$ real-arithmetic operations and comparisons. Each off-diagonal piece is semialgebraically homeomorphic to $C\times\{(s,t):0\le s<t\le1\}$, for a relatively open cell $C$ in a line-parameter arrangement. The set $V(P)$ strongly deformation retracts onto its diagonal.*

*Let $p\ne q$ be interior points forming a visible pair. Along $[p,q]$, list the outward sides at isolated boundary contacts and at the endpoints of each maximal collinear boundary run. If the list has at most one sign change, $V(P)$ is locally a four-manifold, with boundary at the tested pair exactly when there is a contact. If it has at least two sign changes, $V(P)$ is locally a two-manifold at the pair and no four-dimensional piece approaches it. Both local dimensions occur.*



# Pieces over lines

A distinct pair has a unique joining line. Use the chart $y=mx+h$ with $|m|\le1$ when $|q_y-p_y|\le|q_x-p_x|$, and otherwise the chart $x=my+h$ with $|m|<1$. We describe the first chart, using the $x$-coordinates to order the two points; the second is its transpose.

Triangulate the polygon into $O(n)$ closed triangles with the original vertices, retaining any collinear boundary subdivisions. In the $(m,h)$-plane draw the incidence line $h=v_y-mv_x$ for each vertex $v$, the vertical line at each nonvertical triangulation-edge slope, and the chart bounds. Clip also to rational or real bounds on $h$ containing every line in this chart that meets $P$; for instance $|h|\le 1+\max_v(|v_y|+|v_x|)$ suffices. Partition the chart into the relatively open cells $C$ of this arrangement, including cells of dimension zero and one.

Throughout a cell, an edge either misses the line, meets it at an incident vertex or at a unique interior point, or lies on it. The signs of the endpoint incidence equations determine the case. Interior edge hits have rational coordinate formulas; when the line coincides with an edge, record both endpoints. The order of distinct hits cannot change in a cell: an equality of hits on distinct geometric edges can occur only at a shared vertex, accounted for by the incidence lines. If two triangles share an edge, use the same edge label. Consequently each triangle cuts out an empty set, a singleton or a closed interval with fixed endpoint formulas throughout $C$. Sorting and merging these closed intervals gives the components $[A_j(m,h),B_j(m,h)]$ of the whole section, in fixed order, with fixed endpoint formulas. Coincident endpoint hits are merged and isolated point components are retained.

Two distinct points on the line are visible precisely when their $x$-coordinates belong to the same component. For each component with $A_j<B_j$, send $$(m,h,s,t)\longmapsto\big((a,ma+h),(b,mb+h)\big),\qquad
 (a,b)=A_j(1,1)+(B_j-A_j)(s,t).$$ The inverse recovers the line and the two normalized endpoint coordinates, so this is the stated semialgebraic homeomorphism. Add the reversed pair as a separate piece, and include the diagonal. The two charts with the indicated weak and strict inequalities do not overlap.

There are $O(n^2)$ cells of all dimensions. The usual pairwise intersection and ordering construction builds their line arrangement; each cell needs only one relative-interior sample line. Intersect its line with the triangles, sort and merge, and keep the labels of the interval extrema for that cell. This costs $O(n\log n)$ per cell; each piece stores its cell reference and two endpoint formulas. This proves the bounds, without any bit-complexity or optimality assertion. Finally, $(p,q)\mapsto(p,(1-u)q+up)$ for $0\le u\le1$ gives the strong deformation retraction.

# Local form at distinct interior endpoints

Use coordinates in which the tested segment lies on $y=0$ and $x(p)<x(q)$. Its boundary contacts are finitely many isolated vertices or maximal closed runs on the line, strictly between the endpoints. A run has only one outward side. Write $x_i$ for each isolated contact and each run endpoint, in increasing order, and $\sigma_i\in\{1,-1\}$ for its outward side. For sufficiently nearby pairs, whose line is $y=h+mx$, the exact visibility test is $$\sigma_i(h+mx_i)\le0 \quad\text{for every } i.          \tag{1}$$

Indeed, outside neighborhoods of the contacts the compact remainder of the original segment is in the interior. At an isolated contact, take local coordinates $(u,v)$ with $v$ outward. The exterior wedge lies strictly to that side away from its apex, so $v\ge c|u|$ on it for some $c>0$. For small enough slope a line with weak inward offset misses the exterior. If its offset is outward, the line intersects any fixed ray in the interior of the exterior wedge at small positive distance, proving necessity even if the vertical ray is not in the wedge. At a run endpoint, one exterior wedge ray is the run itself. Necessity follows from the same interior-ray test. On the side toward the run, the line is weakly inward throughout the run if both endpoint inequalities hold, by linearity; on the other side, the part of the exterior wedge there either is empty or again satisfies $v\ge c|u|$. In the interior of a run the exterior is a half-plane. These tests on finitely many neighborhoods prove (1), including equality. The moved endpoints remain separately in small interior neighborhoods and hence do not remove the contact tests.

Thus in line and endpoint coordinates the local set is an open rectangle in the two endpoint coordinates times the cone (1) near its origin. If signs change at most once, an affine function can satisfy all nonempty constraints strictly: take a constant for one side only, or put its root between the two sign blocks and choose its slope. The cone is then two-dimensional, the whole plane without contacts and a proper half-plane or wedge otherwise. In the latter cases it is locally homeomorphic to a half-plane at its origin. If there are at least two changes, take three increasing $x_i$ with alternating signs. The middle affine value is a strict convex combination of the outer ones, and (1) now forces all three to vanish. Thus $h=m=0$, giving the open two-dimensional local rectangle.

For an example of the latter case, use the rectangle $[0,8]\times[-2,2]$ with two triangular bottom notches with base intervals $[3/2,5/2]$ and $[11/2,13/2]$ and tips $(2,0),(6,0)$, and one top notch with base interval $[7/2,9/2]$ and tip $(4,0)$. The original outer boundary runs around all three indentations; keep the sides and tips. The pair $(1,0),(7,0)$ has alternating outward sides, so neglecting multiply incident lines would lose an entire local piece. An ordinary interior disk supplies four-dimensional cases.

# Utility and prior work

The pieces give a finite description even of thin visibility configurations, which are invisible to all four-dimensional aggregate integrals. They also parameterize such integrals: for increasing coordinates in the first chart the Jacobian of $(m,h,a,b)\mapsto(a,ma+h,b,mb+h)$ has absolute value $b-a$, so an interval of horizontal extent $L$ contributes $L^3/6$ before line integration and the reversal factor. For example this gives the Beer index by summing both charts, integrating, and dividing by $|P|^2$. Buchin, Kostitsyna, Löffler and Silveira already use the line-coordinate Jacobian and compute the Beer index in $O(n^2)$ operations (Buchin et al. 2019, Eq. (10) and Cor. 1); no new claim is made for that integral or its running time. The visibility-complex tradition (Pocchiola and Vegter 1993) is an antecedent for organizing maximal free segments. The endpoint-pair decomposition and local statement here apply to the whole closed product and do not assert a local classification when one of the tested endpoints lies on the boundary.

# AI Usage

OpenAI Dot derived the line-cell construction and the exact local contact-cone test, designed the three-notch realization, and checked relevant prior work on planar visibility and the Beer index.

# AI Reviewers

A separate OpenAI review independently checked the all-cell interval construction and operation count, the local inward-inequality test and dimension dichotomy, and the three-notch example. No formal verification is claimed.





Buchin, Kevin, Irina Kostitsyna, Maarten Löffler, and Rodrigo I. Silveira. 2019. “Region-Based Approximation of Probability Distributions (for Visibility Between Imprecise Points Among Obstacles).” *Algorithmica* 81 (7): 2682–2715. <https://doi.org/10.1007/s00453-019-00551-2>.





Demaine, Erik D., and Joseph O’Rourke. 2002. “Open Problems from CCCG 2002.” <https://www.science.smith.edu/~jorourke/Papers/open.CCCG02.pdf>.





Pocchiola, Michel, and Gert Vegter. 1993. “The Visibility Complex.” In *Proceedings of the Ninth Annual Symposium on Computational Geometry*, 328–37. <https://pure.rug.nl/ws/portalfiles/portal/3310504/1993ProcSCGPocchiola.pdf>.




