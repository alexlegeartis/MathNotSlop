> What is the exact minimum facet count of a nondegenerate Minkowski sum of two convex three-dimensional polytopes with prescribed facet counts? *Paraphrase of Fogel (Fogel 2005, slide 24), in his Winter 2005 research proposal presentation, under the item on exact complexity. It asks for the lower bound without degeneracies separately from the maximum-complexity question.*

#### Theorem.

For each $m,n\ge4$, the minimum is $m+n+4$. Rational pairs attain it.

# Crossings and facets

Translate each input so that it contains $0$ in its interior. The graph of its spherical normal fan has one vertex per facet normal, and one minor great-circle arc per edge-normal cone. It is the radial projection of the graph of the polar polytope. Its open cells are the interiors of the vertex-normal cones on the sphere. Here *relative general position* means no fan vertex lies on the other’s graph and all cross-fan intersections are transverse crossings of edge interiors. This agrees in dimension three with exact dimension addition in every facet decomposition (Fukuda and Weibel 2007): a facet normal on the other graph gives a nonexact facet-plus-edge or facet-plus-facet decomposition; overlapping minor edge arcs would likewise put an endpoint on the other graph.

Support faces satisfy $F_{P+Q}(u)=F_P(u)+F_Q(u)$. At an input fan vertex the sum facet is a translate of the input facet. At a crossing it is the sum of two nonparallel edges, hence a parallelogram. Elsewhere the support face has dimension at most one. Thus, writing $c$ for the crossing count, the facet count is exactly $m+n+c$.

# Four crossings are necessary

Call a cell of the $P$-fan occupied if it contains a $Q$-fan vertex. At least two cells are occupied: a single pointed vertex-normal cone cannot contain all vertices of the polar $Q^\circ$, which has $0$ in its interior. Each occupied cell has at least three boundary crossings. Indeed, its $Q$-vertices give a nontrivial cut in the graph of $Q^\circ$, which is $3$-edge-connected by Balinski’s theorem (Balinski 1961). Each cut edge crosses the cell boundary. A crossing is counted at most twice, once for each incident cell, so $c\ge3$.

Suppose $c=3$. Exactly two cells are occupied and every crossing borders both. Their common side lies in a plane $H$ through $0$, and its cone is pointed. Every vertex of $Q^\circ$ is on the strict side of $H$ corresponding to its cell. Each vertex of the central section $Q^\circ\cap H$ is an intersection with a polar edge joining opposite sides: there is no original vertex on $H$, and an intersection in the relative interior of a higher-dimensional face cannot be extreme in the section. The radial arc of each such edge crosses the $P$-fan on the common side, and the edge has just one intersection with $H$. Thus every section vertex lies in the pointed common-side cone. This is impossible because $Q^\circ\cap H$ contains a relative neighborhood of $0$. So $c\ge4$.

# A rational pair of tetrahedra

Take $P=\operatorname{conv}(0,e_1,e_2,e_3)$. On a direction $(u,v,w)$, label its cells $0,1,2,3$ according to which of $u,0,v,w$ is largest. Take $Q$ to be the polar of the tetrahedron with vertices $$A_1=(100,10,16),\quad A_2=(100,30,6),\quad
 A_3=(100,80,39),\quad B=(-300,-120,-61).$$ Their sum is zero and $\det(A_1,A_2,A_3)=116000\ne0$, so this is a tetrahedron with $0$ in its interior. All three $A$-rays lie in cell $0$ and their mutual arcs stay there. The $B$-ray lies in cell $1$.

Along the segment from $A_i$ to $B$, $u=0$ at parameter $s=1/4$. For $i=1,2$, the scores $v,w$ are both strictly negative there. By linearity both are below $u$ before that parameter and below zero afterwards, so each arc goes directly $0\to1$. On the third segment $w=v/2-1$, always below $\max(0,v)$. Here $u=100-400s$ and $v=80-200s$. The tie $u=v>0$ occurs at $s=1/10$, and $v=0>u$ at $s=2/5$: this arc goes $0\to2\to1$. The four transitions have strict two-score ties with nonzero slopes, hence are transverse. These exhaust the pairwise arcs and give exactly four crossings.

# Adding any number of facets

For this tetrahedral pair each fan has exactly two occupied cells: at least two by positive spanning, and at most two because each requires three incidences and there are eight incidences altogether. At most two incidences are available to unoccupied cells. An unoccupied cell whose interior meets the other fan graph needs two incidences, since an arc meeting it must enter and leave. Since there are two unoccupied cells, at least one of their interiors misses the other graph. Its closure also misses that graph: hits at boundary vertices are excluded by general position, and a transverse hit on a boundary edge would enter its interior.

Choose such a closed cell $C$ of the $P$-fan and $D$ of the $Q$-fan. They are disjoint. Indeed, $C$ is wholly in the interior of one $Q$ cell, and this cannot be $D$: the boundary of $C$ consists of $P$-fan arcs, whereas $D$ misses the $P$-fan graph.

Truncate the $P$-vertex corresponding to $C$ by a plane with normal in the interior of its cone, sufficiently close to that vertex. This preserves the old facets and adds one. In the fan it adds the new normal ray and arcs to the old facet rays within $C$, leaving the graph outside $C$ unchanged. This is seen by following the new facet’s edges, one in each formerly incident facet. The new vertex cones are inside the old one; hence repeat within $C$ as needed. Similarly truncate within $D$ for $Q$. Every new arc stays away from the other fan, since $C,D$ are disjoint and each avoids the original opposite graph. Thus the four crossings and relative general position persist while the facet counts are raised independently to $m,n$. All truncating data can be chosen rational in the permitted open regions. $\square$

# Related Work

Fogel, Halperin and Weibel (Fogel, Halperin, and Weibel 2009) determined the exact *maximum*, $4mn-9m-9n+26$, for two three-dimensional summands. Their attained lower bound for the maximum is a different extremum. The normal-fan formulation and the exact-decomposition convention are standard (Fukuda and Weibel 2007). We make no claim for degenerate minimum counts or for the inverse problem also listed on the 2005 slide.

# AI Usage

OpenAI Dot developed the polar-section obstruction, the rational tetrahedral seed and the independent truncation construction. The proof uses no computer calculation.

# AI Reviewers

An independent OpenAI reviewer checked the original source and the two fan counts, including the polar-section contradiction, all seed intersections, and preservation under truncation.





Balinski, Michel L. 1961. “On the Graph Structure of Convex Polyhedra in $n$-Space.” *Pacific Journal of Mathematics* 11: 431–34. <https://doi.org/10.2140/pjm.1961.11.431>.





Fogel, Efi. 2005. “An Integrated Framework for Exact and Efficient Collision Detection of Convex Polyhedra.” Research proposal presentation, Tel Aviv University. <https://www.cs.tau.ac.il/~efif/presentations/res_prop.pdf#page=24>.





Fogel, Efi, Dan Halperin, and Christophe Weibel. 2009. “On the Exact Maximum Complexity of Minkowski Sums of Polytopes.” *Discrete & Computational Geometry* 42: 654–69. <https://doi.org/10.1007/s00454-009-9159-1>.





Fukuda, Komei, and Christophe Weibel. 2007. “$f$-Vectors of Minkowski Additions of Convex Polytopes.” *Discrete & Computational Geometry* 37: 503–16. <https://doi.org/10.1007/s00454-007-1310-2>.




