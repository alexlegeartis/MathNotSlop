# Graphs in Acoptic Complexes of Prescribed Edge Valence

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

Every finite simple graph occurs as an induced subgraph of a straight-edged complex in three-space in which every edge belongs to exactly three triangles. The same holds with four in place of three. These constructions answer two questions of Grünbaum. A second construction gives connected vertex links and a connected face adjacency graph if convex polygonal faces are allowed.

## 1. A separate tetrahedron for each edge

An *acoptic $(1,2,q)$-complex* here is a finite geometric complex of planar polygons in $\mathbb{R}^3$, with exactly $q$ polygons incident to each edge. In our examples any two distinct faces are disjoint or meet in a common vertex or a whole common edge. The $1$-skeleton is the graph of vertices and edges.

Grünbaum [1, Problems 1 and 3] asks for such a complex containing a given $3$-connected graph when $q=3$, or a $4$-valent planar graph when $q=4$. The Bled formulation [2, Problem 441, Questions 1 and 3] also asks for a size bound for $q=3$, and considers arbitrary $4$-connected graphs for $q=4$.

**Theorem 1.** Every finite simple graph $G$ occurs as an induced subgraph of the $1$-skeleton of an acoptic simplicial $(1,2,q)$-complex for $q=3,4$. For $n$ vertices and $m$ edges, without isolated vertices, the constructions use $n+3m$ and $n+6m$ vertices, respectively.


*Proof.* Place the vertices at distinct points $(t,t^2,t^3)$. No three are collinear and no four coplanar, so two straight edges can meet only in a common endpoint.

For each edge $ab$, take a tetrahedron with vertices $a,b$ and two points $p+\varepsilon u,p+\varepsilon v$, where $p$ is the midpoint of $ab$ and $u,v$ are independent unit vectors perpendicular to $ab$. For sufficiently small $\varepsilon>0$, tetrahedra on disjoint edges are disjoint by positive distance. At a shared endpoint each tetrahedron lies in an arbitrarily narrow cone about the corresponding ray, so two such tetrahedra meet only in the endpoint.

Use a Schlegel diagram of the $4$-simplex for $q=3$ or the $4$-dimensional cross-polytope for $q=4$. Project through a tetrahedral facet and take the $2$-skeleton, including the boundary of the outer tetrahedron. This is an embedded straight simplicial complex in a tetrahedron: central projection from a point just beyond that facet takes the other facets to a face-to-face subdivision of it. Map the outer tetrahedron affinely onto the one chosen for $ab$. Grünbaum already uses Schlegel diagrams in [1]; here they are used separately on the edges rather than on the graph as a whole.

In a $4$-simplex each edge extends to a triangle by any of the three remaining vertices. In the cross-polytope with vertices $\pm e_i$, $1\le i\le4$, the endpoints use two different coordinate axes. Either sign on either unused axis completes a triangle. Thus the required valence holds within each tetrahedron. Since different copies share no edge, it holds in their union. The blocks have five and eight vertices, of which just the two endpoints belong to $G$. No extra edge joins old vertices. An isolated vertex can be included in a separate copy with no other old vertex. ∎

The same idea works for $q=1,2,5$ using a triangle, a tetrahedron boundary and the Schlegel diagram of the regular $600$-cell. The last has tetrahedral facets, $720$ edges and $1200$ triangles [3, §2]; edge transitivity gives $3\cdot1200/720=5$. Larger $q$ are impossible for nonempty finite geometric simplicial $2$-complexes in $\mathbb{R}^3$: the link of a vertex on a triangle is a simple $q$-regular graph embedded in a small sphere, and a simple planar graph has a vertex of degree at most five.

## 2. With connected links

Neither question requires the vertex links to be connected. The first construction usually has disconnected links at old vertices. To impose connectedness, we first construct a surface carrying the graph and then supply the missing faces along each of its edges.

**Theorem 2.** For $q=3,4$ one can instead use an acoptic $(1,2,q)$-complex of convex polygons with connected vertex links, in which any two polygons are connected by a chain of polygons sharing successive edges. The prescribed graph is still induced and the number of vertices is $O(n+m)$.


**Lemma 3.** A nonempty finite simple graph is an induced subgraph of a connected closed triangulated surface embedded in $\mathbb{R}^3$ with $O(n+m)$ triangles.


*Proof.* If necessary, add one new vertex adjacent to one vertex of each component to make the graph connected with at least one edge. Use the moment-curve drawing above. Its projection to the first two coordinates has distinct rays to the neighbors at every vertex.

Make narrow strips on both sides of every projected edge. More precisely, for the spatial edge $ab$ of projected length $L$, take at its ends the four auxiliary points

$$
 a+\frac{\epsilon}{L}(b-a)\pm \epsilon^2 w,\qquad
 b+\frac{\epsilon}{L}(a-b)\pm \epsilon^2 w,
$$

where $w$ is a horizontal unit vector perpendicular to the projected edge. For each sign use the trapezoid on $ab$ and the two corresponding points, with $0<2\epsilon<L$. In projection the strip at each endpoint is in the wedge of half-angle $\arctan\epsilon$ about the edge. Choose $\epsilon$ small enough for incident wedges to be disjoint except at their tip.

At each vertex fill every angular gap between consecutive strips by a fan of triangles from that vertex to the short sides' auxiliary endpoints. If necessary split the gap into at most three angles less than $\pi$ by inserting points at projected distance $\epsilon\sqrt{1+\epsilon^2}$ and at the height of the vertex. This includes the gap at a leaf. In projection the triangles at each vertex fill the gaps without overlap and meet the strips just along the prescribed sides. Strips on nonincident edges and fans away from their own vertices cannot introduce intersections for small $\epsilon$: they converge to the corresponding disjoint segments and points in space. Triangulate each trapezoid by one diagonal.

The result $S$ is a connected surface with nonempty boundary, locally a graph over the horizontal plane. Its small vertical thickening is embedded. Indeed, distinct points of $S$ projecting to the same point have a uniform positive separation; otherwise compactness gives a common limit, contradicting local injectivity. Thus $(x,t)\mapsto x+t e_3$ embeds $S\times[0,\eta]$ for sufficiently small $\eta>0$.

Use its boundary, triangulating the vertical parallelograms by diagonals. This joins two copies of $S$ along collars of all boundary components, giving a connected closed surface. Only $ab$ joins two old vertices in each strip, each gap triangle has only one old vertex, and no old vertex is on the boundary of $S$. Hence neither the original triangulation nor the doubling adds a chord between old vertices. There are two trapezoids per edge and at most three triangles per angular gap, proving the size bound. ∎

**Lemma 4.** Along a chosen edge of a finite embedded complex of convex polygons one can place a tetrahedron meeting the complex exactly in that edge. Such tetrahedra can be placed on all edges with no mutual contacts except common endpoints.


*Proof.* For the chosen edge use the midpoint construction of Theorem 1. In the transverse plane take the sector from $u$ to $v$ of angle less than $\pi$ in a gap between incident face directions. This separates the tetrahedron from the incident convex polygons off the edge. A face meeting only an endpoint has a closed cone of directions there missing the edge ray, so taking $\varepsilon$ small separates it there too. For disjoint faces use positive distance. The mutual separation is exactly as in Theorem 1.  ∎

*Proof of Theorem 2.* Each edge of the surface in Lemma 3 already has two incident triangles. In each tetrahedron of Lemma 4 we attach one of the following fixed complexes along its distinguished edge $ab$. The distinguished edge lies on the outer tetrahedron. All other edges in the attached complex already have valence $q$.

**Valence three.** First make an auxiliary block with one edge of valence two. Truncate one equatorial vertex of a triangular bipyramid by a small plane cut. In the resulting convex polyhedron the other two equatorial vertices $a,b$ are adjacent and have degree four; every other vertex has degree three. Keep its boundary and cone all its edges except $ab$ to an interior point. The radial edges have valence three, as do the old edges except $ab$. The link of the cone point is the old graph minus $ab$, hence connected. Each old link is a cycle with a new node joined to at least two cycle vertices.

The block fits inside any tetrahedron having $ab$ as an edge. Choose the third equatorial vertex in its interior and the apices just above and below the centroid of the equatorial triangle on its normal line. All vertices other than $a,b$ then lie strictly inside the tetrahedron, before and after truncation.

Now take one triangle $abp$ with $p$ inside the placement tetrahedron. Attach the auxiliary blocks along $ap$ and $bp$ using Lemma 4. Their two thin tetrahedra may be kept inside the original tetrahedron: their midpoints are interior, so the two added vertices of each may be taken interior. They meet only at $p$. Thus $ab$ receives one new triangle and every other edge in the attachment has valence three.

**Valence four.** Let $P$ be a convex realization of the graph of a cuboctahedron with a diagonal $ab$ inserted in one square. The new graph is planar and remains $3$-connected, so Steinitz's theorem applies. The degrees of $a,b$ are five and all other degrees are four.

Take the four-dimensional bipyramid over $P$ with apices $s,t$. Its $2$-faces are the old faces of $P$ and the triangles obtained by coning every old edge to each apex. Delete $sab$ and $tab$. Each old edge originally had valence four and now only $ab$ drops to two. Each apex edge to $x$ originally had valence $\deg_P x$ and now has valence four. Apex links are the graph of $P$ minus $ab$. In a base link, the old cycle remains, and each apex node is still joined to at least four cycle vertices.

Use the Schlegel diagram through a tetrahedral facet over one of the two triangles incident to $ab$ in $P$, then remove the indicated triangles. This puts the block in the desired tetrahedron with $ab$ on its boundary.

In either case gluing along a shared edge unites the two links at each endpoint along one link vertex. Thus all links remain connected. In a connected complex this makes the face adjacency graph connected, by walking through each vertex star along its link. Each block adds only a bounded number of vertices and introduces no edges between old vertices. This proves the result. ∎

## AI Usage

OpenAI Dot developed the constructions and drafted the proof. Alexey Kravatskiy directs the OpenSmallProblems project and curates its results.

## References

[1] B. Grünbaum, [(1-2-3)-complexes](https://faculty.washington.edu/moishe/branko/BG250.%281-2-3%29-complexes.pdf#page=6), *Geombinatorics* 13 (2003), no. 2, 65–72, Problems 1 and 3.

[2] B. Grünbaum, Problem 441, in B. Mohar, R. J. Nowakowski and D. B. West, [Research problems from the 5th Slovenian Conference (Bled, 2003)](https://doi.org/10.1016/j.disc.2006.07.013), *Discrete Mathematics* 307 (2007), 650–658, p. 652, Questions 1 and 3.

[3] J. Allen and P. Sutcliffe, [ADHM Polytopes](https://arxiv.org/abs/1302.4664), §2.

