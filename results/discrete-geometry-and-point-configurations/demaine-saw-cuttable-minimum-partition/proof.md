# The question

Demaine, Demaine and Kaplan  show that a simple polygon can be cut out with a sufficiently small circular saw precisely when it has no two adjacent reflex vertices. Their Conclusion, Question 6, asks:

> How can a polygon be partitioned into the fewest subpolygons each of which is cuttable by a circular saw? [Demaine–Demaine–Kaplan, author manuscript p. 13, Question 6](https://erikdemaine.org/papers/CircularSawCGTA/).

The next sentence asks a different question about simultaneous cutting. Here we permit polygonal seams and Steiner vertices in a geometric partition into simple polygonal disks; no simultaneous cutting sequence is asserted. Redundant collinear vertices are suppressed.

<div class="theorem">

Let $r_1,\ldots,r_s$ be lengths of the maximal runs of consecutive reflex vertices on the cyclic boundary of a simple polygon $P$. The least number of individually saw-cuttable subpolygons in a partition is $$1+\left\lceil\frac12\sum_{j=1}^s\left\lfloor r_j/2\right\rfloor\right\rceil.$$ The optimal count is computable by one boundary scan.

</div>

# Lower bound

Call an original geometric edge bad if both endpoints are reflex. The graph of bad edges consists of disjoint paths on the runs of reflex vertices, so its minimum vertex cover has size $C=\sum_j\lfloor r_j/2\rfloor$. There is at least one convex vertex by the total turning angle. Take any partition into $k$ simple polygonal disks and overlay all piece boundaries as a planar straight-line graph, subdividing at contacts and junctions. Let $m$ be the number of distinct outer-boundary vertices incident to an internal edge. Every original bad edge must contain such a contact: otherwise its entire length belongs to one piece, and the local wedges at both endpoints remain reflex (a change would require an internal subdivision edge). A contact in the relative interior hits only one bad edge, while a contact at an original vertex may hit two. Assign each contact on a bad edge to an endpoint (the original vertex itself when applicable). This gives a vertex cover, so $C\le m$. Write $V_i,E_i$ for interior vertices and internal edges, and $c\ge1$ for graph components. The outer boundary has equal numbers of vertices and edges; the faces are exactly the $k$ pieces and the exterior. Euler gives $E_i-V_i=k-c\le k-1$. Each interior vertex has internal degree at least two (no spur of a simple piece boundary), and each boundary contact has internal degree at least one. Handshaking yields $2E_i\ge2V_i+m$. Therefore $$C\le m\le 2(k-1).$$

# Construction

Choose a minimum vertex cover of the bad-edge graph by alternating vertices in each reflex run. If its size is odd, add a distinct dummy contact inside any original edge. There are now $2p$ distinct contacts with $p=\lceil C/2\rceil$. At each selected reflex vertex prescribe a short inward segment near the angle bisector, which splits its interior angle into two angles strictly between zero and $\pi$. At a dummy contact do the same for the straight angle.

#### Disjoint routing.

Triangulate the polygon without interior Steiner vertices; if needed, split the boundary edge and its incident triangle at the dummy contact. A strictly convex reference polygon with the same cyclic vertex labels admits the same combinatorial triangulation. The piecewise affine map between corresponding triangles is a homeomorphism. Choose the prescribed inward directions away from the finitely many incident triangulation edges. Their preimages are short straight interior segments at the appropriate reference vertices. Pair consecutive contacts in their cyclic order. The straight reference chords for these disjoint pairs are disjoint compact sets, including possible boundary chords. For each pair join the inner tips of the two prescribed short segments by a straight segment; by convexity it lies in the interior. With sufficiently short endpoints these paths remain in disjoint neighborhoods of the respective chords, and generic directions or a tiny interior bend ensure simplicity. Mapping back gives disjoint simple polygonal arcs with the prescribed endpoint directions.

#### Alternating turns.

Suppress redundant collinear internal vertices. On every arc edge between consecutive internal turns of the same sign insert a vertex slightly displaced from its midpoint: to the left for two left turns and to the right for two right turns. The inserted turn has the opposite sign, by the planar cross product. The existing turns retain their signs for sufficiently small displacement. All modifications are away from the endpoints and can be jointly small enough to preserve disjointness and simplicity (nonincident compact edges have positive distance; incident edges are locally nonreversing). We have achieved alternating nonzero turns on each seam, while preserving the original prescribed endpoint directions. Every arc separates a polygonal disk into two disks. The $p$ disjoint arcs with distinct endpoints thus create exactly $p+1$ pieces. Each selected original vertex and dummy contact has two newly convex corners, and all bad edges were hit by the cover. Along an internal arc every turn is reflex on one side precisely when convex on the other, so alternating turns preclude consecutive reflex vertices on either side. Its endpoints are convex as well. Along original boundary segments no consecutive reflex vertices remain. The source characterization now proves each piece saw-cuttable. This attains the lower bound. If $C=0$, no seams are needed.

# Related Work

[Demaine–Demaine–Kaplan (2001), Theorem 1 and Conclusion](https://erikdemaine.org/papers/CircularSawCGTA/). [Dumitrescu–Hasan (2012)](https://adriandumitrescu.org/cutx2.pdf).

The no-adjacent-reflex characterization is the central theorem of Demaine et al. ; we use it directly. Dumitrescu and Hasan  improve cut-count approximation for an already prescribed cuttable target; that is distinct from minimizing the number of geometric subpolygons. Classical convex partitioning is stricter, as it resolves every reflex corner rather than covering only bad edges. Searches of the original question, saw-cuttable partition, vertex cover and consecutive reflex corners through December 2026 did not identify this exact count formula. The construction permits bent seams; it neither proves simultaneous production nor gives an optimal routing time or bit bound.

# AI Usage

OpenAI Dot developed the lower bound and seam construction, checked the literature and prepared this note.

# AI Reviewers

An independent OpenAI Dot review verified the original clause, Euler bound, routing and turn alternation. No formal proof or external referee is claimed.
