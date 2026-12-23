# The question

The question immediately following Theorem 25.1.4 on printed page 383 of (Demaine and O’Rourke 2007) asks whether an infinite number of the polyhedra resulting from perimeter-halving foldings of one convex polygon can be congruent. The earlier result proves an uncountable image, not finite fibres. This is not the numbered Problem 25.2.



**Theorem 1**. *Let $P$ be a fixed positive-area convex polygon. For any fixed convex polyhedral intrinsic metric $Q$, including a doubled convex polygon, only finitely many perimeter-halving folding phases of $P$ yield $Q$. In particular only finitely many yield any fixed Euclidean congruence class.*



# Proof

Delete redundant collinear vertices. Write $p(t)$ for positively oriented arclength along the boundary modulo its perimeter $L$. The folding identifies the two arcs between $x=p(t)$ and $y=p(t+L/2)$ according to arclength from $x$. With $m$ sides, at most $2m$ exceptional phases place either endpoint on a vertex. Otherwise both become distinct cone vertices of angle $\pi$: the two boundary rays at each point are identified. They cannot lie on the same side, since every side has length strictly less than $L/2$ by positive area and the triangle inequality. The open chord $xy$ is consequently interior to $P$. Its image is a geodesic arc, with length at most $\operatorname{diam}P$, endpoints at cone vertices, and no interior cone vertex. It need not be globally shortest.



**Lemma 1**. *For a fixed convex polyhedral surface $Q$ and finite $B$, there are only finitely many geodesic arcs of length at most $B$ between cone vertices with no interior cone vertex.*



*Proof.* Triangulate the faces with true cone vertices as triangulation vertices; for a doubled polygon triangulate both sheets. Arcs coinciding with triangulation edges are a finite list. Otherwise every edge crossing is transverse, because tangency at an edge interior forces a flat straight continuation along the edge to its endpoints.

Choose $r>0$ sufficiently small that the radius-$r$ disks of the vertices are disjoint metric cone disks meeting only incident radial edges. Split any arc into at most $\lceil4B/r\rceil+1$ pieces of length at most $r/4$. A piece starting within $r/2$ of a vertex remains inside its cone disk. If it ends at the tip, it is radial; otherwise develop its continuous lifted angle to a straight line segment avoiding the origin. The angle sweeps at most $\pi$. At a vertex of cone angle $\Theta>0$, each incident edge has angular lifts separated by $\Theta$. Thus the piece crosses at most $\deg(v)(\lceil\pi/\Theta\rceil+1)$ incident rays. A piece starting outside all radius-$r/2$ disks remains at distance at least $r/4$ from every vertex. The nonempty trimmed distinct edges outside the radius-$r/4$ disks are pairwise disjoint compact sets, with positive minimum distance $\sigma$ if at least two exist. Consecutive transverse crossings use distinct sides, since a straight segment in a triangle cannot enter and leave through the same side. Each such pair consumes at least $\sigma$ of length, so the number of crossings is bounded.

The sum of these finite bounds controls the total number of crossed edges on the arc. There are finitely many resulting words of actual edges and faces, with specified initial and terminal vertices. Developing the triangles of a given word into the plane sends the arc to the straight segment between its specified developed endpoints, so each word describes at most one arc. If the two sheets of a doubled polygon have edges with identical endpoints, they are still recorded as distinct edges. This proves the lemma. $\square$

Now fix $Q$. Isometries carry the marked chord to an arc of the lemma with $B=\operatorname{diam}P$. Its length therefore belongs to a finite set. Between successive exceptional phases, $x=x_0+ta$ and $y=y_0+tb$, with two distinct oriented unit edge tangents $a,b$. Indeed supporting faces of a convex polygon are unique for a prescribed outward normal after collinear subdivisions have been removed; opposite oriented parallel sides also have distinct tangents. Consequently $$|x(t)-y(t)|^2=|x_0-y_0+t(a-b)|^2$$ is a strictly convex quadratic. Each fixed length occurs at most twice on each open interval of phases. Adding the exceptional phases proves finiteness. If $G_Q(B)$ is the number of distinct allowed geodesic lengths, a crude bound on the number of marked phases is $4mG_Q(B)+2m$. Unmarking the two fold points cannot increase this count. $\square$

# Prior work and scope

The earlier argument of Demaine, Demaine, Lubiw and O’Rourke (Demaine et al. 2000), Lemma 6.1 and Theorem 6.2, establishes countability of all geodesics by layout words and uncountability of the image. The bounded-length argument here addresses the later question. Local finiteness of bounded saddle connections is not claimed as a new general theorem. Fu’s quantitative estimates (Fu 2026) involve a positive curvature gap, which is not assumed here. The two marked vertices with angle $\pi$ already have combined curvature $2\pi$. Targeted source and Left to Solve searches found no previous exact resolution of the finite-fibre question. No result on volume optimization or arbitrary nonconvex folds is claimed.

# AI Usage

OpenAI research agent derived the bounded-length proof and phase argument. OpenAI Dot prepared the note.

# AI Reviewers

An independent coordinating OpenAI Dot review checked the proof. No formal proof-assistant verification is claimed.





Demaine, Erik D., Martin L. Demaine, Anna Lubiw, and Joseph O’Rourke. 2000. “Examples, Counterexamples, and Enumeration Results for Foldings and Unfoldings Between Polygons and Polytopes.” arXiv:cs/0007019. <https://arxiv.org/abs/cs/0007019>.





Demaine, Erik D., and Joseph O’Rourke. 2007. *Geometric Folding Algorithms: Linkages, Origami, Polyhedra*. Cambridge University Press. <https://doi.org/10.1017/CBO9780511735172>.





Fu, Kai. 2026. “Bounds on Saddle Connections for Flat Spheres.” *Journal of Topology*. <https://doi.org/10.1112/topo.70076>.




