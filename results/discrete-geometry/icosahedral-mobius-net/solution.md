# Sharp Side Counts in the Icosahedral Möbius Net

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

Grünbaum conjectured that the largest numbers of sides of star-shaped and simple faces in the icosahedral Möbius-net construction are 19 and 27, respectively. The correct numbers are 21 and 27. We give both polygons explicitly. The simple upper bound follows by counting incidences. For star-shaped polygons we reduce the upper bound to longest paths in finite directed acyclic graphs and supply an exact checker over the golden-ratio field.

## The problem
The 15 reflection planes of a regular icosahedron cut the sphere into 120 triangular chambers. The resulting *Möbius net* is the radial projection of the barycentric subdivision of the icosahedron. Its nodes are rays through the 12 vertices, 30 edge midpoints and 20 face centers, of types $V,E,F$ respectively. An elementary arc joins two incident elements of different types. We count a side as a maximal straight run: subdividing a great-circle arc does not add a corner.

In Grünbaum’s construction [1, PDF pp. 8–9], a union of chambers contained in an open hemisphere has a simple polygon as boundary. Central projection onto a plane gives a planar face. Its images under the full icosahedral reflection group form the candidate isohedron, a polyhedron with one orbit of faces. Self-intersections of the polyhedron are allowed, but its individual faces must be simple. The problem here concerns only this construction.

**Theorem 1.** The maximum number of sides is 27 for simple faces and 21 for star-shaped faces in the sense of [1, PDF p. 2]. Thus the simple part of Grünbaum’s Conjecture 6 holds, and the star-shaped part fails.

The examples in [1, PDF pp. 12–14, Figs. 15–16] have 19 and 27 sides. The 30-sided example on PDF pp. 6–7 comes from stellation, outside the class in the theorem.

## The simple upper bound
Mark every net node on the boundary, including those passed straight through. Antipodality and the open hemisphere condition permit at most $6,15,10$ marked nodes of types $V,E,F$. The neighbors around each $E$ alternate between $V$ and $F$, with like types opposite. A turn at $E$ therefore uses one incident arc to $V$ and one to $F$. There are at most $2\cdot6=12$ such turns and hence at most $6+12+10=28$ corners.

If equality held, the twelve turns at $E$ would exhaust the incidences at all six $V$ nodes. The ten $F$ nodes would have $20-12=8$ incidences left. Since there is no elementary $F$–$F$ arc and no incidence at $V$ available, those eight incidences would require four further $E$ nodes, passed straight through. Only three are available. This proves the upper bound 27.

## Two explicit polygons
Write $\phi=(1+\sqrt5)/2$. Number the icosahedron vertices from 0 to 11, using the three blocks

$$
 (0,s,t\phi),\qquad (s,t\phi,0),\qquad (t\phi,0,s),
$$

in that order, and within *each* block take
$(s,t)=(-1,-1),(-1,1),(1,-1),(1,1)$.
A node is named by the indices of the vertices of the corresponding vertex, edge or face, written in increasing order, with $a=10$ and $b=11$. Its ray is represented by their sum $u$. Two distinct vertices of the icosahedron are adjacent precisely when their dot product equals $\phi$.

Here are the cyclic lists, with all straight passages included. The first has 21 nodes:

$$
\begin{gathered}
 27,\ 279,\ 29,\ 9,\ 09,\ 069,\ 06,\ 0,\ 046,\ 04,\ 4,\\
 48,\ 48a,\ 8a,\ 8,\ 58,\ 258,\ 5,\ 25,\ 257,\ 2.
\end{gathered}
$$

The second has 30 nodes:

$$
\begin{gathered}
 2,\ 02,\ 028,\ 08,\ 8,\ 28,\ 258,\ 58,\ 58a,\ 8a,\ 48a,\ 48,\ 048,\ 04,\ 4,\\
 14,\ 14a,\ 4a,\ a,\ 1a,\ 13a,\ 3a,\ 3,\ 35,\ 35a,\ 5a,\ 5,\ 57,\ 257,\ 25.
\end{gathered}
$$

Successive labels in either list are nested and all nodes of each list are distinct. Thus each is a simple cycle in the embedded net. The dot products $h\cdot u$ are positive with $h=(-1,0,-3)$ for the first list and $h=(-8,2,-1)$ for the second. Central projection $u\mapsto u/(h\cdot u)$ carries the cycle to a simple planar polygon. Its bounded region lifts to a union of chambers in the open hemisphere. For consecutive nodes $u,v,w$ the determinant $\det(u,v,w)$ vanishes exactly at straight passages. There are none in the first cycle and just three in the second, at $58,8a,48$.

For the first cycle set $p=(-1,-1,-5)$. Direct substitution gives

$$
 h\cdot p=16,\qquad \min_i h\cdot u_i=1,\qquad
 \min_i\det(p,u_i,u_{i+1})=4-2\phi>0.
$$

Thus its projected center is strictly on the left of each oriented edge. The polar angle around this point increases strictly along the boundary; its total increase is a positive multiple of $2\pi$, hence exactly $2\pi$ by simplicity. Each ray from the center therefore meets the boundary once, proving strict star-shapedness.

## Why these polygons give isohedra
We check the incidence requirements of [1, PDF p. 2]. Vary $h$ slightly if necessary, preserving all strict inequalities. We may assume that its stabilizer is trivial and that the projected points of all marked nodes have distinct distances from the origin: the forbidden equalities lie on finitely many proper linear subspaces, as is clear after normalizing the node rays to unit length. Hence the 120 image planes are distinct. An image of a corner can coincide only with an image of that same corner. The same reasoning applies at the two ends of a side. The pointwise stabilizer of two nonparallel rays on one mirror consists of the identity and reflection in that mirror. Thus precisely two faces have any given side as an edge.

At a node of type $V,E,F$ the stabilizer is dihedral of order $2r$ for $r=5,2,3$ respectively. At a corner the two incident side mirrors are distinct. Their reflections generate the entire stabilizer, since their product is a nonidentity rotation and $r$ is prime. The graph of incident faces joined along the two incident sides is therefore a single cycle of length $2r$. Moreover, each example has two corners joined by an elementary arc. The stabilizers at its ends contain together all three side reflections of a chamber, which generate the full group. Hence the faces are connected by edge adjacencies. This also shows that the lower bounds are attained by actual isohedra.

## Reducing the star-shaped upper bound to a finite check
Grünbaum requires a point whose open segment to each boundary point avoids the boundary. It is interior: a point on a side or at its end fails this test along that side. It lies strictly inside every inward edge half-plane. Indeed, a point on the supporting line violates the test near a relative interior point of the edge, while a point on the wrong side must leave the polygon before reaching that point. Conversely, strict inward inequalities suffice by the polar-angle argument above. These statements transfer to the sphere by central projection.

Choose a center off all mirrors by a small perturbation, possible by strictness. Its open chamber is contained in the polygon since the boundary follows the net. The closed chamber is contained in the closed region. By symmetry put the center in the chamber with nodes $0,02,028$. We can replace it by

$$
 q=u_{0}+u_{02}+u_{028},
$$

since all side determinants have constant sign inside a chamber. In particular, the hemisphere must contain those three nodes as well as every marked node.

### The possible hemispheres
Perturb the pole to avoid all node equators $h\cdot u_i=0$, retaining strict positivity at the finitely many required nodes. The 62 nodes give 31 distinct great circles in pole space. To enumerate the sign cells, take every ordered pair of nonparallel node rays $u_i,u_j$ and form

$$
 w=u_i\times u_j,\qquad t=w\times u_i,\qquad
 h=w+\epsilon\alpha t+\epsilon^2\beta u_i,\qquad \alpha,\beta\in\{-1,1\}.
$$

For each dot product use the sign of its first nonzero coefficient in ascending powers of $\epsilon$. Every cell has a vertex where two or more equators meet. Choose an incident bounding arc of this cell as the $i$-equator, and another equator through the vertex as the $j$-equator. Both signs of $w$ occur because the rays are antipodally paired. One choice of $\alpha$ goes along the chosen arc, and one choice of $\beta$ enters the cell. This also handles vertices on more than two equators. The resulting distinct positive-node sets number 480, of which 180 contain $0,02,028$.

### The angular order
Orient each elementary arc $i\to j$ by $\det(q,u_i,u_j)>0$. A positively traversed star-shaped boundary follows this orientation. Orthogonal projection to $q^\perp$ makes the angle increase along each arc by strictly less than $\pi$. Its total increase along such a boundary is $2\pi$: projecting the polygon in $h\cdot x=1$ orthogonally to $q^\perp$ is an invertible affine map because $h\cdot q>0$, and the center maps to zero.

Cut the circular order at the projection of $z=(2,3,7)$. No node lies on its line. Put $\sigma_i=\operatorname{sign}\det(q,z,u_i)$. An arc crosses the cut precisely when $\sigma_i<0<\sigma_j$. There are 15 such arcs. Removing them leaves a directed acyclic graph, since the unwrapped angle now strictly increases. A star-shaped boundary uses exactly one cut arc.

Fix one of the 180 node sets and restrict the graph to it. For each retained cut arc $u\to v$, seek a path from $v$ to $u$ using no cut arc. Let $T(i,j,k)$ be one for a turn and zero otherwise. For a last arc $i\to j$ the maximum number of further corners, starting at $j$, satisfies

$$
 B(i,u)=T(i,u,v),\qquad
 B(i,j)=\max_{j\to k\ \mathrm{uncut}}\{T(i,j,k)+B(j,k)\}\quad(j\ne u),
$$

where an empty maximum is minus infinity. Thus $B(u,v)$ counts the closing turns as well. Taking the largest value over cut arcs for each node set gives the following frequencies:

$$
\begin{array}{c|rrrrrrrrrrrrr}
\text{maximum}&7&9&10&11&12&13&14&15&16&17&18&19&21\\
\text{sets}&12&12&10&8&19&13&8&15&15&19&19&24&6
\end{array}
$$

The accompanying [`verify.py`](verify.py) checks the two examples, generates all pole cells, checks acyclicity and computes the table. All signs use integer pairs representing $a+b\phi$; comparison with zero reduces to the signs and squares of $2a+b$ and $b\sqrt5$. The maximum is 21. This proves Theorem 1.

## AI Usage
OpenAI Dot found the polygons, developed the proof, wrote the exact checker and drafted the note. Alexey Kravatskiy directs the OpenSmallProblems project and curates its results.

## References

1. B. Grünbaum, [Can Every Face of a Polyhedron Have Many Sides?](https://faculty.washington.edu/moishe/branko/BG273%20Large%20faces.pdf#page=12), in *Geometry, Games, Graphs and Education: The Joe Malkevitch Festschrift*, COMAP, 2008, pp. 9–26. Conjecture 6 is on p. 12 of the linked manuscript.
