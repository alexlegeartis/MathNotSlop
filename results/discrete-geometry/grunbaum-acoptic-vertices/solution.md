# Fewer Vertices in Grünbaum’s Acoptic Complex Construction

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

Grünbaum asked whether one can use fewer vertices when extending a convex polyhedron to a polygonal complex with exactly three faces per edge. A triangulation of the polar gives a strictly smaller construction for every polyhedron. We compare the two vertex counts directly, since the numerical estimate printed before the question fails already for the octahedron.

## 1. The comparison

An acoptic $(1,2,3)$-complex is a family of planar polygons in three-space with exactly three polygons at each edge and no unintended intersections. Here every two distinct polygons are disjoint or meet precisely in a common vertex or a whole common edge.

Let $P$ be a convex three-dimensional polytope with $V$ vertices and $E$ edges. Write $d_v$ for the degree of a vertex $v$, and $b$ for the number of vertices of degree at least four. Grünbaum [1] keeps $P$ and adds an expanded copy in which each vertex of degree $d_v\ge4$ is cut off and replaced by $d_v$ vertices. The remaining faces added between the two copies use only those vertices. The total is thus

$$
 N_{\mathrm{old}}=2V+\sum_{d_v\ge4}(d_v-1).
$$

Problem 2 asks whether one can use fewer vertices. The estimate $N_{\mathrm{old}}<2V+E/2$ printed just before Problem 2 in [1] does not hold in general. For the octahedron, the original six vertices and the $6\cdot4$ vertices of its truncated copy give $30$, whereas $2V+E/2=18$.

**Theorem 1.** For any facet $F_0$ of $P$ there is an acoptic $(1,2,3)$-complex of convex polygons inside $P$, containing all the facets of $P$ unchanged, with

$$
 N_{\mathrm{new}}=V+\sum_{v\notin F_0}(d_v-2)
 \qquad\text{and}\qquad
 N_{\mathrm{old}}-N_{\mathrm{new}}=b+\sum_{v\in F_0}(d_v-2)>0.
$$



This improves the construction actually given. For the octahedron, the new count is $12$. We do not claim optimality or a universal improvement on the printed expression: for the icosahedron, $N_{\mathrm{new}}=12+9\cdot3=39=2V+E/2$.

## 2. A triangulation and its roof

We use the standard weighted straight skeleton of a convex polytope: see Aurenhammer and Walzl [2, §§7–8] for the lower envelope and positive facet speeds. Here the speed of facet $i$ is $h_i/\|p_i\|$. We choose the weights by pulling one vertex of the polar to count the interior vertices exactly and compare with Grünbaum's construction.

Translate $P$ so that the origin is interior. Write its irredundant facet inequalities as $p_i\cdot x\le1$, with $p_0$ corresponding to $F_0$. The polar $Q$ is the convex hull of the $p_i$. Its facet corresponding to $v$ is the $d_v$-gon with vertices $p_i$ for the facets of $P$ through $v$.

**Lemma 2.** There are positive heights $h_i$ such that the upper envelope of the lifted points $(p_i,h_i)$ induces a triangulation of $Q$ into exactly

$$
 \sum_{v\notin F_0}(d_v-2)
$$

tetrahedra, all containing $p_0$.


*Proof.* An upper cell is the convex hull of the equality vertices for an affine majorant $\ell(p_i)\ge h_i$. The full-dimensional upper cells tile $Q$ face to face: their lifted graphs form the top of the convex hull over $Q$. Choose positive heights generically, so no affine dependence of a minimally dependent set of the $p_i$ is preserved by its heights. These are finitely many proper linear conditions to avoid. All equality sets are then affinely independent. If $Q$ is itself a tetrahedron, there is just one cell.

Choose the heights other than $h_0$ first and then take $h_0$ generically larger than the value at $p_0$ of every affine function interpolating the heights at four affinely independent other vertices. No tetrahedron omitting $p_0$ can be an upper cell. In each tetrahedron the triangle opposite $p_0$ lies on the boundary: otherwise the tetrahedron across it would also have fourth vertex $p_0$. Its facet of $Q$ cannot contain $p_0$. Conversely every triangle in the induced triangulation of a facet missing $p_0$ is such a base exactly once. A facet with $d_v$ vertices contributes $d_v-2$ triangles and misses $p_0$ precisely when $v\notin F_0$. ∎

*Proof of Theorem 1.* Use the heights of Lemma 2 to form the four-dimensional polytope

$$
 K=\{(x,t)\in\mathbb{R}^3\times\mathbb{R}:t\ge0,\quad p_i\cdot x+h_it\le1\ \text{for all }i\}.
$$

It has base $P\times\{0\}$ and is bounded since $x\in P$ and all $h_i>0$. Each upper inequality defines a facet: near the relative interior of its base facet it alone determines the roof

$$
 t(x)=\min_i\frac{1-p_i\cdot x}{h_i},\qquad x\in P.
$$

All faces of dimension at most two lie on the roof, including those on the base boundary. Project the two-skeleton by forgetting $t$. Projection is one-to-one on the roof and affine on each upper facet, so faces remain convex and meet exactly in their common faces. In particular the boundary facets of $P$ are copied without any subdivision.

For $t>0$, the active upper inequalities are precisely the equality set of the affine majorant $\ell(y)=(1-x\cdot y)/t$. Conversely, for any such majorant $\ell(y)=c+u\cdot y$ with a nonempty equality set, $c>0$ since $0$ is a convex combination of the $p_i$ and the heights are positive. Taking $t=1/c$ and $x=-u/c$ gives a roof point with exactly that active set; $x$ is interior to $P$. On a set of $k$ active indices the normals $(p_i,h_i)=(p_i,c+u\cdot p_i)$ are linearly independent by affine independence of the $p_i$ and $c\ne0$. Thus the minimal face at the point has dimension $4-k$.

Consequently the vertices off the base correspond bijectively to the maximal tetrahedra: each gives four equalities with a unique affine interpolant and hence a unique vertex. This proves the new count. At the relative interior of an edge off the base there are exactly three active facets. Locally their independent inequalities form an orthant transverse to the edge, giving exactly three incident polygons, one per pair. Their projected planes are distinct: the two independent equalities between the three roof functions cut out a line, not a plane. An edge in the base has the base facet and precisely the two upper facets corresponding to its two incident facets in $P$. Their normals are independent, so again there are three polygons: the two boundary facets and one wall going into the interior. The wall is not coplanar with either boundary facet.

There are no extra vertices splitting a straight edge. At a base vertex the cone of directions into $P$ is pointed. At an interior vertex the three differences of the four tied affine functions from the first have independent linear parts, by the same rank calculation after eliminating $t$. Two distinct edge directions cannot be collinear: a common direction would preserve all four equalities to first order. Finally, subtracting the two counts gives the claimed saving, since each vertex contributes one more to $d_v-1$ than to $d_v-2$ when $d_v\ge4$, and every other vertex has degree three. ∎

## AI Usage

OpenAI Dot developed the construction and drafted the proof. Alexey Kravatskiy directs the OpenSmallProblems project and curates its results.

## References

[1] B. Grünbaum, [(1-2-3)-complexes](https://faculty.washington.edu/moishe/branko/BG250.%281-2-3%29-complexes.pdf#page=6), *Geombinatorics* 13 (2003), no. 2, 65–72, construction pp. 68–69 and Problem 2, p. 70.

[2] F. Aurenhammer and G. Walzl, [Straight skeletons and mitered offsets of nonconvex polytopes](https://doi.org/10.1007/s00454-016-9811-5), *Discrete Comput. Geom.* 56 (2016), 743–801.

