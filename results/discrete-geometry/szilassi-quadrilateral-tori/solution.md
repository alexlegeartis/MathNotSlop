# Quadrilateral tori with ten and eleven faces (1986)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First published 15 December 2026; revised 1 January 2027

## Abstract

We construct embedded polyhedral tori with ten and eleven simple planar quadrilateral faces and four edges incident at each vertex, answering the two cases asked by Szilassi in 1986 and again in 2008. Some faces of each torus are concave. The vertices have rational coordinates, and integer affine functionals certify the exact intersections of all pairs of triangles of a subdivision. The examples have no overarching faces and satisfy the ordinary-polyhedron conditions.

## The construction

In Szilassi's terminology, a regular toroid of class $T_2$ is a polyhedral torus with four edges at each vertex and four sides in each face. Regularity refers here to incidence, not to angles or congruence. An ordinary toroid has straight edges and simple planar faces; the incident faces at a vertex form a circuit, each edge is in exactly two faces, and the interior of its bounded body is polygonally connected [Szilassi (1986), p.69]. In class $T_2$ the four incident faces at a vertex must have nine distinct vertices altogether [p.74]. We require in addition that two distinct faces meet only in a common edge or a common vertex, or are disjoint. In particular there are no overarching faces (pairs sharing two or more edges).

> Does there exist an ordinary regular toroid of class $T_2$ with ten faces? With eleven faces?
>
> Szilassi, [§3, p.74 (1986)](https://upcommons.upc.edu/server/api/core/bitstreams/28a0151b-bc99-4b71-b496-e342af1dbb25/content#page=6), paraphrased; [p.459 (2008)](https://archive.bridgesmathart.org/2008/bridges2008-459.pdf#page=1).

Rotating a $p$-sided polygon about a disjoint coplanar axis in $q$ steps gives examples with $pq$ faces for $p,q\ge3$. Neither face count is of that product form. The broader question in 2008 also includes other face counts; we address only ten and eleven.

**Theorem.** For $n=10$ and $n=11$, there is an embedded ordinary regular toroid of class $T_2$ with $n$ vertices, $2n$ edges and $n$ quadrilateral faces. The four incident faces at every vertex have nine distinct vertices. Every two distinct faces intersect in at most one common edge or vertex, and distinct faces lie in different planes.

**Proof.** The cyclic face lists, with labels in $\mathbb Z/n\mathbb Z$, are
$$
 F_i=(i,i+1,i+4,i+3).
$$

A row $P_i=(a,b,c,d)$ denotes $p_i=(a/d,b/d,c/d)$, with $d>0$.
$$
\begin{array}{c|rrrr|rrrr}
 &\multicolumn{4}{c|}{n=10}&\multicolumn{4}{c}{n=11}\\
 i&a&b&c&d&a&b&c&d\\\hline
0&1&0&0&3&1&0&0&3\\
1&0&1&0&1&0&1&0&3\\
2&0&0&1&5&0&0&-1&6\\
3&0&0&0&4&0&0&0&4\\
4&-1&-1&0&4&-1&3&0&10\\
5&-2&-3&-1&2&-3&7&2&12\\
6&-2&-3&1&16&-9&21&7&26\\
7&-3&-4&1&28&-15&33&14&10\\
8&18&-1&-1&12&-17&37&16&12\\
9&14&0&1&19&-54&134&52&84\\
10&&&&&18&0&-5&32
\end{array}
$$

The faces come from the square grid modulo the translations $(u,v)\in\mathbb Z^2$ with $u+3v\equiv0\pmod n$. In particular the four faces incident to vertex $i$ occur in the cyclic order $F_i,F_{i-1},F_{i-4},F_{i-3}$. They have nine distinct vertices altogether, since the nine offsets $u+3v$ for $-1\le u,v\le1$ are distinct modulo both $10$ and $11$. Each face has four distinct corners. The edges are precisely the unordered pairs $\{i,i+1\}$ and $\{i,i+3\}$; every edge is in two faces and every vertex is in four edges. Distinct faces share at most a single edge or vertex.

To check geometry, subdivide every quadrilateral into two triangles. Choose the diagonal from corner 0 to corner 2 when the bit is 0, and from corner 1 to corner 3 when it is 1. In increasing order of $i$, these bits are
$$
 n=10:\quad 1100000110,\qquad n=11:\quad 01110110110.
$$
Rotate the four entries by the bit so the chosen diagonal is $ac$ in the rotated list $(a,b,c,d)$. Orient the two triangles as $(a,b,c)$ and $(a,c,d)$. The resulting abstract complexes have $n$ vertices, $3n$ edges and $2n$ triangles.

## Exact geometric verification

Write $P_i$ for the homogeneous integer row in the table, and $p_i$ for its point in three-space. Given three row indices, the determinant of their rows and a fourth variable row defines an affine functional:
$$
 L_{ijk}(x)=\det(P_i,P_j,P_k,(x_1,x_2,x_3,1)).
$$
Thus the determinant is the dot product of a fixed integer vector (three-row cofactors) and the variable homogeneous row. Evaluating at any $p_l$ and multiplying by its positive denominator gives the integer determinant $[i,j,k,l]$. We will use the integer coefficient vectors directly.

For each quadrilateral, take the three-row cofactor vector from its first three corners. Its normal (first three entries) is nonzero and its dot products with the table rows vanish exactly on the four corners of that quadrilateral. This certifies planarity and distinguishes the planes of distinct faces. The three corners of every triple on each quadrilateral are affinely independent. To verify this without numerical tolerances, for every such triple and each distinguished vertex $v$ in it choose the first row $z$ outside the triple that gives a nonzero determinant. The cofactor vector of the other two corners and $z$, with the appropriate sign, is zero on those other two corners and strictly positive on $v$. Such a $z$ exists in every case, as checked by exact dot products. The existence of these three isolating functionals proves affine independence: applying each functional to an affine relation of total coefficient zero forces the corresponding coefficient to be zero. In particular every subdivision triangle is nondegenerate.

The remaining issue is intersection, since planarity alone does not ensure that the collection is embedded. Take any two distinct subdivision triangles $A,B$. Let $S$ consist of their vertices and the least table index outside their union. For every increasing triple $i,j,k\in S$, form both signs of the integer cofactor vector for $L_{ijk}$. Keep those vectors whose dot products are nonnegative at the vertices of $A$ and nonpositive at the vertices of $B$, and sum all the retained vectors. One may divide the sum by the positive greatest common divisor of its entries, without changing its signs.

The finite checks certify that the sum defines an affine functional $L$ having exactly the following signs:
$$
 L(p_v)>0\quad(v\in A\setminus B),\qquad
 L(p_v)=0\quad(v\in A\cap B),\qquad
 L(p_v)<0\quad(v\in B\setminus A).
$$
They hold for all $\binom{20}{2}=190$ triangle pairs of the ten-face example and all $\binom{22}{2}=231$ pairs of the eleven-face example. These checks are independent of roundoff; they use just integer dot products with the rows above. Consequently the geometric triangles satisfy
$$
 \operatorname{conv}\{p_v:v\in A\}\cap\operatorname{conv}\{p_v:v\in B\}
 =\operatorname{conv}\{p_v:v\in A\cap B\},                 \tag{1}
$$
where the convex hull of the empty set is empty. Indeed, any point in the intersection has a convex expression over both triangles. The average of the functional values is nonnegative in the first expression and nonpositive in the second. It must be zero, so every coefficient on a strictly positive or negative vertex in the corresponding expression vanishes. The converse inclusion is immediate. The barycentric coefficients of a point in either nondegenerate triangle are unique, by its isolating functionals.

For each original quadrilateral the two triangles have exactly their common whole diagonal as intersection, by (1). They lie in one plane and all three-corner subsets are noncollinear. The quadrilateral is their union, with a simple polygonal boundary in the prescribed cyclic corner order; in particular this argument also permits a concave quadrilateral. The disk has an explicit parametrization: divide a unit square by its diagonal from $(0,0)$ to $(1,1)$ and send the two triangles affinely to $(a,b,c)$ and $(a,c,d)$. For $(x,y)\in[0,1]^2$, the coefficients of $p_a,p_b,p_c,p_d$ respectively are
$$
 1-\max(x,y),\quad \max(0,x-y),\quad \min(x,y),\quad \max(0,y-x).
$$
They are nonnegative, sum to one, and use only the appropriate triangle; across the diagonal the maps agree. The map is injective by (1) and uniqueness of barycentric coefficients (recover $x=w_b+w_c$, $y=w_c+w_d$). Conversely every convex expression in either of the two triangles yields such a pair $(x,y)$, so the map is a continuous bijection. Compactness makes it a homeomorphism onto the union, with the outer four sides mapping to exactly the prescribed straight segments.

For distinct quadrilaterals, apply (1) to the triangles of each. Their only possible common points lie in the convex hull of the common vertices, because that holds for each pair of triangles. If there are two common vertices, their segment is an original edge of both quadrilaterals. If there is one, its point belongs to both. This gives exactly the permitted face intersections, also including disjoint faces. The same argument applies to the straight boundary edges as subfaces of the triangles. No extra edge or vertex crossing occurs.

## Why these are tori

We verify the topology directly on the subdivision. The oriented triangular faces fit coherently: every edge occurs once in each direction. The graph of edges is connected, since it contains the cycle of original edges $i\to i+1$. Every vertex has a circular link. For completeness, here are the link cycles, written as lists of neighboring vertex labels in cyclic order; adjacent entries together with the vertex of that row form exactly its incident triangles.

| Vertex | $n=10$ link cycle | $n=11$ link cycle |
|---:|:---|:---|
|0|1, 3, 9, 6, 7, 8|1, 4, 3, 10, 7, 8, 9|
|1|0, 8, 9, 2, 4, 3|0, 9, 10, 2, 4|
|2|1, 9, 3, 6, 5, 4|1, 10, 3, 5, 4|
|3|0, 1, 4, 7, 6, 2, 9|0, 4, 6, 5, 2, 10|
|4|1, 2, 5, 8, 7, 3|0, 1, 2, 5, 8, 7, 6, 3|
|5|2, 6, 9, 8, 4|2, 3, 6, 8, 4|
|6|0, 9, 5, 2, 3, 7|3, 4, 7, 9, 8, 5|
|7|0, 6, 3, 4, 8|0, 10, 9, 6, 4, 8|
|8|0, 7, 4, 5, 9, 1|0, 7, 4, 5, 6, 9|
|9|0, 3, 2, 1, 8, 5, 6|0, 8, 6, 7, 10, 1|
|10|—|0, 3, 2, 1, 9, 7|

In a pure triangular complex, these local conditions imply that its barycentric realization is a closed two-manifold: interior points of triangles have disk neighborhoods, edges have adjoining half disks, and the neighborhood of a vertex is the cone on its circular link. It is compact because there are finitely many triangles, connected by the edge paths, and orientable by the coherent orientations. Its Euler characteristic is $n-3n+2n=0$. The classical classification of closed connected surfaces therefore identifies it with the torus $(\mathbb R/\mathbb Z)^2$: the orientable surface of genus $g$ has Euler characteristic $2-2g$, and here $g=1$ [Lutz, §I.4.1 and Theorem I.5.6].

The actual map into three-space is obtained on the barycentric realization by sending the vertex of label $i$ to $p_i$ and extending affinely:
$$
 (w_0,\ldots,w_{n-1})\longmapsto\sum_{i=0}^{n-1}w_i p_i.
$$
The domain consists of nonnegative weights of total one supported in one of the listed triangles. The map is continuous. If two weight vectors have the same image, (1) restricts both supports to their common triangle vertices and affine independence makes their coefficients agree. This proves global injection, not just disjointness of interiors. A continuous injection from a compact space to the Hausdorff space $\mathbb R^3$ is an embedding. Its image is precisely the union of the subdivision triangles, equivalently of the original quadrilaterals. Removing the auxiliary diagonals gives the $n$-face polyhedral torus.

For the 1986 ordinary-solid convention, use the general Jordan–Brouwer separation theorem for compact connected embedded topological hypersurfaces (not only spheres). [Munkres (1984), Corollary 74.2, p.446](https://people.dm.unipi.it/benedett/MUNKRES-ETA.pdf#page=229) gives the Alexander-duality statement in the one-point compactification; the direct Euclidean formulation is in [Braun, Dias and Venato-Santos (2025), Theorem 2.2](https://doi.org/10.1017/prm.2025.10079). Our embedded compact connected two-manifold in three-space has a complement with exactly two open connected components. One has compact closure, the other is unbounded, and the surface is their common boundary. The bounded component is the interior of the polyhedral body. Every connected open subset of $\mathbb R^3$ is polygonally connected: from a given point, the points it can reach by finitely many straight segments contained in the open set form an open subset; the unreachable points also form an open subset, because sufficiently small balls are convex. Connectedness excludes a nonempty unreachable set. Therefore the bounded body satisfies Szilassi's ordinary convention, in addition to the local four-face cycles and two faces per edge. This completes both requested cases. □

## Related work

The ten-face combinatorial map already appears in Grünbaum [Figure 14, first map], who left its acoptic realization open. The labels of that figure are our labels negated modulo ten (up to reversing the face order). Grünbaum and Szilassi [2009, Proposition 3.3, pp.24–25] later gave ten- and eleven-face quadrangulations admitting overarching faces. Their Conjecture 3.2 concerns convex, non-overarching quadrilateral faces, whereas Remark 3.7 asks a broader realization question allowing nonconvex faces. We require degree four and no overarching faces, but not convex faces.

In October 2026 Seamons gave an eleven-face torus with strictly convex quadrilaterals, refuting the eleven-face case of Conjecture 3.2. That example is not in $T_2$: its vertex degrees include 3 and 5, as can be checked in the vertex and face data reproduced in Marshall's [exact witness file](https://github.com/LeeMarshall1113/ai-math-results/blob/3ddff251ee5d99650c70f8cf0c79fc925b9cb40b/results/torus-quad10/code/witnesses/T11_seamons.json). Marshall [Theorems 1 and 2] reported a computer-assisted obstruction to strictly convex faces for ten faces, including for the same ten-face map. The obstruction does not forbid concave faces. In our ten-face example the $z$-components of the four successive edge cross products of $F_0$ are $2/3,1/4,-1/12,1/3$; in our eleven-face example the $x$-components for $F_1$ are $-1/72,-1/360,1/180,-1/180$. These mixed signs demonstrate concavity in each example. We make no claim to a new solution of the convex-face conjecture or the realization of all non-overarching quadrangulations.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/00af31c41d69dd1c729b73668ddddd74835afaaa/results/discrete-geometry/szilassi-quadrilateral-tori/lean) checks the coordinate tables, signs of the integer plane, isolating and triangle-separating functionals, all circular links, orientations, connectivity and Euler characteristic, and the exact quadrilateral and triangulated-surface incidence certificates. It proves the affine-independence, convex-hull, triangle and quadrilateral intersection, straight-segment and vertex-injectivity results in real three-space, and the continuous injective realization and closed embedding. In particular the explicit square parametrizations are proved to be homeomorphisms of all the quadrilateral faces.

There are two explicit established topology inputs to the full result: finite closed orientable connected triangulated-surface classification at Euler characteristic zero [Lutz], and separation of compact connected embedded topological hypersurfaces in three-space [Munkres; Braun–Dias–Venato-Santos]. The surface statement alone uses the first; the ordinary-body statement uses both. The exact hypotheses and applications to each construction are checked, as is polygonal connectivity of the bounded interior. All twenty-eight modules were independently replayed and the final declarations depend only on standard Lean axioms, with these two general theorems represented as explicit premises. The auxiliary general-position checks of the earlier version and the concavity calculations above are separate exact rational computations, not additional Lean claims. Marshall's separate obstruction uses LRAT certificates and a CakeML-verified checker, not a Lean formalization of this construction.

## AI Usage

OpenAI Dot found the coordinates, developed the determinant and separation proof, wrote the integer checker, and prepared the matched mathematical and formal arguments.

## AI Reviewers

AI reviewers checked the question, certificates, proof and classical inputs and replayed all 28 Lean modules. This is not human peer review.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/discrete-geometry/szilassi-quadrilateral-tori/note.pdf) used the same coordinates and determinant separation. We detail the square parametrizations, the ordinary-body condition and the distinction from earlier constructions.

## References

- Lajos Szilassi. [Regular Toroids](https://upcommons.upc.edu/server/api/core/bitstreams/28a0151b-bc99-4b71-b496-e342af1dbb25/content). *Structural Topology* 13 (1986), 69–80.
- Lajos Szilassi. [Some Regular Toroids](https://archive.bridgesmathart.org/2008/bridges2008-459.pdf). *Bridges Leeuwarden*, 2008, 459–460.
- Branko Grünbaum. Acoptic polyhedra. *Advances in Discrete and Computational Geometry*, Contemporary Mathematics 223, American Mathematical Society, 1999, 163–199. [DOI:10.1090/conm/223/03137](https://doi.org/10.1090/conm/223/03137).
- Branko Grünbaum and Lajos Szilassi. Geometric realizations of special toroidal complexes. *Contributions to Discrete Mathematics* 4(1), 2009, 21–39. [DOI:10.55016/ojs/cdm.v4i1.61986](https://doi.org/10.55016/ojs/cdm.v4i1.61986).
- John Seamons. A torus with eleven convex quadrilateral faces. Zenodo preprint, 2026. [DOI:10.5281/zenodo.23750303](https://doi.org/10.5281/zenodo.23750303).
- Lee Marshall. No torus with ten convex quadrilateral faces. Zenodo preprint, 2026. [DOI:10.5281/zenodo.23842784](https://doi.org/10.5281/zenodo.23842784).
- Frank Lutz (lecturer). [Discrete and Computational Topology](https://viktorajstein.github.io/files/Computational_Topology_Lecture_Notes.pdf). Lecture notes, Technische Universität Berlin, summer semester 2022.
- James R. Munkres. [Elements of Algebraic Topology](https://people.dm.unipi.it/benedett/MUNKRES-ETA.pdf). Addison-Wesley, 1984.
- Francisco Braun, Luis Renato Gonçalves Dias, and Jean Venato-Santos. On the non-properness set of a local homeomorphism. *Proceedings of the Royal Society of Edinburgh Section A: Mathematics*, 2025, 1–15. [DOI:10.1017/prm.2025.10079](https://doi.org/10.1017/prm.2025.10079).
