# A Quadrangulated Torus Needs at Least Nine Faces

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

We prove Conjecture 3.4 of Grünbaum and Szilassi: a polyhedral torus embedded in three-space needs at least nine planar quadrilateral faces. The faces may be nonconvex and two faces may meet in more than one component. The argument uses vertex stars, quotients of the square grid and a parity constraint on reflex corners.

## Small vertex stars

We use the conventions of Grünbaum and Szilassi [1, pp. 21–22]. Faces are simple planar polygons with no straight angles. Faces incident at a vertex form a single circuit of length at least three. Adjacent faces share an edge and cannot be coplanar. The surface is *acoptic*: each component of the intersection of two distinct faces is a vertex or an edge of both. We allow *overarching* faces, meaning that their intersection is disconnected.

**Theorem 1.** An acoptic torus in $\mathbb{R}^3$ with $n$ quadrilateral faces exists exactly for $n\ge9$. The same spectrum holds if overarching faces are forbidden but nonconvex faces are allowed.

Existence in the first assertion is Proposition 3.3 of [1]. For the second, Proposition 3.1 there gives nine and all sizes from twelve on. For ten and eleven use the constructions in [2]: each face $(i,i+1,i+4,i+3)$, with labels modulo $n$, meets another in at most a common edge or a single vertex. The lower bound, Conjecture 3.4 of [1, p. 25], is proved below. We impose no common vertex degree.

Let a putative example have $n\le8$ faces. Then it has $2n$ edges and, by Euler's formula, $n$ vertices. An open internal diagonal lies in the relative interior of its face. Hence it cannot be an edge of the surface or an internal diagonal of another face. Choosing one per face gives $3n\le\binom{n}{2}$, so $n=7$ or $8$.

**Lemma 2.** Two faces share at most two vertices. At a vertex of degree $d$ one has $3d\le 2n$. Two adjacent faces cannot both have a reflex angle at the same endpoint of their common edge.

*Proof.* On three common labels each quadrilateral would induce two edges, so at least one edge would be common. But three vertices of a face are noncollinear, making these adjacent faces coplanar. Now the $d$ faces at a vertex $v$ have $2d$ edges not through $v$, all distinct by the first assertion. Their other incident faces are among the $n-d$ remaining faces, whence $2d\le4(n-d)$. Finally, at a reflex endpoint the continuation of the common edge beyond that endpoint runs locally through the interior of the face. If both faces were reflex there, their interiors would meet. ∎

A nonconvex quadrilateral has just one reflex corner. It is strictly inside the triangle of the other three vertices. Its internal diagonal has this corner as an endpoint, and the other diagonal is exterior. In particular a reflex vertex cannot be extreme in the convex hull of the surface. There are at least four extreme vertices since adjacent faces are not coplanar.

## A vertex of degree five

The average degree is four. By Lemma 2, either all degrees are four or $n=8$ and some degree is five. We first exclude the latter case.

Label a degree-five vertex $7$ and its neighbors $0,1,2,3,4$ in cyclic order. The five incident faces are

$$
 (7,i,T_i,i+1),\qquad i\in\mathbb{Z}/5\mathbb{Z},
$$

where only the indices and neighbor labels are read modulo five. By Lemma 2 the opposite vertex $T_i$ cannot be $i-1$ or $i+2$, and consecutive $T_i$ are distinct. Thus $T_i$ is $5$, $6$ or $i+3$. The last choice must occur since an odd cycle cannot alternate between two labels. It cannot occur at positions $i$ and $i+2$, for their faces would share $7,i,i+3$. Up to cyclic relabeling and interchanging $5,6$, the only words $T_0\ldots T_4$ are

$$
 35656,\qquad 34565.
$$

Orient all faces consistently. The remaining three faces must use the ten directed edges

$$
 B=\{(i+1,T_i),(T_i,i):0\le i<5\},
$$

and the two directions of one extra edge. Thus one face uses four edges of $B$ and two use three each. The following table lists all candidates. A string denotes a directed cyclic list.

$$
\begin{array}{c|l|l}
T&\text{Four edges of }B&\text{Three edges of }B\\ \hline
35656&\text{none}&0253,\ 0625,\ 0653,\ 1364,\ 1365,\ 1645\\
34565&1354&0563,\ 2465
\end{array}
$$

To check the table, start at any of the ten arrows of $B$, follow two more arrows with no repeated vertex, and close the cycle. Discard it if the closing arrow opposes one in $B$ or the four labels contain three from a face at $7$. Rotate the smallest label to the front. Each vertex has at most two outgoing arrows in $B$.

Only the second row is possible. In the resulting lists, vertices $0,1,2,6$ have degree three. The faces

$$
 (7,0,3,1),\quad(7,1,4,2),\quad(0,5,6,3),\quad(2,4,6,5)
$$

have diagonals $73,74,53,45$, respectively, that are edges elsewhere. Their reflex corners must therefore lie in $\{0,1\},\{1,2\},\{0,6\},\{2,6\}$, respectively. These four corners must be distinct by Lemma 2, since at degree three all incident faces are pairwise adjacent. But $(7,2,5,3)$ and $(7,4,5,0)$ share the diagonal $75$. It must be exterior in at least one, requiring a fifth reflex vertex. This leaves at most three extreme vertices, a contradiction.

## Quotients of the square grid

With all degrees four, give each abstract face the metric of a unit square. The surface is flat, since the total angle at every vertex is $2\pi$. The universal cover develops into the Euclidean plane tiled by unit squares: development is path independent by simple connectivity and the absence of angular defects, and completeness permits indefinite lifting of straight segments. The resulting local isometry is therefore a covering of the plane, hence an isometry. The deck transformations preserve orientation and act freely, so they are translations. The vertices form a group $\mathbb{Z}^2/\Lambda$ of order $n$, with unit steps $x,y$. The four neighbors $\pm x,\pm y$ of the identity are distinct.

If the group is cyclic of order seven or eight, one of $x,y$ generates it. Write this step as $1$ and reverse the other if necessary. The other step can only be $2$ or $3$. For order seven, interchanging the steps and reversing a sign reduces $3$ to $2$. But step $2$ gives the faces $(0,1,3,2)$ and $(1,2,4,3)$ with three common vertices. This leaves only the cyclic group of order eight with step $3$.

If the group is not cyclic, it has order eight and both steps have order four. Then $2x=2y$: otherwise the group generated by the two steps would be $\mathbb{Z}/4\mathbb{Z}\times\mathbb{Z}/4\mathbb{Z}$. Indeed, a nontrivial kernel of the natural surjection from that product must contain an element of order two, necessarily $(2,2)$. Thus $x+y$ and $x-y$ have order two. Each diagonal of a face occurs again in the opposite face at either endpoint. Consequently at least eight of the sixteen diagonal occurrences are exterior, forcing every face to be nonconvex. At any vertex a reflex corner cannot occur twice: adjacent faces are excluded by Lemma 2, and opposite faces would use the same internal diagonal. Eight different vertices would be reflex, which is impossible.

## The cyclic case of order eight

We are left with the faces

$$
 Q_i=(i,i+1,i+4,i+3),\qquad i\in\mathbb{Z}/8\mathbb{Z}.
$$

Let $a_i,b_i,c_i,d_i$ indicate whether the respective corners of $Q_i$ are reflex. At most one is $1$. Put $e_i=b_i+d_i$ and $h_i=a_i+c_i$. The diagonal joining $i$ to $i+4$ is exterior precisely when $e_i=1$. Since $Q_{i+4}$ shares this diagonal, at least one of $e_i,e_{i+4}$ is $1$.

**Lemma 3.** For every $i$ the following holds modulo two:

$$
 a_{i+1}+d_{i+1}+b_{i-1}+c_{i-1}
 =a_{i+3}+b_{i+3}+c_{i-3}+d_{i-3}
 =1+e_{i+4}.
$$

*Proof.* Take $i=0$. Each vertex outside $Q_0$ belongs to an edge neighbor of $Q_0$, so none lies in its plane. For two vertices off the plane, record a $1$ if they lie on different sides and a $0$ otherwise. Each row below determines one such bit.

$$
\begin{array}{c|c|c}
 \text{Face}&\text{Vertices off the plane}&\text{Different sides}\\ \hline
 Q_1&2,5&a_1+d_1\\
 Q_7&7,2&b_7+c_7\\
 Q_3&7,6&a_3+b_3\\
 Q_5&5,6&c_5+d_5\\
 Q_4&5,7&1+e_4\pmod2
\end{array}
$$

For the first four rows, the plane cuts the neighboring face plane in the line of a common edge. The two other vertices are on opposite sides exactly when an endpoint of the shared edge is reflex. Indeed, the line through a vertex of a triangle and an interior point separates the other two vertices. A reflex corner off the edge lies on the same side as the fourth vertex. In the last row, the line through $0,4$ is a diagonal line of $Q_4$. It separates $5,7$ precisely when this diagonal is internal. Adding the bits along either path from $5$ to $7$, via $2$ or via $6$, proves the result. Relabel cyclically. ∎

Let $D_i$ indicate that exactly one of $e_i,e_{i+4}$ is $1$. As ordinary integers,

$$
 h_i+h_{i+4}\le D_i.
$$

Adding the first expression in Lemma 3 at $i+4$ to the second at $i$ gives

$$
 h_{i+3}+h_{i-3}\equiv D_i\pmod2.
$$

If $D_i=1$, applying this relation at $i$ and $i+4$ gives two sums of one, so $2\le D_{i-1}+D_{i+1}$. Thus all $D_j$ would equal one. Then $h_{j+2}=1-h_j$, whence $h_{j+4}=h_j$. The integer inequality would force all $h_j=0$, a contradiction.

It follows that every $e_i=1$. Lemma 3 now gives $b_{i+2}=1-b_i$. Rotate the labels so that $b_0=b_1=1$; the sequence repeats $1,1,0,0$ up to a shift. The four edge-neighbor rows of the table all give zero. Hence $2,5,6,7$ are strictly on the same side of the plane of $Q_0$. But $b_6=0$, so the reflex vertex of $Q_6=(6,7,2,1)$ is $1$. It cannot lie both in the plane of $Q_0$ and inside the triangle with vertices $6,7,2$. This proves Theorem 1.

## Verification and scope
The proof does not require a computer. The accompanying [`verify.py`](verify.py) independently generates oriented face gluings. It labels a first face $0123$, crosses the lexicographically first unpaired directed edge at each step, and labels new vertices in order of appearance. The dual graph is connected, so this reaches every face. It enforces distinct directed edges, Lemma 2's restriction on common triples, and minimum degree three. Before identifying equivalent lists this gives no lists for $n=7$ and eleven rooted lists for $n=8$.

For each list, the checker tests all choices of convex faces and reflex corners consistent with the internal diagonals, the local reflex restriction and four or more extreme vertices. For each face plane separately, it tries all side signs, permitting zero except at vertices of adjacent faces off their shared edge. In a convex quadrilateral the affine dependence has alternating signs; in a nonconvex one the reflex corner has the opposite sign from all others. Applying a plane functional to a dependence must therefore give terms of both signs or all zero. These necessary tests exclude all 5,288 remaining choices. No realizability assumption about a sign assignment enters the test.

The noncyclic quotient above is the square grid modulo the lattice generated by $(2,2)$ and $(2,-2)$. Its grid symmetries act transitively on flags, but distinct faces share a diagonal pair. Thus the general remark on flag transitivity in [1, Remark 3.6] cannot be applied without qualification to maps with such identifications.

## AI Usage
OpenAI Dot developed the proof, wrote the checker and drafted the note. Alexey Kravatskiy directs the OpenSmallProblems project and curates its results.

## References

1. B. Grünbaum and L. Szilassi, [Geometric realizations of special toroidal complexes](https://faculty.washington.edu/moishe/branko/BG277%20Toroidal%20complexes.pdf), *Contributions to Discrete Mathematics* 4 (2009), no. 1, 21–39. [doi:10.55016/ojs/cdm.v4i1.61986](https://doi.org/10.55016/ojs/cdm.v4i1.61986).
2. A. Kravatskiy, [Quadrilateral tori with ten and eleven faces](https://github.com/alexlegeartis/OpenSmallProblems/tree/173ac8e802b51306aac46c1c7183b57248099218/results/discrete-geometry/szilassi-quadrilateral-tori), OpenSmallProblems (2026).
