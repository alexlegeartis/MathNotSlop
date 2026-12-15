# A Hexagonal Torus with Four Nonconvex Faces

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

Grünbaum and Szilassi conjectured that a polyhedral torus tiled by planar hexagons has at least six nonconvex faces. We give an embedded example with nine faces, only four of them nonconvex. A triangular tunnel passes through two vertices of a convex polytope. Its three edges meet the upper surface in just two faces, and likewise at the lower end.

## The example

We follow the conventions of Grünbaum and Szilassi [1, pp. 21–22]: polygons are simple and planar, with no straight angles; adjacent faces are not coplanar; the faces at a vertex form one circuit. For an *acoptic* surface, every connected component of a pairwise face intersection is a vertex or an edge of both faces.

**Theorem 1.** There is an acoptic hexangulation of the torus in $\mathbb{R}^3$ with five convex faces and four nonconvex faces. All face planes are distinct, and any two faces are disjoint or share exactly one edge.

This disproves Conjecture 5.7 of [1, p. 33]. The point is the number of nonconvex faces: nine-face hexangulations were already known [1, Proposition 5.1], and Szilassi considered realizations of all combinatorial types up to fifteen faces [2]. We do not determine the minimum number of nonconvex faces.

Each row $(a,b,c,d)$ below specifies the half-space $ax+by+cz\le d$. Let $P$ be the intersection of rows $0$ through $5$, let $T$ be the intersection of rows $6$ through $8$, and put $Q=P\cap T$. We keep the part of the boundary of $P$ outside the open tunnel, and the three tunnel walls inside $P$:

$$
M=(\partial P\setminus\operatorname{int}T)\cup(P\cap\partial T).
$$

$$
\begin{array}{c|rrrr}
i&a&b&c&d\\\hline
0&1&2&1&1\\
1&-1&0&1&1\\
2&1&-1&1&1\\
3&-4&-5&-5&5\\
4&0&-1&-1&1\\
5&2&5&-5&5\\\hline
6&4&11&-2&3\\
7&-11&-6&1&3\\
8&6&-11&4&5
\end{array}
$$

The origin satisfies all inequalities strictly. The horizontal parts of the normals in each triple $0,1,2$ and $3,4,5$ positively span the plane. These triples give $z\le1$ and $z\ge-1$, respectively, and then bound $x,y$. All nine planes are distinct.

Label a vertex by the indices of its tight rows. Here are the complete vertex lists:

$$
\begin{array}{c|l}
P&012,\ 015,\ 025,\ 123,\ 135,\ 234,\ 245,\ 345\\
Q&012,\ 017,\ 028,\ 067,\ 068,\ 128,\ 178,\ 345,\ 347,\ 356,\ 367,\ 456,\ 468,\ 478
\end{array}
$$

These small tables can be checked by intersecting all triples of planes with independent normals and retaining exactly the points satisfying all inequalities of the relevant polytope. This is exhaustive since the tight normals at a vertex span three-space. Each row defines a facet, each vertex is simple, and pairs of labels sharing two indices are joined by an edge. The file [`verify.py`](verify.py) checks the tables using rational arithmetic.

## The two annuli

**Lemma 2.** The six facets of $Q$ in the original planes of $P$ form two disjoint closed disks on $\partial P$ and on $\partial Q$. The remaining portions of these two polyhedral spheres, including the rims of the disks, are embedded annuli meeting precisely along their two common boundary curves.

*Proof.* The facets in planes $0,1,2$ form the closed star of the vertex $012=(0,0,1)$ on $\partial Q$. They are three convex polygons glued along the three edges from that vertex, hence form a disk. The same holds for $3,4,5$ about $345=(0,0,-1)$. The two disks are disjoint: a facet from one and a facet from the other have no common vertex, so as faces of a convex polytope they cannot intersect.

Their union is exactly $\partial P\cap Q=\partial P\cap\partial Q$, since a point of $Q$ lies on $\partial P$ precisely when one of the first six rows is tight. On each disk the rim consists of the edges incident with a tunnel wall. Every point off the rim satisfies the three tunnel inequalities strictly, including both apices. Consequently the same disks lie on $\partial P$, with the same two rims. In particular the interiors in either sphere agree: locally away from the rims the two boundaries coincide, and at a rim a wall cuts the old facet or edge transversely, since the tight normals there are independent.

Deleting the two open disks from each sphere leaves an annulus. The first is $\partial P\setminus\operatorname{int}T$, the second is $P\cap\partial T$, and only their rims coincide. ∎

*Proof of Theorem 1.* To see the individual faces of the first annulus, each facet of $P$ contains exactly one of the two apices. Its intersection with $Q$ is a convex polygon containing that apex and meeting the original facet boundary exactly along initial segments of the two incident edges. Indeed the new points on old edges are

$$
017,\quad028,\quad128,\qquad347,\quad356,\quad456.
$$

Each is strictly between an apex and the other endpoint. No other old edge meets $Q$: both old indices would have to be tight together somewhere on $Q$, hence at a vertex in the table.
Thus in each old facet we replace the path through its apex by the complementary rim path in the same plane. Apart from its two endpoints that path is strictly inside the old facet. It leaves a single simple polygon. At each internal vertex of the new path its angle is $2\pi$ minus the angle of the removed convex polygon, hence reflex. The two endpoints have convex angles because the cut is transverse. The remaining old corners are unchanged.

The second annulus consists of the three convex wall facets of $Q$. Reading the two tables gives the following cyclic orders on $M$ (orientation can be reversed in any row).

$$
\begin{array}{c|cccccc|l}
i&&&\text{vertices}&&&&\text{reflex vertices}\\\hline
0&015&017&067&068&028&025&067,\ 068\\
1&015&017&178&128&123&135&178\\
2&025&028&128&123&234&245&-\\
3&123&135&356&367&347&234&367\\
4&234&245&456&468&478&347&468,\ 478\\
5&015&025&245&456&356&135&-\\
6&067&068&468&456&356&367&-\\
7&017&067&367&347&478&178&-\\
8&028&068&468&478&178&128&-
\end{array}
$$

Two old faces still intersect only in their common edge, possibly shortened at one end, or not at all. Two walls meet as facets of $Q$. An old face and a wall meet precisely in the intersection of the corresponding facets of $Q$, which is empty or one rim edge. Here in each simple three-polytope a pair of facets through a common vertex always shares an edge. There are therefore no extra contacts, and the rims have identical edge subdivisions in both annuli.

By Lemma 2, the union is a connected embedded closed surface. At a seam vertex the two intervals in the links of the annuli join to form a single circle. The outward orientations of $\partial P$ and $\partial Q$ agree on the removed disks, so reversing the wall annulus makes the two orientations compatible at both rims. The surface has $18$ vertices, $27$ edges and $9$ faces, hence Euler characteristic zero. It is a torus. Only the faces in planes $0,1,3,4$ are nonconvex, as claimed. ∎

## AI Usage
OpenAI Dot found the example, developed the proof, wrote the checker and drafted the note. Alexey Kravatskiy directs the OpenSmallProblems project and curates its results.

## References

1. B. Grünbaum and L. Szilassi, [Geometric realizations of special toroidal complexes](https://faculty.washington.edu/moishe/branko/BG277%20Toroidal%20complexes.pdf), *Contributions to Discrete Mathematics* 4 (2009), no. 1, 21–39. [doi:10.55016/ojs/cdm.v4i1.61986](https://doi.org/10.55016/ojs/cdm.v4i1.61986).
2. L. Szilassi, [Locally and globally regular toroids with less than 16 hexagonal faces](https://archive.bridgesmathart.org/2010/bridges2010-511.pdf), *Bridges 2010: Mathematics, Music, Art, Architecture, Culture*, 511–512.
