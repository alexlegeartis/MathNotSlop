# How Many Convex Quadrilaterals Can Form a Torus?

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

Grünbaum and Szilassi conjectured that a polyhedral torus with convex quadrilateral faces cannot have ten or eleven faces. We prove that ten is impossible and give rational coordinates for an eleven-face example. Together with their existence theorem for the other sizes, this gives the exact spectrum: nine or any integer at least eleven.

## The question
We use the conventions of Grünbaum and Szilassi [1, pp. 21–25]. The surface is an embedded polyhedral torus in $\mathbb{R}^3$. Each face is a convex planar quadrilateral with no straight angles. The faces around a vertex form one cycle; adjacent faces share an edge and are not coplanar. Two distinct faces may meet only in a common vertex or a common edge. This last condition excludes *overarching* faces, whose intersection has more than one connected component. In fact, two convex faces cannot have disconnected intersection.

**Theorem 1.** A torus of this kind exists with $F$ faces if and only if $F=9$ or $F\ge11$.

Grünbaum and Szilassi established existence for $F=9$ and $F\ge12$ in Proposition 3.1 and conjectured nonexistence for $F=10,11$ in Conjecture 3.2. Their Proposition 3.3 allows overarching faces. We resolve the two cases in Conjecture 3.2 and give the elementary lower bound for the convex case. A different question, posed by Szilassi in 1986 [2, Sec. 3], requires degree four at every vertex but permits nonconvex faces. The eleven-face example below has vertices of degrees three, four and five.

## Why ten faces are impossible
Let $V$ and $E$ denote the numbers of vertices and edges. Since $2E=4F$ and $V-E+F=0$, we have $V=F$ and the average vertex degree is four. A vertex of degree $d$ sees $d$ edge neighbors and $d$ opposite corners in its incident faces. All $2d$ vertices are distinct: the relative interior of each diagonal lies in the interior of its own face and can meet neither an edge nor another face. Thus $2d\le V-1$. In particular $V\ge9$, and if $V=10$ every degree is four.

**Lemma 2.** Up to relabeling, a ten-face torus of this kind has the following faces, with indices taken modulo ten:

$$
 Q_i=(i,\ i+1,\ i+4,\ i+3).
$$

*Proof.* Give each abstract face the metric of a unit square, independently of its shape in space. This defines a flat metric: two squares meet along every edge and four around every vertex. The universal cover is the Euclidean plane tiled by unit squares. Indeed, developing the squares across their sides gives a local isometry to the plane, independent of the chosen path since the cover is simply connected and the angle at each vertex is $2\pi$. Completeness, inherited from the compact surface, allows straight segments to lift indefinitely, so the development is a covering of the plane and hence an isometry.

Each nonidentity deck transformation is an orientation-preserving plane isometry without fixed points. Thus the deck transformations are translations by elements of a sublattice $\Lambda\subset\mathbb{Z}^2$. The quotient $\mathbb{Z}^2/\Lambda$ has ten elements, one for each vertex, and is cyclic. The two unit steps generate it, and their nine combinations with coefficients in $\{-1,0,1\}$ are distinct by the neighbor count above. Neither step has order one or two. Both cannot have order five, since then they would not generate. Choose a generating step as $1$ and reverse the other if needed, writing it as $b\in\{1,2,3,4,5\}$. The nine combinations exclude $1,2,5$ and also $4$ since $2\cdot4\equiv-2\pmod{10}$. Thus $b=3$. ∎

**Lemma 3.** In a realization by convex quadrilaterals, all six vertices outside any face $Q_i$ would lie strictly on one side of its plane.

*Proof.* Consider $Q_0=(0,1,4,3)$. A neighboring face has both vertices off the shared edge on the same strict side of the plane of $Q_0$, by convexity and noncoplanarity. The neighbors $Q_1,Q_9$ give the pairs $(2,5)$ and $(9,2)$; hence $2,5,9$ are on the same side. Likewise $Q_3,Q_7$ give $(6,7)$ and $(7,8)$, so $6,7,8$ are on the same side.

If the two groups were on different sides, the plane would strictly separate the two diagonals of $Q_5=(5,6,9,8)$. This is impossible: the diagonals of a convex quadrilateral intersect. Cyclic relabeling proves the assertion for every $Q_i$. ∎

Every face would therefore lie on the boundary of the three-dimensional convex hull of the vertices. That boundary is a sphere, and by invariance of domain the embedded torus would be open in it. It would also be closed by compactness, an impossibility.

## An eleven-face torus
Row $P_i=(a,b,c,w)$ represents the point $(a/w,b/w,c/w)$. The face $F_i$ is given by a cyclic list of vertex labels. The final column gives the link of vertex $i$ in cyclic order.

$$
\begin{array}{c|rrrr|c|c}
 i&a&b&c&w& F_i&\text{link of }i\\ \hline
0&108&7&14&10&(10,0,1,2)&(1,9,10)\\
1&-13&15&1&9&(10,2,3,4)&(0,2,7)\\
2&0&1&0&2&(10,4,5,6)&(1,10,3,6)\\
3&-1&1&1&2&(10,6,7,8)&(2,4,7,5)\\
4&0&0&1&1&(10,8,9,0)&(3,10,5,9)\\
5&-1&0&1&3&(1,0,9,7)&(3,8,4,6)\\
6&0&0&0&3&(2,1,7,6)&(2,5,10,7)\\
7&-13&-1&1&1&(3,2,6,5)&(1,6,8,3,9)\\
8&-5&-1&1&3&(4,3,7,9)&(5,7,10,9)\\
9&-11&-3&7&5&(7,3,5,8)&(0,7,4,8)\\
10&1&0&0&1&(5,4,9,8)&(0,8,6,4,2)
\end{array}
$$

The face lists give 22 edges, each traversed once in each direction. The graph is connected and the links are single cycles. No pair of lists has more than two common labels, and any two common labels are consecutive in both. Thus the lists define a connected closed orientable surface of Euler characteristic $11-22+11=0$, hence a torus.

**Lemma 4.** All eleven faces are strictly convex quadrilaterals in distinct planes.

*Proof.* The table below gives, for $F_i=(a,b,c,d)$, a plane row $L_i$, positive weights $(r,s,t,u)$ and the set $S_i$ of labels on its positive side. Direct multiplication gives

$$
 rP_a+tP_c=sP_b+uP_d,\qquad
 L_iP_j^{\mathsf{T}}
 \begin{cases}
 =0 & j\in F_i,\\
 >0 & j\in S_i,\\
 <0 & \text{otherwise}.
 \end{cases}
$$

$$
\begin{array}{c|rrrr|c|l}
 i &&L_i&&&(r,s,t,u)& S_i\\ \hline
0&1&2&-8&-1&(290,1,14,203)&\varnothing\\
1&-1&-2&-1&1&(1,1,1,1)&5,6,7,8,9\\
2&0&1&0&0&(1,1,1,1)&0,1,2,3\\
3&0&-1&-1&0&(8,2,1,1)&\varnothing\\
4&1&-10&-2&-1&(208,91,21,4)&\varnothing\\
5&-1&10&17&-20&(13,32,116,377)&\varnothing\\
6&-1&0&-13&0&(16,1,1,8)&\varnothing\\
7&1&0&1&0&(1,1,1,1)&0,4,10\\
8&1&-13&-14&14&(8,2,1,1)&2,5,6,8,10\\
9&1&-4&13&-4&(1,2,4,3)&0,4,9\\
10&-2&8&1&-1&(4,8,1,3)&1,2,3,7
\end{array}
$$

Dividing the common row by its positive last coordinate shows that the two open diagonals meet. No face is collinear: a plane of a neighbor through a shared edge would then contain its other two vertices, contradicting the sign table. The two diagonals therefore cross properly, giving strict convexity. The same table distinguishes all face planes. ∎

**Lemma 5.** The faces meet exactly as prescribed by the lists.

*Proof.* If all vertices of $F_j$ outside $F_i$ lie strictly on the same side of the plane of $F_i$, the intersection is the convex hull of their shared vertices, possibly empty. The sign table gives this test in at least one order for 53 of the 55 pairs.

The exceptions are $(F_2,F_9)$ and $(F_7,F_{10})$. For these use, respectively, the two affine functions

$$
 3x-3y+1,\qquad x+2y-2z+1.
$$

In each pair the function vanishes at the shared vertex $5$ and is strictly positive on the three other vertices of the first face and strictly negative on the three others of the second. Hence the faces meet only at vertex $5$. ∎

This gives an embedding and completes the proof of Theorem 1. The accompanying [`verify.py`](verify.py) checks the incidence and sign tables using integers. Independently it subdivides each face by a diagonal and separates every pair of triangles by summing suitable signed determinants.

## AI Usage
OpenAI Dot found the construction, developed the proof, wrote the checker and drafted the note. Alexey Kravatskiy directs the OpenSmallProblems project and curates its results.

## References

1. B. Grünbaum and L. Szilassi, [Geometric realizations of special toroidal complexes](https://faculty.washington.edu/moishe/branko/BG277%20Toroidal%20complexes.pdf), *Contributions to Discrete Mathematics* 4 (2009), no. 1, 21–39. [doi:10.55016/ojs/cdm.v4i1.61986](https://doi.org/10.55016/ojs/cdm.v4i1.61986).
2. L. Szilassi, [Regular Toroids](https://upcommons.upc.edu/server/api/core/bitstreams/28a0151b-bc99-4b71-b496-e342af1dbb25/content#page=6), *Structural Topology* 13 (1986), 69–80.
