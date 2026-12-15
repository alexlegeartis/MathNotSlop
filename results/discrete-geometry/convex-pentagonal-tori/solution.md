# The Face Numbers of Tori with Convex Pentagonal Faces

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

An embedded polyhedral torus in three-space with $F$ faces, all convex pentagons, exists if and only if $F$ is even and $F\ge 12$. This settles both parts of Conjecture 4.2 of Grünbaum and Szilassi. Fourteen faces are possible, contrary to the conjecture: we join two nested convex polyhedra along the rims of their common triangular caps. To rule out ten faces, we enumerate six combinatorial types and show that each would have positive angular defect at every vertex.

## The spectrum

We use the conventions of Grünbaum and Szilassi [1, pp. 21–22]. The faces are convex planar pentagons without straight angles. At each vertex the incident faces form one circuit of length at least three. Adjacent faces are not coplanar. The torus is *acoptic*: each component of the intersection of two distinct faces is a vertex or an edge of both. Here any such intersection is connected by convexity.

**Theorem 1.** The possible numbers of faces of such tori in $\mathbb{R}^3$ are exactly $12,14,16,18,\ldots$.

Grünbaum and Szilassi [1, Proposition 4.1, pp. 25, 27] construct every even number from twelve on, with fourteen left open. Their paired trapezohedra give $4p$ faces for $p\ge 3$, including twelve. Their chain construction gives eighteen by taking $p=q=3$ in $2pq$; attaching a pentagonal dodecahedron adds ten, giving $4p+10$ for $p\ge 3$. These cover all the required cases except fourteen. They conjecture that neither fourteen nor fewer than twelve are possible [1, Conjecture 4.2, p. 27]. We treat these two questions in turn.

## Fourteen faces

Use two convex polytopes $P,Q$. In the table a row $(a,b,c,d)$ denotes $ax+by+cz\le d$. A dash means that the inequality is absent.

$$
\begin{array}{c|rrrr|rrrr}
i&P_a&P_b&P_c&P_d&Q_a&Q_b&Q_c&Q_d\\ \hline
0&-4&0&2&3&-12&0&1&4\\
1&1&-2&2&3&1&-2&1&2\\
2&1&2&2&3&1&2&1&2\\
3&0&0&1&1&0&0&1&1\\
4&-5&2&0&3&-&-&-&-\\
5&-4&-1&-2&3&-8&-2&-1&3\\
6&0&0&-1&1&0&0&-1&1\\
7&1&-1&-2&3&3&-3&-1&4\\
8&-5&-2&0&3&-&-&-&-\\
9&1&3&-2&3&5&15&-2&7
\end{array}
$$

Both contain the origin strictly. They are bounded: rows $3,6$ bound $z$, and the horizontal parts of the first three normals positively span the horizontal plane.

Label each vertex by the set of its tight rows. On the caps $z=\pm1$ both polytopes have exactly these vertices:

$$
\begin{array}{c|rrr|c|rrr}
013&-1/4&-5/8&1&567&0&-1&-1\\
023&-1/4&5/8&1&569&-4/11&5/11&-1\\
123&1&0&1&679&1&0&-1
\end{array}
$$

The remaining vertex labels are

$$
\begin{array}{c|lllllllll}
P&018&024&048&1279&178&249&458&459&578\\
Q&015&029&059&127&157&279
\end{array}
$$

For the six vertices of $Q$ in the last row, the minimum slack $d-ax-by-cz$ over all rows of $P$ is, respectively,

$$
1/11,\quad 21/233,\quad 5/338,\quad 1/2,\quad 8/17,\quad 46/83.
$$

To verify the tables, intersect each triple of planes with independent normals by Cramer's rule, discard points violating any row, and record all equalities at the distinct points retained. This uses $\binom{10}{3}+\binom{8}{3}=176$ triples and is exhaustive since the tight normals at a vertex span three-space. The accompanying [`verify.py`](verify.py) does this in rational arithmetic.

Each non-cap row occurs in five vertex labels, so its facet is a convex pentagon. No three of those vertices are collinear, since they are extreme points. The fourteen lateral planes are distinct.

The common cap vertices and the positive slacks imply $Q\subset P$. In fact $\partial P\cap\partial Q$ consists precisely of the two closed caps. Indeed, express a common point as a convex combination of vertices of $Q$. On a supporting facet of $P$ through the point, every vertex with positive coefficient must be tight. Such vertices belong to the caps, and no facet of $P$ meets both caps, by the vertex labels. So the point lies in a single cap.

Delete the relative interiors of the caps from each boundary. The remaining annuli meet precisely along the two triangular rims. In both polytopes the same three edges of each triangle are present without subdivisions, and each lateral facet meets at most one triangle, along an edge or not at all. Thus the annuli give an embedded acoptic surface, with a single circuit at each seam vertex since two link intervals join at their endpoints. Orient the outer annulus outwards and the inner one inwards. The boundary orientations cancel. With $15+12-6=21$ vertices, $35$ edges and $8+6=14$ faces, the connected closed orientable surface is a torus.

## The six candidates with ten faces

Write $V,E,F$ for the vertex, edge and face numbers. By Euler's formula and edge counting, $2E=5F$ and $V=3F/2$. Thus $F$ is even, and the average degree is $10/3$. A degree-$d$ vertex has $3d$ distinct other vertices in its incident faces: $d$ neighbors and two diagonal partners per face. The latter are distinct and are not neighbors, since a face diagonal has its open segment in the relative interior. Some vertex has degree at least four, so $V\ge 13$ and $F\ge 10$.

If $F=10$, we have $V=15$, $E=25$ and every degree is at most four. There are ten vertices of degree three and five of degree four.

**Lemma 2.** Any such ten-face example has, up to relabeling, one of the following lists of faces $H_0,\ldots,H_9$. Each word is a cyclic vertex list, using $a,b,c,d,e$ for $10,\ldots,14$.

$$
\begin{array}{c|llllllllll}
&0&1&2&3&4&5&6&7&8&9\\\hline
A&04321&01765&05984&12ba7&23dcb&3467d&48ea6&56ab9&7aecd&89bce\\
B&04321&01765&05984&12ba7&23dcb&3467d&48bc6&56ce9&7aecd&89eab\\
C&04321&01765&05984&12897&23ba8&34dcb&48aed&56bc9&67eab&79cde\\
D&04321&01765&05984&12a87&23cba&34edc&48abe&56bc9&67deb&789cd\\
E&04321&01765&05984&12a87&23b9a&34dcb&48aed&56ea9&67cde&789bc\\
F&04321&01765&05984&12a87&236ba&34edc&3c956&48abe&67deb&789cd
\end{array}
$$

*Proof.* Enumerate the dual map, orienting the faces consistently. It has ten vertices of degree five, ten triangles and five quadrangles. Its graph is simple since two primal faces cannot share two different edges. A diagonal pair of a dual quadrangle represents two primal faces meeting only at a vertex. Thus it can neither be an edge nor recur as a diagonal pair.

Root at a dual vertex $0$ incident to a maximum number $k$ of quadrangles. We have $2\le k\le 4$: the average is two, and the five neighbors and $k$ opposite labels must be distinct. Label the neighbors $1,\ldots,5$ cyclically. The sectors $S$ containing quadrangles are, up to rotation and reversal, the five patterns in the table below. Sector $i$ has face $(0,i,i^+)$ if triangular, with $i^+$ the cyclic successor; otherwise insert a new label between $i$ and $i^+$. Use $6,7,\ldots$ for these insertions in increasing sector order.

For clarity, here is the complete recursion used in [`verify.py`](verify.py). At each step take the missing reverse arcs of the current directed edges. Among them choose $(a,b)$ maximizing $(d_a+d_b,a,b)$ lexicographically, where $d_i$ counts faces so far incident to $i$. Attach $(a,b,x)$ or $(a,b,x,y)$ using all possible distinct labels, except that $0$ is already saturated and fresh labels are assigned in order of first appearance. Disallow repeated directed arcs and all violations of the diagonal rule above. Never exceed five faces or $k$ quadrangles at a vertex, or the prescribed total of either kind. If $t$ triangles and $q$ quadrangles remain, discard states with more than $3t+4q$ missing reverse arcs.

When no reverse arc is missing, require the prescribed totals and one five-cycle at each vertex link. A proper closed subcollection cannot occur in a completion because the face adjacency graph of the dual is connected. At every preceding step the face across the chosen arc in a putative completion is one of the branches, after renaming unseen vertices. This proves coverage.

To identify repetitions, start from each cyclically pointed triangle in either global orientation. Number its corners $0,1,2$, cross the lexicographically least directed edge still lacking a reverse, number fresh labels on arrival, and repeat. Use the least resulting list, starting each new face with the reverse arc. Equal lists can only identify relabelings. Reading the incident dual faces cyclically at each label gives the primal table. Before removing repetitions the output is

$$
\begin{array}{c|ccccc}
S&12&13&123&124&1234\\ \hline
\text{completions}&1&0&8&2&2\\
\text{types}&F&-&4A,2C,2E&2D&2B
\end{array}
$$
 ∎

## The obstruction to realization

Orient the primal faces consistently. Give each shared edge $ij$ the sign of the open side of the oriented plane of $H_i$ containing the vertices of $H_j$ off this edge. This sign is strict by convexity and noncoplanarity. It is symmetric: if $H_i$ traverses the edge from $u$ to $v$, and $w,z$ are off-edge points of $H_i,H_j$ respectively, then

$$
\det(v-u,w-u,z-u)=\det(u-v,z-v,w-v).
$$

**Lemma 3.** Every edge would have the same sign.

*Proof.* At a fixed $H_i$, merge the signs of $ij$ and $ik$ whenever $H_j,H_k$ have a common vertex outside $H_i$. That vertex determines both signs. Taking the transitive closure on the six rows gives one class of size $25$ in $A,B,C$. In $D,E$ it gives a class of size $24$ and the singleton $47$. In $F$ it gives a class of size $20$ and singletons

$$
05,\quad18,\quad27,\quad39,\quad46.
$$

These computations can also be checked by looping over each $i$ and each vertex $v\notin H_i$ and identifying all $ij$ with $v\in H_j$.

In each of $D,E,F$ take the four affinely independent vertices $0,1,2,5$: the first three are in $H_0$, whereas $5$ is off its plane in the adjacent face $H_1$. In affine coordinates write

$$
p_8=\lambda_0p_0+\lambda_1p_1+\lambda_2p_2+\lambda_5p_5,
\qquad \sum\lambda_i=1.
$$

Relative to the plane of $H_0$, vertices $5,8$ are strictly on the same side, both in $H_2$. Hence $\lambda_5>0$. Relative to $H_1$, vertices $2,8$ are on the same side, both in $H_3$, so $\lambda_2>0$. Relative to $H_2$, vertices $1,2$ are on the same side in $H_0$, while $0,5,8$ lie in the plane. Applying its affine equation gives $\lambda_1<0$. Relative to $H_3$, vertices $0,5$ are on the same side in $H_1$, while $1,2,8$ lie in the plane. Thus $\lambda_0<0$.

Consequently the open segment $p_2p_5$ meets the relative interior of triangle $p_0p_1p_8$: move the negative terms to the left and normalize the positive coefficients on each side. In the plane test for $H_4$, vertex $2$ is on the plane and vertices $0,1,8$ lie on a single strict side, using neighbors $H_0,H_3$ with common vertex $1$. Therefore $5$ lies on that side as well. This merges $47$ in $D,E$ or $46$ in $F$ with $40$, since $5$ lies in the corresponding neighbor.

In row $F$ the vertex permutation

$$
(0\,2\,b\,d\,9)(1\,a\,e\,c\,5)(4\,3\,6\,7\,8)
$$

acts on the face indices as $(0\,4\,8\,9\,2)(1\,3\,7\,5\,6)$, as the row verifies. It cycles through all five exceptional pairs. Apply the same argument with the labels permuted; no Euclidean symmetry is needed. ∎

*Conclusion of the proof of Theorem 1.* At a vertex, translate it to the origin and take the consecutive outgoing rays. Choose the signs of the incident face normals so that the neighboring faces point into their positive half-spaces, which Lemma 3 permits. For each incident face, *every* ray other than its two is on a neighboring face, because the degree is three or four. Its scalar product with the chosen normal is strictly positive.

The sum $h$ of these normals thus has positive scalar product with every ray. Intersect the rays with $h\cdot x=1$. Each consecutive pair spans a line with all other points strictly on one side, so the section is a convex polygon. Project radially to the unit sphere. The resulting spherical polygon lies in an open hemisphere, and the lengths of its minor arcs are the face angles at the vertex.

Its perimeter is strictly less than $2\pi$. Indeed, a uniformly random great circle meets a minor arc of length $\alpha$ with probability $\alpha/\pi$, by the angular measure of the normals separating the endpoints. Almost surely it meets the polygon boundary at most twice, since central projection takes it to a line in the section plane. It misses the polygon with positive probability, since even a small perturbation of the equator perpendicular to $h$ misses it. Summing the arc probabilities proves the strict bound.

Every vertex would therefore have angle sum less than $2\pi$. But the ten pentagons have total angle sum $10\cdot3\pi=15\cdot2\pi$, a contradiction. This excludes ten faces and completes the spectrum. ∎

## AI Usage
OpenAI Dot developed the proof, wrote the checker and drafted the note. Alexey Kravatskiy directs the OpenSmallProblems project and curates its results.

## References

1. B. Grünbaum and L. Szilassi, [Geometric realizations of special toroidal complexes](https://faculty.washington.edu/moishe/branko/BG277%20Toroidal%20complexes.pdf), *Contributions to Discrete Mathematics* 4 (2009), no. 1, 21–39. [doi:10.55016/ojs/cdm.v4i1.61986](https://doi.org/10.55016/ojs/cdm.v4i1.61986).
