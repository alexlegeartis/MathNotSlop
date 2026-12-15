# Embedded Hexagonal Tori with Every Number of Faces from Seven Onwards

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

There is an embedded polyhedral torus in three-space with $N$ planar hexagons, no coplanar faces and no disconnected face intersections if and only if $N\ge7$. Three small examples suffice. Each contains a belt of three faces that can be cut at staggered heights. Tilting the resulting pieces produces any additional multiple of three faces, without flat corners or self-intersections. The construction gives rational coordinates with $O(\log N)$ bits per coordinate.

## Face numbers

We follow Grünbaum and Szilassi [1, pp. 21–22]. An *acoptic* torus is an embedded toroidal polyhedral surface with simple planar polygonal faces, no straight angles and no coplanar adjacent faces. Each component of a pairwise intersection is a common edge or vertex. Faces whose intersection is disconnected are called *overarching*.

**Theorem 1.** For every integer $N\ge7$ there is an acoptic torus with $N$ hexagons in pairwise distinct planes. Any two faces are disjoint or meet in just one common edge, including its endpoints. The vertices can be chosen rational with $O(\log N)$ bits per coordinate. No smaller number of hexagons is possible without overarching faces.

The lower bound is immediate: a hexagon needs six different neighbors. Proposition 5.1 of [1] supplies seven and products of two integers at least three. Conjecture 5.3 there asks about twice a prime and proposes exclusions at eight and at primes. The authors already report counterexamples at eight and eleven on p. 35, and Szilassi [2] discusses the small sizes through fifteen. Our result gives the full spectrum, including all primes from seven and all doubles of primes from five. We construct one map per size, not every combinatorial type. We do not require all faces to be L-shaped.

For $n\ge7$, label the faces modulo $n$. The vertices are the triples

$$
T_n(r,h)=\{r,r+h,r+3\},\qquad r\in\mathbb{Z}/n\mathbb{Z},\quad h=1,2.
$$

The six neighbors of face $i$ occur in cyclic order

$$
L_i=i+(1,3,2,-1,-3,-2).
$$

A corner is $i$ together with two consecutive entries of $L_i$. This is the dual of the square grid triangulated along the diagonals of slope one and quotiented by $(u,v)\mapsto u+2v\bmod n$. More precisely the period lattice is the kernel of this map. The three grid steps $(1,0),(1,1),(0,1)$ give the labels $1,3,2$. The six steps including opposites give distinct nonzero labels, so the quotient is a torus with the stated dual incidence map. Each face pair occurs on at most one edge, and every pair through a vertex shares an edge.

## Three starting tori

An entry $(a,b,c,d)$ stands for the plane $f_i=ax+by+cz-d=0$. Each vertex is the unique intersection of the three indicated planes.

$$
\begin{array}{c|r|r|r}
i& n=7 & n=8 & n=9\\\hline
0&(0,4,1,24)&(0,4,1,12)&(6,-11,4,5)\\
1&(2,0,1,-24)&(-2,0,-1,12)&(-11,-6,1,3)\\
2&(5,-5,7,-42)&(-1,1,-1,5)&(4,11,-2,3)\\
3&(-5,5,7,-42)&(0,0,-1,9)&(0,-1,-1,1)\\
4&(-2,0,1,-24)&(-1,1,1,-5)&(-4,-5,-5,5)\\
5&(0,4,-1,-24)&(2,0,-1,12)&(2,5,-5,5)\\
6&(0,0,-1,-4)&(0,-4,1,12)&(1,-1,1,1)\\
7&-&(0,0,-1,-2)&(-1,0,1,1)\\
8&-&-&(1,2,1,1)
\end{array}
$$

The first column uses the face order of Table 3 of [1]. The second uses McCooey's eight-face model [3], with the face list numbered from zero and reordered as $0,4,7,5,6,2,1,3$. It is not the eight-face model with overarching faces in Figure 20 of [1]. The third uses the example of [4] in order $8,7,6,4,3,5,2,1,0$. All checks below use just the displayed planes.

**Lemma 2.** Each column realizes its map as an embedded surface. In the slab $-1/10\le z\le0$, each horizontal slice of faces $0,1,2$ consists of the three sides of a nondegenerate triangle. No third face plane passes through any point of the three shared edges in this slab.

*Proof.* Here are details of the finite verification, implemented in [`verify.py`](verify.py) using rational arithmetic. Each of the $2n$ prescribed triples has independent normals, the points are distinct, and substitution in the other $n-3$ equations gives no zeros. In each face, for every nonadjacent pair of sides, the endpoints of one lie strictly on the same side of the line of the other. These are $9n$ planar tests, using the sign of the cross product dotted with the plane normal. Thus each face is simple; independence excludes straight angles.

For each edge $[A,B]$ and each other plane $f=0$ with $f(A)f(B)<0$, test

$$
\frac{f(A)B-f(B)A}{f(A)-f(B)}
$$

for membership in the corresponding closed hexagon. Project away a coordinate with nonzero normal coefficient and use the odd-even ray test, counting the boundary as inside. The counts are as follows. The last two columns give the minimum height for $T_n(r,h)$ with $r=-3,-2,-1$ and the maximum height for $r=0,1,2$, respectively.

$$
\begin{array}{c|rr|rr}
n&\text{crossings tested}&\text{inside}&\min z&\max z\\\hline
7&10&0&4&-6\\
8&12&0&2&-5\\
9&12&0&13/72&-28/69
\end{array}
$$

This suffices: two different planes meet at most in a line. On that line any intersection beyond a prescribed shared edge would have an extreme point outside that edge and on the boundary of a face. Such a point cannot be a vertex by the substitution test, nor an interior point of a side by the crossing test. The same reasoning excludes contact between nonneighbors.

From the height columns and the order $L_i$, each of faces $0,1,2$ has precisely two sides crossing the slab, the two shared with the other members of the triple. At every level the joining segment is therefore an interior chord apart from its endpoints. The three segments form a triangle by embeddedness. On each crossing edge every third plane form has the same strict sign at heights $0$ and $-1/10$, as checked by substitution at these two levels. This proves the final assertion. ∎

## Staggered cuts

Write $N=n+3k$ with $n\in\{7,8,9\}$. The case $k=0$ is done. For $k\ge1$, put

$$
D=10(3k+1),\qquad z_q=-(q+1)/D,\qquad 0\le q<3k.
$$

At height $z_q$ cut only the face $i=q\bmod 3$ along the chord of Lemma 2. The levels are distinct. Record every chord endpoint as a vertex on both sides of the old edge, even where the neighboring face still has a straight angle.

**Lemma 3.** The subdivided surface has exactly the incidence map $T_N$.

*Proof.* Label the pieces of face $i=0,1,2$ in descending height order by $i,i+3,\ldots,i+3k$. Outside the belt replace each old label $i\ge3$ by $i+3k$. Immediately above cut $q$, the three active labels are $q,q+1,q+2$: the cut replaces $q$ by $q+3$. The two new vertices therefore have labels

$$
\{q,q+1,q+3\},\qquad\{q,q+2,q+3\}.
$$

Each is a genuine three-face junction, although it has a flat angle in one face for the moment. The original vertices with $r=0,\ldots,n-4$ become $T_N(r+3k,h)$: any occurrence of $0,1,2$ in them is below the cuts. The three remaining values $r=-3,-2,-1$ give $T_N(r,h)$ because any occurrence of $0,1,2$ there is above the cuts. Thus every required triple occurs once.

Along each old edge between two of the three faces the labels change successively at distinct chord endpoints. Elsewhere the old edges are uncut. Each side has two endpoint triples sharing its two labels, and each face pair occurs in precisely two triples if it occurs at all. Hence the triples also determine all side incidences. ∎

## Tilting the pieces

Use the following plane for the piece labeled $3j+i$, where $i=0,1,2$ and $0\le j\le k$:

$$
f_{i,j}=f_i+t\sum_{s=0}^{j-1}(z-z_{3s+i})=0.
$$

Keep the other planes fixed. Adjacent versions of one plane meet exactly at the designated height because their difference is $t(z-z_{3j+i})$. We use the explicit rational value

$$
R=1000000D^3,\qquad t=\frac{1}{1000kR^4}.
$$

At an original vertex solve the three incident equations. At a chord endpoint replace one of the two equations of the same family by the level equation $z=z_q$, an equivalent system for $t\ne0$. These systems are nonsingular at $t=0$: the original vertices are transverse, and the cut edges cross the horizontal levels. The solutions at zero are exactly the marked vertices of the subdivision.

**Lemma 4.** Let a finite embedded triangulation in three-space have integer homogeneous vertex vectors with positive last coordinate and all entries of absolute value at most $R$, where $R\ge1$. If each homogeneous entry changes by less than $1/(100R^3)$, the new vertex positions still give an embedding.

*Proof.* Take two simplices with disjoint vertex sets. They are compact disjoint convex sets, so there is a linear form $a$ on homogeneous vectors with $a\cdot v\ge1$ on the vertices of the first and $-a\cdot v\ge1$ on those of the second. Write these inequalities as $Ba\ge\mathbf{1}$. Keep a maximal independent set of columns of $B$; the attainable column space is unchanged. In these $r\le4$ variables a feasible point with $r$ independent tight rows exists. Indeed, while the tight rows have smaller rank, move along their common nullspace in a direction decreasing some slack until a new independent row becomes tight. Full column rank guarantees such a direction.

Cramer's rule and multiplication by the absolute determinant now give an integer separating form with each coefficient bounded by $r!R^{r-1}\le24R^3$. Its values change by less than $4\cdot24/100<1$, preserving the strict signs. Last coordinates stay positive, so simplices with disjoint vertex sets remain disjoint.

If two different points of the abstract triangulation had the same image, subtract common barycentric weights from their two convex combinations. Renormalizing the two remaining equal positive masses gives an intersection of simplices with disjoint vertex sets. This contradiction proves injectivity, including nondegeneracy of the triangles. ∎

*Proof of Theorem 1.* Triangulate every polygon of the subdivision at $t=0$ using its marked vertices. To include a flat corner, first omit it, then split the triangle on its side by joining the corner to the opposite vertex. This gives a finite embedded triangulation without new vertices.

Multiply each three-equation system above by $D$. At $t=0$ the entries of the augmented matrix are integers of absolute value at most $42D$. Each entry changes by at most $Dkt$ since $|z_q|<1$. Use the three numerator determinants and the denominator determinant of Cramer's rule as homogeneous coordinates, choosing a common sign per vertex to make the initial denominator positive. Initially their absolute values are at most $6(42D)^3<R$. Each determinant changes by at most

$$
18(43D)^2 Dkt<Rkt=\frac{1}{1000R^3}
$$

by expanding its six products and changing one factor at a time. The denominators therefore remain nonzero, and Lemma 4 proves embeddedness.

Each triangulated piece remains in its assigned plane, and the incident normals at every corner are independent: at a new vertex this follows by subtracting the two equations from one family and dividing by $t$. Thus no straight angles remain. Planes from a single family have different $z$ coefficients and the same nonzero horizontal normal component. Different original planes remain distinct: a nonzero integer two-row minor at $t=0$ in the scaled equations changes by at most $4(43D)Dkt<1$. Lemma 3 now gives the desired hexagons and pairwise incidences.

For completeness, no vertex lies on an unintended face plane. For planes from an originally nonincident family this follows from Lemma 2, including its slab check. Indeed, the initial nonzero integer evaluation of the scaled plane on the homogeneous vertex changes by at most $176DRkt<1$. For two pieces of the same family, subtract their equations. At a vertex of piece $j$ the height lies between its two cut levels, allowing the unbounded end intervals for the first and last pieces. For new vertices this follows from the exact level equation; old vertices retain their strict side of the slab by the same evaluation bound for the two slab planes. Every summand in the difference then has the same weak sign. Equality requires a single summand vanishing at the common cut, precisely a prescribed incidence.

Finally the common denominator of the scaled plane entries divides $1000kR^4$. The three-by-three determinants therefore have numerators and denominators bounded by polynomials in $N$. This proves the bit bound and finishes the construction. ∎

## AI Usage
OpenAI Dot developed the construction, checked the starting examples, wrote the verifier and drafted the note. Alexey Kravatskiy directs the OpenSmallProblems project and curates its results.

## References

1. B. Grünbaum and L. Szilassi, [Geometric realizations of special toroidal complexes](https://faculty.washington.edu/moishe/branko/BG277%20Toroidal%20complexes.pdf), *Contributions to Discrete Mathematics* 4 (2009), no. 1, 21–39. [doi:10.55016/ojs/cdm.v4i1.61986](https://doi.org/10.55016/ojs/cdm.v4i1.61986).
2. L. Szilassi, [Locally and globally regular toroids with less than 16 hexagonal faces](https://archive.bridgesmathart.org/2010/bridges2010-511.pdf), *Bridges 2010: Mathematics, Music, Art, Architecture, Culture*, 511–512.
3. D. I. McCooey, [Regular hexagonal toroid with 8 faces (version 1)](https://dmccooey.com/polyhedra/RegularHexagonalToroid8_1.txt), *Visual Polyhedra*, coordinate and face data.
4. A. Kravatskiy, [A hexagonal torus with four nonconvex faces](https://github.com/alexlegeartis/OpenSmallProblems/tree/main/results/discrete-geometry/four-nonconvex-hexagons), *OpenSmallProblems*, 2026.
