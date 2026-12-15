# Hexagonal Tori of Kepler–Poinsot Type

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

For every $n\ge7$ we construct a torus with $n$ planar hexagonal faces in the sense of Conjecture 6.1 of Grünbaum and Szilassi. Even though the conjecture allows self-intersecting polygons, each face in the construction is simple, and distinct edges meet only at common endpoints. Different faces may pass through each other. A family of polar planes turns the simplicity condition into an order test on six labels, so a finite collection of permutations suffices for all $n$.

## A toroidal map and its polar realization

We use *Kepler–Poinsot type* as in Grünbaum and Szilassi [1, §6, p. 33]: intersections between faces and self-intersections of faces are allowed. The incidence map is a surface, with one circuit at each vertex, no straight angles and no coplanar adjacent faces. There is no requirement of Platonic symmetry as in the earlier terminology of Schulte and Wills [2, p. 156]. The torus refers to the map, not to the point set after identifying crossings.

**Theorem 1.** For every $n\ge7$ there is a rational realization of a toroidal map with $n$ simple planar hexagons, all in distinct planes. No two edges meet except at a prescribed common endpoint. No vertex lies on a nonincident face plane.

This implies Conjecture 6.1 of [1, p. 33]. It does not assert an embedding or even local injectivity. Polarity is a classical way of constructing hexagonal tori: see Szilassi [3, p. 460], and [4] for small embedded examples. Our use of permutations below gives a uniform simplicity test and a construction for every size.

Divide each square of the integer grid along the diagonal of slope one. For $b=2$, or $b=3$ when $n=13$, quotient by the lattice

$$
\{(u,v)\in\mathbb{Z}^2:u+bv\equiv0\pmod n\}.
$$

It has index $n$, and the vertex labels are $i=u+bv$ modulo $n$. The two types of triangles have labels

$$
(i,i+1,i+1+b),\qquad(i,i+b,i+1+b).
$$

The cyclic neighbors of $i$ are

$$
L_i=i+(1,1+b,b,-1,-1-b,-b).
$$

They are distinct and different from $i$ in all stated cases. Thus there are no loops or parallel edges, and each consecutive neighbor pair occurs once in the link. The quotient triangulates a torus. Its dual is a hexangulation with $n$ faces, $3n$ edges and $2n$ vertices, with three faces in one circuit at each vertex.

Assign to $i$ a point $p_i$ and its polar plane $\Pi_i:p_i\cdot X=1$. Require any three $p_i$ to be linearly independent and any four affinely independent. The first condition says in particular that the plane of each triangle of points misses the origin. The dual vertex of $ijk$ is the unique intersection of $\Pi_i,\Pi_j,\Pi_k$, namely

$$
X_{ijk}=\frac{p_j\times p_k+p_k\times p_i+p_i\times p_j}
{p_i\cdot(p_j\times p_k)}.
$$

No four planes concur. Hence these vertices are distinct and have exactly the prescribed incidences with planes. Join adjacent vertices by segments. The side of face $i$ corresponding to $j\in L_i$ lies on $\Pi_i\cap\Pi_j$. Consecutive sides are not collinear by independence of the three normals. Two edges with no common face cannot meet, since their intersection would lie in four planes. It remains only to prevent crossings within the individual hexagons.

## Reducing crossings to order

For distinct positive rationals $t_i$, take

$$
p_i=(t_i^{-1},t_i^{-2},t_i^{-3}),\qquad
\Pi_i:\ t_i^2 x+t_i y+z=t_i^3.
$$

Both independence conditions are Vandermonde determinants. Fix a face with parameter $t=t_i$. At the intersection with planes of parameters $a,c$, the three numbers $t,a,c$ are the roots of $s^3-xs^2-ys-z$. Thus in affine coordinates on this face we have

$$
U=x-t=a+c,\qquad W=-y-tU=ac.
$$

The side indexed by $a$ lies on $W=aU-a^2$.

**Lemma 2.** Write $a_0,\ldots,a_5$ for the six parameters in the order $L_i$, with subscripts read modulo six. Nonadjacent sides $r,s$ cross exactly when both tests hold:

$$
\begin{aligned}
&(a_s-a_{r-1})(a_s-a_{r+1})<0,\\
&(a_r-a_{s-1})(a_r-a_{s+1})<0.
\end{aligned}
$$

*Proof.* Their lines intersect at $U=a_r+a_s$. On side $r$ the endpoints have coordinates $U=a_r+a_{r-1}$ and $U=a_r+a_{r+1}$. Thus the first test is exactly membership in that open side, and the second does the same for $s$. No equality is possible. ∎

## A finite list of words

A word is a permutation of the integers $0,\ldots,n-1$, with $a,\ldots,g$ denoting $10,\ldots,16$. Assign its letters in order to the cyclic labels $0,\ldots,n-1$, adding one to get positive parameters. For each row the last column counts the unordered nonadjacent side pairs for which exactly one test in Lemma 2 holds, out of $9n$ pairs. None pass both.

$$
\begin{array}{c|c|l|r}
n&b&\text{word}&\text{one test}\\\hline
9&2&\mathtt{038715462}&42\\
10&2&\mathtt{0498153672}&52\\
11&2&\mathtt{07a91824653}&62\\
12&2&\mathtt{06ba18453792}&62\\
13&3&\mathtt{0169c8742b3a5}&72\\
14&2&\mathtt{08db395647a2c1}&80\\
15&2&\mathtt{0aed1c278365b94}&82\\
16&2&\mathtt{0cfe3d689b712a54}&90\\
17&2&\mathtt{09ge5a7864b3cd2f1}&100
\end{array}
$$

The table is a finite certificate: for each $i$ read the letters at the six positions $L_i$, and apply the two inequalities for $0\le r<s<6$ with $2\le s-r\le4$. The accompanying [`verify.py`](verify.py) checks all rows this way and also directly from the planes.

**Lemma 3.** Any cyclic concatenation of the rows with $b=2$ admits distinct positive rational parameters passing the simplicity test in every face.

*Proof.* In every such row the first six entries have relative ranks $(0,2,5,4,1,3)$. By a strictly increasing change of parameters in each block, arrange that its first six values are $(1,3,6,5,2,4)$. Fill the gaps and the interval above $6$ by rationals in increasing order.

Every test for $b=2$ uses only positions in a window of seven consecutive letters. Such a window lies in one block or crosses one join. In the latter case it uses at most six initial entries of the next block, exactly the same values as in the cyclic continuation of the preceding block. So every window has distinct values and passes the same tests as before. Finally, break global ties by arbitrarily ordering equal values and replace all entries by their positive ranks. The strict order in every window is unchanged. ∎

Every integer from $18$ to $26$ is the sum of two available block lengths: use $9+(n-9)$ except for $22=11+11$. Adding blocks of length nine covers every larger integer. Together with the individual rows, this proves Theorem 1 for all $n\ge9$.

## Seven and eight faces

Use $b=2$. Here are the points $p_i$ for the two remaining cases:

$$
\begin{array}{c|rrr|rrr}
i&&n=7&&&n=8&\\\hline
0&-2&-3&0&3&4&-3\\
1&0&-2&-1&2&0&-3\\
2&-3&-2&-3&3&-4&2\\
3&-1&-1&2&-1&-4&-4\\
4&3&-2&-3&4&-3&4\\
5&0&1&-2&-1&-1&-3\\
6&-2&2&0&-3&-2&2\\
7&-&-&-&-1&0&3
\end{array}
$$

The minimum absolute determinants of three rows $p_i$ are $1,2$ respectively, and of four augmented rows $(p_i,1)$ are $1,1$. To check crossings let $j_r$ be entry $r$ of $L_i$ and $v_r=X_{i,j_r,j_{r+1}}$. The test for the line of side $s$ to meet the open side $r$ is

$$
(p_{j_s}\cdot v_{r-1}-1)(p_{j_s}\cdot v_r-1)<0.
$$

For each pair apply this also with $r,s$ interchanged. The results, again directly verifiable by [`verify.py`](verify.py), are

$$
\begin{array}{c|rrr}
n&\text{neither}&\text{exactly one}&\text{both}\\\hline
7&33&30&0\\
8&34&38&0
\end{array}
$$

Thus all faces are simple in these two cases as well. This completes the proof of Theorem 1.

## AI Usage
OpenAI Dot developed the construction, found the finite certificates, wrote the checker and drafted the note. Alexey Kravatskiy directs the OpenSmallProblems project and curates its results.

## References

1. B. Grünbaum and L. Szilassi, [Geometric realizations of special toroidal complexes](https://faculty.washington.edu/moishe/branko/BG277%20Toroidal%20complexes.pdf), *Contributions to Discrete Mathematics* 4 (2009), no. 1, 21–39. [doi:10.55016/ojs/cdm.v4i1.61986](https://doi.org/10.55016/ojs/cdm.v4i1.61986).
2. E. Schulte and J. M. Wills, [Kepler–Poinsot-type realizations of regular maps of Klein, Fricke, Gordan and Sherk](https://doi.org/10.4153/CMB-1987-023-9), *Canadian Mathematical Bulletin* 30 (1987), no. 2, 155–164.
3. L. Szilassi, [Some regular toroids](https://archive.bridgesmathart.org/2008/bridges2008-459.pdf), *Bridges 2008: Mathematics, Music, Art, Architecture, Culture*, 459–460.
4. L. Szilassi, [Locally and globally regular toroids with less than 16 hexagonal faces](https://archive.bridgesmathart.org/2010/bridges2010-511.pdf), *Bridges 2010: Mathematics, Music, Art, Architecture, Culture*, 511–512.
