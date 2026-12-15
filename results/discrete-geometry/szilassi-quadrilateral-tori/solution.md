# Quadrilateral Tori with Ten and Eleven Faces

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

Szilassi asked whether a torus embedded in three-space can have ten or eleven planar quadrilateral faces with four faces meeting at every vertex. Both are possible. We give rational coordinates and verify embeddedness by separating every pair of triangles of a subdivision using integer determinants.

## The two tori
In Szilassi's terminology, a regular toroid of class $T_2$ is an embedded polyhedral torus of type $\{4,4\}$. Its faces must be simple planar quadrilaterals but need not be convex or congruent. Rotating a polygon about a suitable axis gives examples with $pq$ faces for $p,q\ge 3$. Szilassi asked specifically about ten and eleven faces in 1986 [1, Sec. 3, p. 74], and included both in a broader question in 2008 [2, p. 459].

**Theorem 1.** For $n=10$ and $n=11$, the cyclic lists

$$
 F_i=(i,\ i+1,\ i+4,\ i+3),\qquad i\in\mathbb{Z}/n\mathbb{Z},
$$

with the coordinates below, give an embedded torus with $n$ vertices, $2n$ straight edges and $n$ planar quadrilateral faces. Every vertex has degree four.

Each row $(a,b,c,d)$ denotes the point $(a/d,b/d,c/d)$. Use the column for the chosen $n$:

$$
\begin{array}{c|rrrr|rrrr}
 &&n=10&&&&n=11&&\\
 i &a&b&c&d&a&b&c&d\\ \hline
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

The combinatorics are those of the square grid modulo the translation lattice

$$
 \Lambda_n=\{(u,v)\in\mathbb{Z}^2:u+3v\equiv 0\pmod n\}.
$$

The quotient is a torus. Labeling by $u+3v$ gives exactly the faces above. The nine offsets $u+3v$ for $-1\le u,v\le 1$ are distinct modulo $n$. Thus the four squares at each vertex have the usual incidence pattern, with no unintended identifications.

## Verification of the embedding
Let $[i,j,k,l]$ denote the determinant of the four indicated rows, in order. Its sign agrees with the affine orientation determinant because the denominators are positive. The following finite checks are reproduced by the accompanying [`verify.py`](verify.py), which uses only integer arithmetic.

**Lemma 2.** The faces are simple planar quadrilaterals. No two lie in the same plane.

*Proof.* Among the $\binom n4$ determinants with increasing indices, exactly the $n$ face sets give zero. Every triple extends to a quadruple with nonzero determinant. For each $F_i$, choose the diagonal joining entries 0 and 2 for a bit 0, or entries 1 and 3 for a bit 1. In increasing order of $i$, the bits are

$$
 n=10:\quad 1100000110,\qquad n=11:\quad 01110110110 .
$$

Rotate the list to $(a,b,c,d)$ so that $ac$ is this diagonal. With $z$ the least label outside the face, substitution gives

$$
 [a,c,b,z]\,[a,c,d,z]<0
$$

in every case. Thus $b$ and $d$ lie on opposite sides of $ac$ in the face plane. The two triangles $abc$ and $acd$ form a disk with the prescribed simple boundary. ∎

**Lemma 3.** Any two triangles in these subdivisions meet precisely in the convex hull of their common vertices, with the empty hull interpreted as the empty set.

*Proof.* For a pair $A,B$ of triangles take their vertex labels together with the least label outside their union. For each increasing triple $i,j,k$ in this set, take both signs of the affine functional

$$
 f(x)=\det(P_i,P_j,P_k,(x_1,x_2,x_3,1)),
$$

where $P_i$ is the four-entry row. Keep the signed functionals that are nonnegative on $A$ and nonpositive on $B$. Sum the retained functionals. At a vertex $l$, multiplying a summand by its positive denominator gives $\pm[i,j,k,l]$.

The sum is zero on shared vertices. The integer checks give strict signs on every other vertex for all $\binom{20}{2}=190$ pairs when $n=10$ and all $\binom{22}{2}=231$ pairs when $n=11$. By affinity, any common point can use only shared vertices in a convex combination on either triangle. Conversely, the convex hull of those vertices lies in both. ∎

The resulting piecewise linear map of the subdivided torus into $\mathbb{R}^3$ is injective, hence an embedding by compactness. Removing the auxiliary diagonals recovers the original quadrilaterals. This proves Theorem 1.

## Finding the coordinates
The search used the face order to impose planarity before testing intersections. Start with the four homogeneous basis vectors $e_0,\ldots,e_3$. For $4\le j\le n-3$, choose $P_j$ as an integer combination of $P_{j-4},P_{j-3},P_{j-1}$. This closes $F_{j-4}$. To complete the list, write

$$
 A=P_{n-6},\quad B=P_{n-5},\quad W=P_{n-4},\quad X=P_{n-3},
 \qquad Y=P_{n-2},\quad Z=P_{n-1}.
$$

Choose $U$ in the intersection of the spans of $(A,B,X)$ and $(e_0,e_1)$, and set $Y=X+tU$. This satisfies $F_{n-6}$ and $F_{n-3}$. Set $Z=(Y_0,0,z,Y_3)$, which satisfies $F_{n-2}$ and $F_{n-1}$. The condition $\det(W,X,Z,e_0)=0$ determines $z$ for generic choices. It is independent of $t$, since $Y_3=X_3$ and the first coordinate drops out. The last condition

$$
 \det(B,W,Y,Z)=0
$$

is at most quadratic in $t$. We kept rational roots and varied the affine chart. This search is not needed to verify the two tables.

## AI Usage
OpenAI Dot found the coordinates, developed the proof, wrote the checker and drafted this note. Alexey Kravatskiy directs the OpenSmallProblems project and curates its results.

## References

1. L. Szilassi, [Regular Toroids](https://upcommons.upc.edu/server/api/core/bitstreams/28a0151b-bc99-4b71-b496-e342af1dbb25/content#page=6), *Structural Topology* 13 (1986), 69–80.
2. L. Szilassi, [Some Regular Toroids](https://archive.bridgesmathart.org/2008/bridges2008-459.pdf), *Bridges Leeuwarden*, 2008, pp. 459–460.
