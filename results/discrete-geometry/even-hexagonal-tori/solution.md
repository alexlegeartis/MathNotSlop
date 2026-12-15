# A Hexagonal Tube around a Space Polygon

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

Every space polygon with $m\ge5$ vertices in general position admits an arbitrarily thin solid tube whose boundary has exactly $2m$ planar hexagons. Each face has one reflex corner, and two faces are either disjoint or meet along a single common edge. This proves the existence assertion in Grünbaum and Szilassi's Conjecture 5.3 for every prime $p\ge5$ and answers their question about L-shaped faces in Remark 5.4.

## Two faces per bend

Grünbaum and Szilassi [1, pp. 27–32] give constructions of embedded hexagonal tori with $pq$ faces for $p,q\ge3$ and an example with ten faces. Their Remark 5.2 describes thickening a regular spatial zigzag of even length, following Schwörbel and Szilassi. Remark 5.4 asks about extending it to twice a prime number of L-shaped faces. The key is to use the plane of each bend twice and to allow adjacent bends to have unrelated angles.

**Theorem 1.** Let $P_0,\ldots,P_{m-1}$ be the successive vertices of a closed polygon in $\mathbb{R}^3$, with $m\ge5$ and no four vertices coplanar. In every neighborhood of the polygon there is a solid torus with this polygon as core and with the following properties:

- its boundary consists of $2m$ simple planar hexagons in distinct planes;
- each hexagon has exactly one reflex angle and no straight angle;
- any two faces are disjoint or have exactly one common edge, including its endpoints.

The construction can be rational when the vertices are rational.

In particular every even number of faces from ten onwards occurs. This is the positive part of Conjecture 5.3 in its feasible range: without overarching faces a hexagon needs six different neighbors, so $2p=4,6$ are impossible. We do not use the exclusion claim about eight faces and primes. The authors themselves record counterexamples for eight and eleven on p. 35; see also [2]. By L-shaped we mean two strips joined at a bend, not necessarily at a right angle.

## The beams and their intersections

All indices are cyclic modulo $m$. Choose an affine form $f_i$ whose zero plane passes through $P_{i-1},P_i,P_{i+1}$. The three forms

$$
x=u_i=\operatorname{sgn}(f_{i-1}(P_{i+1}))f_{i-1},\quad
y=v_i=\operatorname{sgn}(f_{i+1}(P_{i-1}))f_{i+1},\quad z=f_i
$$

give affine coordinates centered at $P_i$. Indeed the two rays to the next and previous vertices lie on the positive $x$- and $y$-axes, respectively, and $f_i$ vanishes on their span. No four vertices are coplanar, so the signs are defined and these coordinates are nonsingular.

Around the edge $P_iP_{i+1}$ put the closed beam

$$
B_i=\{ |f_i|\le w,\ |f_{i+1}|\le w,\ u_i\ge-w,\ v_{i+1}\ge-w\}.
$$

Write the two remote end forms in the chart at $P_i$ as

$$
v_{i+1}=c-dx+ay+bz,\qquad
u_{i-1}=c'-d'y+a'x+b'z.
$$

Here $c,d,c',d'$ are positive: the first form is positive at $P_i$ and vanishes at $P_{i+1}$, and the second is positive at $P_i$ and vanishes at $P_{i-1}$. The coefficients depend on $i$.

**Lemma 2.** For all sufficiently small $w>0$, nonconsecutive beams are disjoint. The intersection $B_{i-1}\cap B_i$ is exactly the box

$$
C_i=\{|x|,|y|,|z|\le w\}
$$

in the chart at $P_i$. Throughout this box $v_{i+1}>w$ and $u_{i-1}>w$.

*Proof.* Choose $w$ so that in every chart

$$
w(1+d+|a|+|b|)<c,\qquad
w(1+d'+|a'|+|b'|)<c'.
$$

These inequalities give the last two claims directly. In $B_i$,

$$
|y|,|z|\le w,\qquad -w\le x\le c/d+w(1+|a|+|b|)/d.
$$

The edge is the interval $0\le x\le c/d$ at $y=z=0$. If $M_i$ is the linear part of the chart, every beam lies within distance $Rw$ of its edge in the maximum norm, where

$$
R=\max_i\ \|M_i^{-1}\|_\infty\max\{1,(1+|a|+|b|)/d\}.
$$

Nonconsecutive edges are skew, since their four endpoints are not coplanar. Take $2Rw$ less than the least distance between them. An explicit lower bound for the distance between two such edges with initial points $P_i,P_j$ and direction vectors of cross product $h$ is $|h\cdot(P_j-P_i)|/\|h\|_1$. This proves the lemma and allows the tube to be arbitrarily thin. ∎

## The solid and its boundary

**Lemma 3.** The union of the beams is a solid torus with the given polygon as core.

*Proof.* Cut each $B_i$ at $u_i=v_{i+1}$. In the chart at $P_i$ this is the parallelogram given by

$$
x=(c+ay+bz)/(1+d),\qquad |y|,|z|\le w.
$$

Here $x>w$ by the choice of $w$, so the cut avoids both end boxes. The pieces between successive cuts consist of $C_i$ with two arms attached along its $x=w$ and $y=w$ faces. There is no other contact by Lemma 2.

On the outgoing arm, rescale the interval in $x$ from $w$ to the cut linearly onto $[w,2w]$ for each $(y,z)$. Do the same in $y$ on the incoming arm. These homeomorphisms fix the box and give the product of $[-w,w]$ in $z$ with the planar L

$$
([-w,2w]\times[-w,w])\cup([-w,w]\times[-w,2w]).
$$

In this disk the two axial segments form a simple arc from the middle of one end to the middle of the other. The disk is homeomorphic to a rectangle carrying the arc to its midline and the ends to opposite sides: map the boundaries of the two disks cut out by the arc, then extend across each disk. Thus each piece is a product of an interval and a disk, with the polygon on the central axis and its two cuts as end disks.

Cyclic gluing gives a disk bundle over a circle, orientable because the solid lies in oriented three-space. Its return map preserves orientation and fixes the disk center. Such a map is isotopic to the identity fixing the center: first isotope the boundary circle map to the identity and extend radially, then use the Alexander trick. This identifies the union with a solid torus together with its core. ∎

*Proof of Theorem 1.* Near the entire box $C_i$ the solid is given by

$$
|z|\le w,\qquad x,y\ge-w,\qquad \min(x,y)\le w.
$$

Indeed the remote end constraints are inactive there. The two horizontal walls $z=\pm w$ continue along both arms. The walls at $x=-w$ and $y=-w$ meet along the outer corner of the bend. The walls at $x=w$ and $y=w$ meet along its inner corner: $x=w$ is exposed only for $y\ge w$, and $y=w$ only for $x\ge w$. Thus outside the boxes the four lateral walls of each beam continue to the adjacent bends, with no visible end caps.

Fix $\sigma\in\{-1,1\}$. The wall at $z=\sigma w$ runs to the bend $P_{i+1}$, where the first coordinate is

$$
u_{i+1}=\sigma_+w,\qquad
\sigma_+=\sigma\operatorname{sgn}(f_i(P_{i+2})).
$$

By the corner description it ends at $v_{i+1}=\sigma_+w$: the positive sign stops at the inner corner and the negative sign at the outer one. At the previous bend it ends at $u_{i-1}=\sigma_-w$ with $\sigma_-=\sigma\operatorname{sgn}(f_i(P_{i-2}))$. Set

$$
X(y)=\frac{c+ay+b\sigma w-\sigma_+w}{d},\qquad
Y(x)=\frac{c'+a'x+b'\sigma w-\sigma_-w}{d'}.
$$

Both are strictly greater than $w$ on $[-w,w]$. In the plane $z=\sigma w$ the exposed wall is therefore a single polygon, the union of

$$
\{-w\le y\le w,\ -w\le x\le X(y)\}
\quad\text{and}\quad
\{-w\le x\le w,\ -w\le y\le Y(x)\}.
$$

The two strips overlap in the full square of the box. Its six corners in order are

$$
\begin{gathered}
(-w,-w),\ (X(-w),-w),\ (X(w),w),\\
(w,w),\ (w,Y(w)),\ (-w,Y(-w)).
\end{gathered}
$$

Only $(w,w)$ is reflex. The endpoint cuts are transverse since $d,d'>0$. This proves simplicity and rules out straight angles.

These $2m$ polygons account for every exposed wall by the box and beam descriptions. Their planes are distinct for small $w$, since the original bend planes are distinct. For any two parallel bend planes, further reduce $w$ if necessary to keep their closed slabs disjoint. Four long sides of a face at $i$ meet both faces at $i-1$ and both at $i+1$. The two short ends meet one face each at $i-2$ and $i+2$. These six neighbors are different since $m\ge5$. The only vertices are the two corners $x=y=\pm w$ at each of the two heights $z=\pm w$ at every bend, where exactly three faces meet pairwise along edges. Thus no two faces have an extra isolated contact or a second shared edge. The boundary has $4m$ vertices, $6m$ edges and $2m$ faces.

For rational examples take $P_i=(t,t^2,t^3)$ with $t=i+1$ for $0\le i<m$. Four points are affinely independent by the Vandermonde determinant. The forms can be chosen as

$$
f_i(X,Y,Z)=Z-(r+s+t)Y+(rs+rt+st)X-rst,
$$

where $r,s,t$ are the parameters of the three consecutive vertices at the bend. A sufficiently small positive rational $w$ gives rational corners. The accompanying [`verify.py`](verify.py) constructs these corners and checks the incidence counts for any specified $m$. ∎

## AI Usage
OpenAI Dot developed the general construction, wrote the proof and prepared the checker. Alexey Kravatskiy directs the OpenSmallProblems project and curates its results.

## References

1. B. Grünbaum and L. Szilassi, [Geometric realizations of special toroidal complexes](https://faculty.washington.edu/moishe/branko/BG277%20Toroidal%20complexes.pdf), *Contributions to Discrete Mathematics* 4 (2009), no. 1, 21–39. [doi:10.55016/ojs/cdm.v4i1.61986](https://doi.org/10.55016/ojs/cdm.v4i1.61986).
2. L. Szilassi, [Locally and globally regular toroids with less than 16 hexagonal faces](https://archive.bridgesmathart.org/2010/bridges2010-511.pdf), *Bridges 2010: Mathematics, Music, Art, Architecture, Culture*, 511–512.
