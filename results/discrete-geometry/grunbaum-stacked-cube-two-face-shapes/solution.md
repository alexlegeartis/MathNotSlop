# Two Face Shapes for Grünbaum’s Stacked Cube

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

Grünbaum proposed a cube with stacks of triangular prisms as a possible obstruction to realizing a polyhedral sphere with congruent faces of each size. We give a rational realization of his example with 60 congruent triangles and 36 congruent parallelograms. Alternating two radii in a fan gives the required lengths. Small alternating displacements transverse to the fan separate the planes of neighboring triangles.

## 1. The question

Grünbaum [1, §3(ii), Fig. 6] asks whether one can rule out an *acoptic* realization of the pictured construction in which the triangles are mutually congruent and the quadrangles are mutually congruent. Acoptic means that the prescribed faces form an embedded polyhedral sphere. The realization need not be convex.

Write a cube face in cyclic order as $A_0 B_0 D C$. A stack of length $m$ replaces it by

$$
 CA_iA_{i+1},\quad DB_iB_{i+1},\quad A_i A_{i+1} B_{i+1} B_i\quad(0\le i<m),
 \qquad A_m C D B_m .
$$

Thus the two fans each contain $m$ triangles and the strip contains $m+1$ quadrilaterals, including the last one. Grünbaum's diagram has $m=5$.

The two diagrams on the first page of the [PDF](note.pdf) show the prescribed patch and the transverse projection of its realization.

**Theorem 1.** The cube with the five-step stack in Grünbaum's Fig. 6 on each face admits an acoptic realization with rational coordinates, one triangle shape and one parallelogram shape. No adjacent faces are coplanar. This remains true for arbitrary positive odd stack lengths and labelings chosen independently on the six faces.

The combinatorial type is indeed that of a convex polyhedron. Each step adds two adjacent vertices joined respectively to the two ends of one side and the two ends of the opposite side of the current quadrangle. The graph stays $3$-connected: if both new vertices survive deletion of at most two vertices, they retain a connection to the old graph; if just one survives, at least one of its two old neighbors survives. The graph is planar by construction, so Steinitz's theorem applies.

## 2. The construction

Let $M$ be the maximum stack length. Put

$$
 \delta=2\arctan(1/(4M)),\qquad c=2\cos\delta,\qquad h=\tfrac12\sin^2\delta.
$$

Then $M\delta<1/2<\pi/4$, and $\cos\delta,\sin\delta$ are rational. Use a coordinate cube of side $c$. On a face $F$, let $u,e$ be the unit vectors from $C$ toward $A_0,D$ respectively and $n$ its outward unit normal. Set

$$
 A_i=C+r_i(\cos(i\delta)u+\sin(i\delta)n)+t_i e,\qquad B_i=A_i+ce,
 \qquad (r_i,t_i)=
 \begin{cases}
 (c,0)&i\text{ even},\\
 (1,h)&i\text{ odd}.
 \end{cases}
$$

The projected length of $A_i A_{i+1}$ perpendicular to $e$ is $1$, since $c^2+1-2c\cos\delta=1$. Hence all triangles have sides $c,w,w$ with $w=\sqrt{1+h^2}$. Each quadrangle is a parallelogram with sides $c,w$ and absolute scalar product $ch$ of adjacent side vectors. This includes the terminal face since $m$ is odd. Thus both congruences hold.

**Lemma 2.** Each patch is an embedded disk, and different patches meet exactly along their original cube boundaries.

*Proof.* Project perpendicular to $e$. The first fan is a graph over a polygonal disk: its triangles occupy successive angular sectors of width $\delta$ about $C$. The second is the same graph translated by $ce$. The parallelograms join the graphs over the polygonal chain $A_0,\ldots,A_m,C$ in projection. These are three parts of the boundary of the product of the disk with an interval, after translating each interval by the first graph's height. Omitting the relative interior of the side over $CA_0$ leaves an embedded disk with the required square boundary.

Write $d_F$ for signed distance from the plane of $F$, positive outside the cube. On the patch $d_F\ge0$ with equality exactly on the square boundary: the only vertices at zero are $A_0,B_0,C,D$, and in every new face its zero vertices form at most a boundary edge. At all patch vertices the $u$-coordinate from $C$ lies in $[0,c]$ and the $e$-coordinate in $[0,c+h]$. Any excess above $c$ occurs at an odd $B_i$ with $d_F=\sin(i\delta)\ge\sin\delta$. Therefore for every other cube face $G$,

$$
 d_G\le (h/\sin\delta)d_F=\tfrac12\sin\delta\,d_F
$$

on the whole patch, by affinity. At a common point of two patches the reverse inequality with $F,G$ interchanged also holds. Both distances must vanish, proving the claim. ∎

**Face planes.** Measure heights from each fan center along $e$. At an interior fan ray of odd index, its neighbors and the center lie at one height, while the ray leaves that plane. At an even ray the neighbors project to opposite sides and both have height $h$, whereas the ray has height zero. Hence the fan folds along every inner ray. Successive projected strip edges are noncollinear: the midpoint of the neighbors on an interior ray has radius $2\cos^2\delta>1$ at odd indices and $\cos\delta<c$ at even ones. The final turn at $A_m$ is also nonstraight. A strip face contains direction $e$, whereas a fan triangle does not.

Across a cube edge between $F$ and $G$, use transverse coordinates $(d_F,d_G)$. On the incident polygon of $F$, the ratio $d_G/d_F$ is $\pm h/\sin\delta$ for a triangle, $-\cot\delta$ on $A_0B_0$, or $-\cot(m\delta)$ on $CD$. Take $d_F/d_G$ on the incident polygon of $G$ by the same rule. Coplanarity would force the product of these two ratios to be $1$. Two triangle ratios have absolute product below $1$, two quadrangle ratios above $1$, and a mixed product has absolute value at most $\cos\delta/2$. This proves the theorem.

## 3. The pictured case

For $m=5$ on all six faces take $\cos\delta=399/401$, $\sin\delta=40/401$. Scaling by $401^5$ gives integer coordinates. The example has $68$ vertices, $162$ edges and $96$ faces. The accompanying `verify.py` checks all $4560$ pairs of faces independently. For an explicit labeling on faces normal to axis $k$, take $C$ with its other coordinates zero, and $u,e$ the positive axes $k+1,k+2$ cyclically. In this example even nonadjacent faces have distinct planes.

Thus the suggested impossibility in Fig. 6 fails. This does not classify general polyhedral graphs, settle the convex realization variant or address the asymptotic question in §3(iii) of [1].

## AI Usage

OpenAI Dot developed the construction and proof, wrote and ran the exact checker, and drafted the note. Alexey Kravatskiy directs the OpenSmallProblems project and curates its results.

## Reference

[1] B. Grünbaum, [A convex polyhedron which is not equifacettable](https://faculty.washington.edu/moishe/branko/BG238.Nonequifacettable.polyh.pdf#page=7), *Geombinatorics* 10 (2001), 165–171, §3(ii) and Figure 6.

