# A nearly equilateral triangulation with distinct rational edge lengths (2020)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First published 24 December 2026; revised 31 December 2026

**Abstract.** We prove, in answer to a 2020 question of Nandakumar, that for every $R>1$ the Euclidean plane admits an edge-to-edge triangulation with rational-coordinate vertices and pairwise distinct rational edge lengths in $(1,R)$. It can be obtained from an equilateral tessellation by a piecewise affine bi-Lipschitz homeomorphism arbitrarily close to the identity. The construction combines an ordering of the triangular lattice with three earlier neighbors at most, the rational-distance density theorem of Corvaja, Turchet and Zannier, and a uniformly small affine interpolation.

In his 2020 MathOverflow question [Nandakumar](https://mathoverflow.net/questions/351047/triangulating-the-plane-using-edges-of-unique-rational-lengths), Nandakumar asks for a decomposition of the whole plane into triangles with uniformly bounded, distinct rational edge lengths, subject to the condition that each edge belongs to exactly two triangles and no other vertex lies on that edge. He clarifies the edge-to-edge terminology in 2022.

> Can the plane be triangulated edge-to-edge with different rational lengths for all its edges, between $1$ and some fixed rational $R>1$?

*Nandakumar, [MathOverflow 351047](https://mathoverflow.net/questions/351047/triangulating-the-plane-using-edges-of-unique-rational-lengths) (2020; paraphrased).*

The posted approaches there give an infinite strip and an incomplete hexagonal construction. We resolve the basic question, not the further constraints on equal areas, equal perimeters or integer lengths.

**Theorem 1**. *For every real $R>1$ and $\eta>0$, there is a locally finite, edge-to-edge triangulation of $\mathbb R^2$ with rational-coordinate vertices and all edge lengths different, rational, and in $(1,R)$. It is the image of an equilateral tessellation under a piecewise affine bi-Lipschitz homeomorphism $F$ with $\|F(x)-x\|_2<\eta$ for every $x\in\mathbb R^2$. No three distinct vertices are collinear.*

The central issue is not rationality of the original lattice, but how many previously fixed neighbors constrain the next new vertex. The order below ensures that at most three such neighbors are prescribed. Uniformly small perturbations then preserve the whole triangulation, rather than only a succession of finite patches.

*Proof.* *The three-anchor input.* By [Corvaja–Turchet–Zannier, Theorem 1 in the journal version; Theorem 1.1 in the preprint](https://doi.org/10.1007/s10711-025-01019-0), if $a,b,c$ are noncollinear points of $\mathbb Q^2$, points at rational Euclidean distances from all three are dense in $\mathbb R^2$. Indeed, the equivalent density criterion in their theorem is that the quadratic form

$$
(s,t)\longmapsto\|s(a-c)+t(b-c)\|_2^2
$$

is defined over $\mathbb Q$ and represents a nonzero square. This holds since $a-c,b-c$ form a rational basis of $\mathbb Q^2$, giving a rational representation of $(1,0)$ and hence a value $1$.

Any point $x$ with those three rational distances has rational coordinates: subtracting the squared distance to $c$ from the other two squared-distance equations yields a nonsingular linear system for $x$ over $\mathbb Q$ (cf. [Geelen–Guo–McKinnon, Theorem 2.2](https://doi.org/10.1002/jgt.20304)). For fewer than three distinct prescribed rational anchors, add rational dummy anchors completing a noncollinear triple. Thus the rational-coordinate points at rational distances from the prescribed anchors are dense in all four cases, from zero to three anchors.

*An order with at most three earlier neighbors.* Set $L=(1+R)/2$. Index the equilateral lattice vertices by $v=(i,j)\in\mathbb Z^2$, with physical positions

$$
T_Lv=L(i+j/2,\sqrt 3\,j/2).
$$

The six neighbor differences are $\pm(1,0),\pm(0,1),\pm(1,-1)$. Order $v$ by increasing $Q(v)=i^2+ij+j^2$, breaking ties by any fixed injective code of $\mathbb Z^2$ in $\mathbb N$. Each sublevel of $Q$ is finite, since $Q(i,j)\ge (i^2+j^2)/2$, so every vertex has finitely many predecessors and this is an enumeration. For each of the three opposite pairs of neighbor directions $w,-w$, we have $Q(w)=1$ and

$$
Q(v+w)+Q(v-w)=2Q(v)+2.
$$

Consequently both $v+w$ and $v-w$ cannot precede $v$. Each vertex has at most three earlier neighbors.

*Choosing the vertices.* For perturbations use the max norm $\|\cdot\|_\infty$ while all edge lengths are measured in the Euclidean norm. Choose

$$
0<\varepsilon\le\min\{(L-1)/8,(R-L)/8,L/96,\eta/32\}.
\tag{1}
$$

Working through the enumeration, choose rational $p_v$ with $\|p_v-T_Lv\|_\infty<\varepsilon$. Maintain distinct vertices, no three collinear, and pairwise different rational lengths on all already assigned edges. At the next vertex the earlier neighbors give at most three distinct rational anchors, noncollinear if there are three. The three-anchor input gives a dense set of candidate points. We only need to exclude a finite union of closed sets with empty interior: old vertices, lines through pairs of old vertices, circles centered at earlier neighbors with radii equal to old edge lengths, and perpendicular bisectors of pairs of earlier neighbors. Each exclusion enforces one of the conditions, including distinct lengths of two edges assigned at the same vertex. The complement meets the open $\varepsilon$-ball about $T_Lv$ in a nonempty open set, so a candidate exists there.

Continuing inductively assigns every edge exactly once, at its later endpoint. Hence every resulting edge length is rational and all lengths of different edges are distinct. Its Euclidean length differs from $L$ by less than $4\varepsilon$ by the triangle inequality and $\|z\|_2\le2\|z\|_\infty$. By (1), all resulting lengths belong to $(1,R)$.

*A global interpolation.* Work in the index plane, in which the unit square at $v$ is divided along the diagonal from $v+(1,0)$ to $v+(0,1)$. The invertible linear map $T_L$ above transforms this standard grid triangulation into the equilateral tessellation of side $L$. Put

$$
d_v=T_L^{-1}p_v-v,\qquad C=4\varepsilon/L.
$$

The inverse formula $T_L^{-1}(x,y)=(x/L-y/(L\sqrt3),2y/(L\sqrt3))$ gives $\|d_v\|_\infty\le C$; also $\|T_L\|_\infty\le2L$. For $x\in\mathbb R^2$ and $v=(i,j)$, define the continuous function

$$
h_v(x)=\max\{0,1-\max(|x_1-i|,|x_2-j|,|x_1+x_2-i-j|)\}.
$$

These functions are nonnegative and $2$-Lipschitz for the max norm. On the lower triangle in a unit square, writing $x=v+(a,b)$ with $a,b\ge0$, $a+b\le1$, their only possibly nonzero values are $1-a-b,a,b$ at $v,v+(1,0),v+(0,1)$, respectively. On the upper triangle, where $0\le a,b\le1$ and $a+b\ge1$, the values at $v+(1,0),v+(0,1),v+(1,1)$ are $1-b,1-a,a+b-1$. These are the barycentric weights. Every other lattice vertex outside the square has some coordinate difference of absolute value at least one, so its function vanishes there; the unused corner also has zero weight. Thus each point has at most three nonzero weights, summing to one, and their barycentric formulas agree on common faces.

Define

$$
D(x)=\sum_{v\in\mathbb Z^2}h_v(x)d_v,\qquad G(x)=x+D(x).
$$

Each sum has finite support. Its barycentric formulas show that $G$ is affine on every closed triangle and maps a vertex $v$ to $T_L^{-1}p_v$. The sum-to-one identity gives $\|D(x)\|_\infty\le C$. For arbitrary points $x,y$, at most six weights contribute to $D(x)-D(y)$. Thus their uniform Lipschitz bound gives

$$
\|D(x)-D(y)\|_\infty\le12C\|x-y\|_\infty.
$$

By (1), $k=12C\le 1/2<1$. In particular,

$$
(1-k)\|x-y\|_\infty\le\|G(x)-G(y)\|_\infty
 \le(1+k)\|x-y\|_\infty.
$$

For any $y\in\mathbb R^2$ the map $x\mapsto y-D(x)$ is a contraction on the complete max-norm plane. Its fixed point satisfies $G(x)=y$. Hence $G$ is surjective, injective and bi-Lipschitz, with continuous inverse. The conjugate $F=T_L G T_L^{-1}$ is the required piecewise affine bi-Lipschitz homeomorphism in the Euclidean plane; the two norms are equivalent. Moreover, for any $x$ we have

$$
\|F(x)-x\|_2\le 2\|T_L\|_\infty C\le16\varepsilon<\eta.
$$

The closed grid triangles cover the plane, with intersections exactly the common faces; all vertices and edges are their actual corners and sides. Each square diagonal belongs to its two triangles, and each grid side belongs to one triangle in each neighboring square. Each bounded region intersects only finitely many squares, giving local finiteness. Since $F$ is a homeomorphism and maps every triangle and each of its faces affinely to their vertex hulls, it preserves all these properties, including disjoint interiors, exact common faces, no extra vertex on a side, and exactly two triangles containing each full edge. In particular every image triangle is nondegenerate. Its vertices and edges are precisely those constructed above, so all arithmetic and length requirements hold. Taking, for instance, $R=2$ answers the original existential question. ◻

## Related work

[Berry](https://doi.org/10.4064/aa-62-4-391-398) proved density of rational-distance points for three noncollinear anchors with rational squared pairwise distances, if at least one pair has rational distance. [Geelen–Guo–McKinnon, Theorems 2.1–2.2, Lemma 3.2 and Theorem 3.3](https://doi.org/10.1002/jgt.20304) used this and rational-coordinate recovery for finite graphs of maximum degree three. [Dubickas](https://doi.org/10.1007/s00009-011-0112-1) obtained at least $3n-6$ rational pairwise distances near every configuration of $n\ge3$ points; [Benediktovich](https://doi.org/10.1016/j.disc.2013.06.018) treats finite $3$-trees and certain degree-four graphs. The later density theorem [Corvaja–Turchet–Zannier](https://doi.org/10.1007/s10711-025-01019-0) allows arbitrary noncollinear rational anchors, avoiding the extra rational-side requirement.

[Kintali’s preprint, Theorem 1](https://hexagonmath.org/2612.03660v1) states the integral-drawing result for finite planar graphs; this does not impose bounded, mutually distinct lengths on a whole-plane triangulation. [Zhou, Section 1](https://aixiv.online/abs/2612.13127v1) likewise uses [Corvaja–Turchet–Zannier](https://doi.org/10.1007/s10711-025-01019-0) to approximate drawings of finite $3$-degenerate graphs by rational-coordinate drawings with rational edge lengths; the negative density assertions there are conditional. Here the order is infinite with finite predecessor sets, the exclusions make all edge lengths distinct, and the interpolation gives a single uniform bound and the complete geometric tiling. We do not claim pairwise rational distances for all vertices or a result for general finite planar graphs.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/84649311f816069b87606001c49839f656fb28bf/results/discrete-geometry-and-point-configurations/nandakumar-distinct-rational-edge-triangulation/lean) verifies the theorem for actual Euclidean distances, including all geometric incidences, exact common faces, local finiteness, disjoint interiors, and the arbitrarily small piecewise affine bi-Lipschitz homeomorphism. The one explicit external mathematical input is the established rational three-anchor density theorem of Corvaja, Turchet and Zannier [Corvaja–Turchet–Zannier, Theorem 1; preprint Theorem 1.1](https://doi.org/10.1007/s10711-025-01019-0). Rational-coordinate recovery, dummy anchors, finite avoidance, well-founded placement, the exact barycentric interpolation and global contraction argument are all checked internally. The proof of the external density theorem itself is not included. The twelve modules were independently replayed using Lean 4.33.1 and Mathlib.

## AI Usage

OpenAI Dot (Astra 6.2 Ultra) developed the construction and proof, located the arithmetic antecedents, and checked the original question and priority sources. OpenAI Dot subsequently formalized and refined the proof.

## AI Reviewers

Separate AI reviewers checked the source question, the mathematical proof, the precise prior result and the formal scope. An independent Lean replay verified all twelve modules and axiom reports.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/discrete-geometry-and-point-configurations/nandakumar-distinct-rational-edge-triangulation/note.pdf) used a hexagonal shell ordering and a local affine displacement estimate. This revision uses the checked quadratic order and global barycentric interpolation, and records the exact external density input. The mathematical conclusions are unchanged.

## References

1. Vladimir I. Benediktovich. On rational approximation of a geometric graph. *Discrete Mathematics* 313(20):2061–2064, 2013. [doi:10.1016/j.disc.2013.06.018](https://doi.org/10.1016/j.disc.2013.06.018).
2. T. G. Berry. Points at rational distance from the vertices of a triangle. *Acta Arithmetica* 62(4):391–398, 1992. [doi:10.4064/aa-62-4-391-398](https://doi.org/10.4064/aa-62-4-391-398).
3. Pietro Corvaja, Amos Turchet and Umberto Zannier. Rational distances from given rational points in the plane. *Geometriae Dedicata* 219(4):59, 2025. [doi:10.1007/s10711-025-01019-0](https://doi.org/10.1007/s10711-025-01019-0), [arXiv:2403.02030v2](https://arxiv.org/abs/2403.02030v2).
4. Artūras Dubickas. On some rational triangles. *Mediterranean Journal of Mathematics* 9:95–103, 2012. [doi:10.1007/s00009-011-0112-1](https://doi.org/10.1007/s00009-011-0112-1).
5. Jim Geelen, Anjie Guo and David McKinnon. Straight line embeddings of cubic planar graphs with integer edge lengths. *Journal of Graph Theory* 58(3):270–274, 2008. [doi:10.1002/jgt.20304](https://doi.org/10.1002/jgt.20304).
6. Shiva Kintali. [Every planar graph has an integral drawing](https://hexagonmath.org/2612.03660v1). Hexagon 2612.03660v1, 2026.
7. R. Nandakumar. [Triangulating the plane using edges of unique rational lengths](https://mathoverflow.net/questions/351047/triangulating-the-plane-using-edges-of-unique-rational-lengths). MathOverflow question 351047, 2020.
8. Yuxuan Zhou. [Rational-distance approximation in the plane and extremal graphs](https://aixiv.online/abs/2612.13127v1). aiXiv 2612.13127v1, 2026.

[BibTeX database](refs.bib).
