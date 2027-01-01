# Fair tilings by incongruent hexagons (2022)

Note 425. Alexey Kravatskiy. Research led by OpenAI Dot. First published 22 December 2026; revised 1 January 2027.

## Abstract

Zixuan He (10 December 2026) answered both hexagon questions of Frettlöh and Richter (2022) by constructing vertex-to-vertex fair tilings by pairwise incongruent strictly convex hexagons arbitrarily close to the regular honeycomb. We reconstruct his finite-cluster proof and give a Lean formalization with four explicit established inputs, including his exact finite rank test. This revision replaces the earlier Fourier argument in this note.

A tiling is fair if its cells all have the same area and perimeter; congruence includes reflections. Frettlöh [3, arXiv v1 (2016), Section 3, p. 4] already listed fair hexagon existence as open, even though Theorem 5 gave an equal-area tiling without a common-perimeter constraint. Frettlöh and Richter [4, Section 1, p. 13; arXiv v1, p. 2] repeated the question and asked for proximity: 

> Does a fair tiling by mutually incongruent convex hexagons exist, with or without vertex-to-vertex incidence? Can such tilings approach the regular honeycomb arbitrarily closely? 
>
> [Frettlöh and Richter, Section 1, p. 2 (2022), paraphrased](https://arxiv.org/pdf/2202.01674v1#page=2).

Their closeness compares corresponding vertices by Euclidean distance in the same fixed plane, without aligning each tile separately. Their seven-cell cluster deformation already preserves areas and distinguishes marked side figures, but does not impose a common hexagon perimeter [4, Section 2, Lemma 2.1]. In his 10 December 2026 paper, preceding the first edition of this note (22 December), He [5, Theorem 1, pp. 3--4] proved both assertions, including vertex-to-vertex incidence and the reference area. We present the same finite-cluster construction, with unit-side normalization.

**Theorem 1 (He).** *For every $\varepsilon>0$ there is a vertex-to-vertex tiling of the plane by pairwise incongruent strictly convex hexagons of common area $3\sqrt3/2$ and a common perimeter. Its combinatorics are those of the unit-side regular honeycomb, and every corresponding vertex moves by less than $\varepsilon$ in Euclidean distance.*

*Proof.* The main idea is to find an exact family of equal-area, equal-perimeter deformations in a finite cluster, with its boundary fixed. Translated copies partition the honeycomb. We can therefore choose their deformations independently, provided that each new cluster's hexagons are distinguished from one another and from all earlier hexagons.

*The periodic base.* Work in coordinates $(x,y)$ with physical realization $D(x,y)=(x/2,\sqrt3\, y/2)$. The reference hexagon has vertices, in counterclockwise order,

$$
\begin{gathered}
v_0=(2,0),\quad v_1=(1,1),\quad v_2=(-1,1),\\
v_3=(-2,0),\quad v_4=(-1,-1),\quad v_5=(1,-1).
\end{gathered}
$$

Indices on a boundary are taken modulo six. Its translates have centers $b(i,j)=(3i,i+2j)$, $(i,j)\in\mathbb Z^2$. Under $D$ all sides have length one and consecutive directed sides make an angle of $\pi/3$. In the coordinate plane the hexagon is exactly the convex region $|y|\le1$, $|x+y|\le2$, $|x-y|\le2$. To see the reverse inclusion in the convex hull description, fix $y$ and write the two points $(\pm(2-|y|),y)$ on the sloped sides as convex combinations of their endpoints; the horizontal segment between them fills the required section.

These regions cover the plane: choose integers $i,j$ nearest to $x/3$ and $(y-i)/2$, respectively. The residual coordinates $(r,s)$ satisfy $|r|\le3/2$ and $|s|\le1$. If $|r|+|s|\le2$, the selected hexagon contains the point. Otherwise both residuals are nonzero. Change $i$ by $\operatorname{sign}(r)$ and choose the adjacent vertical row of opposite parity toward $s$. The new absolute residuals are $3-|r|$ and $1-|s|$, whose sum is less than $2$. Two distinct cells can meet only if their center difference is $(0,\pm2)$ or $(\pm3,\pm1)$: the horizontal difference is a multiple of $3$ of absolute value at most $4$, and the vertical difference has absolute value at most $2$ and the same parity as the horizontal index difference. At each of these six offsets, the defining inequalities give exactly the common full side. The interiors are disjoint, since strict inequalities in both cells would require all of the center differences in the three supporting linear forms to have absolute values strictly less than $2$, $4$ and $4$, respectively, incompatible with a nonzero lattice difference. Thus this is a regular honeycomb in physical coordinates, with three cells at each vertex.

For $t>0$, move every vertex whose coordinate $x$ is congruent to $2$ modulo $3$ by $t(1/10,1/5)$, keeping the others fixed. The resulting reference remains periodic with the same lattice. In coordinate metric $H=\operatorname{diag}(1,3)$ its perimeter is denoted by $p(t)$; the physical perimeter is $p(t)/2$. Direct substitution of the six vertices in the signed shoelace formula gives the coordinate area $6$, unchanged for all $t$. Since $\det D=\sqrt3/4$, the physical area is $3\sqrt3/2$. For sufficiently small $t$ the displaced vertices are still in counterclockwise strictly convex order, as is also ensured by the geometric stability argument below.

*Independent clusters.* As in He's construction [5, Section 3], take the cluster

$$
C=\{(i,j):\max(|i|,|j|,|i+j|)\le2\}.
$$

It has $19$ cells. The residues $i+8j$ modulo $19$ are distinct on $C$ and hence exhaust $\mathbb Z/19\mathbb Z$. Explicitly, in lexicographic order the residues are

$$
17,6,14,10,18,7,15,3,11,0,8,16,4,12,1,9,5,13,2.
$$

Let $A=\ker((i,j)\mapsto i+8j\bmod19)$. Every cell index has a unique representation $a+c$ with $a\in A$ and $c\in C$. Thus the translates $C+a$ partition the cell indices.

There are $24$ vertices incident to three cells of $C$. They are the following points in the unshifted coordinates:

$$
\begin{gathered}
(-5,\pm1),\quad(-4,-2),(-4,0),(-4,2),\\
(-2,-2),(-2,0),(-2,2),\quad(-1,-3),(-1,-1),(-1,1),(-1,3),\\
(1,-3),(1,-1),(1,1),(1,3),\quad(2,-2),(2,0),(2,2),\\
(4,-2),(4,0),(4,2),\quad(5,\pm1).
\end{gathered}
$$

For each point of this list, substitution in $b(i,j)+v_k$ identifies all its three occurrences in $C$. There are no additional occurrences outside $C$: for an integer point $z$ and a specified label $k$, the cell coordinates must be $i=(z_x-(v_k)_x)/3$ and $j=(z_y-(v_k)_y-i)/2$, if these are integers. Consequently the movable points in different translated clusters are disjoint, and moving any of them affects only cells in its own cluster. Every nonmovable vertex is kept at the periodic base.

For the movable vertices of one cluster, write $w\in\mathbb R^{48}$ for the coordinate displacements from the base. Define $F_t(w)\in\mathbb R^{37}$ to consist of the doubled coordinate areas of the first $18$ cells and the $19$ perimeters in metric $H$. Keeping $F_t$ fixed therefore keeps all perimeters and the first $18$ areas fixed. It also keeps the last area fixed: every oriented edge with a movable endpoint has its reversed copy in another cell of the same cluster, and their determinant contributions to the sum of doubled areas cancel. Edges with no movable endpoint do not change. This proves the total-area identity for arbitrary $w$, not just infinitesimally.

*A local curve.* For cell $c$ and edge $k$, let $E_{c,k}(w)$ be its length in metric $H$. A congruence of strictly convex hexagons preserves cyclic edge order, either with or without reversal. In particular it induces an edge correspondence $k\mapsto a\pm k$ modulo $6$. It is enough to find a single unequal pair of edge lengths for each of the $12$ correspondences; edge lengths need not determine the entire tile.

We use He's local rank test [5, Section 3 and Appendix A]. For arbitrarily small positive $t$ the derivative $M=DF_t(0)$ is surjective, and the following two properties hold:

1.  Every cell $c$ has a marked edge $k(c)$ whose derivative is nonzero on $\ker M$.

2.  For every two different cells $c,d\in C$ and every dihedral edge correspondence $\sigma$, some edge $k$ has the derivative of $E_{c,k}-E_{d,\sigma(k)}$ nonzero on $\ker M$.

These statements apply to exactly the coordinate lists, displacement $t(1/10,1/5)$, metric $H$ and $37$-row constraint map just defined. The test at $t=1$ works over the field of order $10099$, reducing the square roots of the three scaled squared edge lengths $313,373,553$ to $302,3405,1633$. The doubled-area blocks at a vertex with neighbors $p,q$ are $(q_y-p_y,p_x-q_x)$, and the edge-length blocks are $\pm Hz/\sqrt{z^THz}$. Row reduction gives rank $37$, a nonzero edge residual for every cell, and a nonzero difference residual for every one of the $12\binom{19}{2}=2052$ comparisons. These exact rank and augmented-rank counts have also been independently reproduced outside Lean. Reversing the matching and the sign of a probe gives the opposite ordered pair.

The squareclasses are independent over $\mathbb Q$ (the radicands are pairwise coprime and squarefree) and the substitutions respect the square-root relations in the localized coefficient ring; nonzero modular minors therefore witness nonzero real minors. Along the base path there are no zero edges on an open interval containing $[0,1]$: the original $H$-length is $2$ and the edge-vector change has $H$-length at most $t\sqrt{0.13}$ for $0\le t\le1$. Thus each chosen minor is analytic on such an interval. Its nonzero value at $1$ implies that it does not vanish at sufficiently small positive $t$. The finite list of tests allows one common choice of $t$. This is the established finite rank result being used, not an assumption that the tiling exists.

Fix such a $t$. The finite list of linear probe derivatives restricts to nonzero forms on $\ker M$. A finite union of proper linear subspaces cannot fill a real vector space: inductively, given a direction good for the preceding tests and a direction good for the next one, a line between them has only finitely many forbidden parameter values. Hence some $v\in\ker M$ is nonzero under every probe.

There is an exact local curve through $w=0$ with derivative $v$ and $F_t$ constant. Choose a linear right inverse $R$ of $M$ and put

$$
G(w)=w+R(F_t(w)-F_t(0)-Mw).
$$

Its derivative at zero is the identity. The local inverse function theorem applies because the length and area functions are analytic near zero. If $\gamma(s)=G^{-1}(sv)$ on a neighborhood of zero, then $\gamma(0)=0$, $\gamma'(0)=v$, and

$$
MG(\gamma(s))=F_t(\gamma(s))-F_t(0)=sMv=0.
$$

Thus the constraints hold exactly. Each selected probe composed with $\gamma$ has a nonzero derivative at zero and is strictly differentiable there; the inverse function theorem in one variable gives injectivity on a sufficiently small neighborhood. Intersect the finitely many such neighborhoods and shrink further so that every movable displacement is less than any specified positive bound. Remove the finitely many parameter values at which a selected within-cluster difference vanishes. The remaining set $U$ is infinite, every cell's marked length is injective on $U$, and all cells within each resulting cluster are pairwise incongruent.

*Independent choices.* Enumerate the cluster anchors $A$ by an injection into the natural numbers. Choose a parameter for each successive natural-number stage from $U$, avoiding the earlier values of every edge length for each marked edge of the new cluster. The forbidden set is finite at that stage because the earlier cells and edges form a finite list, and each marked length is injective on $U$. The same chosen parameters may be restricted to the actual anchor indices, whether or not the injection is onto. For distinct clusters, the later marked edge now differs from every edge of the earlier cluster. It follows that no dihedral matching between their edge lists can be length-preserving. Within a cluster we already excluded all such matchings.

Apply the resulting deformation of the movable points to each translated cluster, giving each shared vertex a single position. The locally fixed constraints and the area cancellation identity give every displaced hexagon area $3\sqrt3/2$ and common physical perimeter $p(t)/2$, which need not equal $6$. No limiting argument is needed to preserve these equalities or the strict differences because the cluster interiors are independent. In the raw coordinates, choose $t<\varepsilon/2$ and the supremum of all additional local coordinate displacements less than $\varepsilon/2$ (and reduce both further for the uniform geometric tolerance below). The base motion has coordinate max norm at most $t$, and the Euclidean norm of $D(z)$ is at most the max norm of $z$, since $(1/2)^2+(\sqrt3/2)^2=1$. Thus the displacement is uniformly less than $\varepsilon$ in the fixed physical plane.

*Returning to a tiling.* It remains to justify the actual tiling rather than just the vertex constraints. We use He's uniform mesh stability argument [5, Section 5, pp. 5--6]. Fan-triangulate every reference cell from the mean of its vertices. For a shared vertex give it the chosen displacement, give each fan center the mean of those six displacements, and interpolate affinely on the triangles. The interpolants agree on common sides. There are finitely many reference triangle shapes up to translation, so the resulting displacement function $g$ has Lipschitz constant bounded by a fixed constant times the uniform vertex displacement. This also follows for the max norm on the physical coordinate pair, by equivalence with the Euclidean norm. Indeed on every individual triangle the barycentric gradients are uniformly bounded, and subdividing any segment crossing the locally finite mesh at its triangle boundaries extends the bound globally. By taking the original $t$ and all local motions sufficiently small, obtain a global bound $K<1$. Strict convexity and cyclic ordering of the moved vertices persist uniformly because every non-endpoint vertex of each reference hexagon lies strictly on the interior side of each directed edge and there are only finitely many reference shapes; the perturbed mean is still interior. Thus the affinely mapped fan triangles fill exactly the convex hull of its six vertices and common boundary edges map to whole corresponding segments.

The map $x\mapsto x+g(x)$ is a homeomorphism of the entire plane: injectivity and Lipschitz continuity of its inverse follow from the lower bound $(1-K)\|x-y\|$, and any target $y$ is in its image by the contraction mapping theorem for $x\mapsto y-g(x)$. It carries the reference cells onto the displaced convex hulls and preserves their whole-plane union, intersections and disjoint interiors. The supporting-side inequalities imply that each labelled vertex is extreme (it is the unique common zero of the two neighboring supporting forms on the polygon), and that the intersection of the polygon with each supporting line is exactly the corresponding closed side. In particular, the tiles really are six-sided strictly convex polygons. The classical shoelace formula [1, Section 2.5, (2.47)--(2.48)] identifies the signed coordinate areas with their physical Lebesgue areas; the common perimeter is the sum of the six physical lengths. Any Euclidean congruence would identify the extreme vertices and maximal boundary segments, hence induce an automorphism of the six-cycle of sides, which is dihedral [2, Theorem 2.1(ii)]. This is excluded by the chosen edge tests. The homeomorphism and vertex labels give the stated combinatorics and the actual absolute displacement bound. ◻

The unit normalization answers both hexagon questions; a similarity sends it to any specified regular honeycomb by rescaling the displacement tolerance and area. He's earlier Theorem 1 includes this normalization change. His Theorem 2 concerns vertex-to-vertex pentagons and is not part of this note.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/8e040c3561866bf61810df95640a7cfa4e9baa07/results/geometry/fair-hexagonal-tiling/lean) reconstructs He's finite-cluster route, not the original Fourier argument. For every $\varepsilon>0$ it verifies actual Euclidean convex hulls with six distinct extreme vertices, the whole-plane tiling and full-side incidence, equal Lebesgue area and perimeter, incongruence under arbitrary plane isometries, and the unit-honeycomb displacement bound. It uses four explicit established inputs: He's local rank and analytic transport test [5, Section 3, Appendix A]; the existence of the small Lipschitz fan interpolation with the geometric properties from his Section 5; the classical shoelace area formula [1]; and the dihedral edge correspondence under congruence [5; 2]. The finite rank test was independently reproduced by exact modular computation outside Lean; neither this computation nor analytic transport is claimed kernel-verified, and the fan interpolation existence is a separate premise. The level curve, finite exclusions, area cancellation, global assembly, homeomorphism and actual geometric conclusions are proved within Lean with these inputs. The $25$ modules were independently replayed successfully; ten main axiom reports use only standard Lean axioms. The four established results remain explicit theorem premises.

## AI Usage

OpenAI Dot reconstructed He's finite-cluster argument, reproduced the rank computation outside Lean and prepared the formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the mathematical construction and source and priority correspondence, reproduced the finite rank test, and independently replayed Lean. This is AI verification, not human peer review.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/4df101e3a3502d000633ee29fbd1005cf6b9cd27/results/geometry/fair-hexagonal-tiling/note.pdf) used an odd-period torus, a Fourier rank argument and a Baire construction. The revised note explicitly credits He's earlier full result and presents a matched formal reconstruction of his independent-cluster construction. The earlier argument has not been verified by this formalization. No separate historical solution is claimed.

## References

1. Husameddin Mohamad Badarin. [The geometry of planar polygons in the Euclidean space](https://scholar.ppu.edu/bitstreams/17181bee-2ec1-44b7-823c-e7fdb1a6ceaf/download). Master's thesis, Palestine Polytechnic University, 2024.
2. Robert A. Beeler. [Automorphism group of graphs](https://faculty.etsu.edu/beelerr/automorph-supp.pdf). Supplemental material for Intro to Graph Theory, 2018.
3. Dirk Frettlöh. Noncongruent equidissections of the plane. In Marston D. E. Conder, Antoine Deza, and Asia Ivić Weiss, editors, *Discrete Geometry and Symmetry*, Springer Proceedings in Mathematics & Statistics 234, pp.171–180, Springer, 2018. [doi:10.1007/978-3-319-78434-2_9](https://doi.org/10.1007/978-3-319-78434-2_9) · [arXiv:1603.09132v1](https://arxiv.org/abs/1603.09132v1)
4. Dirk Frettlöh and Christian Richter. Fair partitions of the plane into incongruent pentagons. *Contributions to Discrete Mathematics*, 20(1):12–18, 2025. [doi:10.55016/ojs/cdm.v20i1.74719](https://doi.org/10.55016/ojs/cdm.v20i1.74719) · [arXiv:2202.01674v1](https://arxiv.org/abs/2202.01674v1)
5. Zixuan He. [Local area–perimeter constraints for incongruent pentagon and hexagon tilings](https://worldresearchstate.com/research/papers/WRS-P004951/v/1/). World Research State, WRS-P004951-v1, 2026.
