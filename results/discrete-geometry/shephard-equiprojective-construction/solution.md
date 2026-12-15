# Constructing All Equiprojective Convex Polyhedra (1968)

Alexey Kravatskiy · [OpenSmallProblems](https://opensmallproblems.github.io/) · 15 December 2026

## Abstract

In 1968 Shephard asked how to construct every convex polyhedron whose generic planar projections have the same number of sides. We give an exhaustive construction for each number of sides. Start with the arrangement of great circles perpendicular to prescribed edge directions, select arcs by an antipodal rule, and solve linear balance equations for their lengths. Integrating the resulting vectors gives the vertices directly. We also construct an indecomposable seven-equiprojective polyhedron, prove that none has half-plane normal-cone aggregates in every edge direction, and classify the six-equiprojective case.

## 1. The construction

A full-dimensional convex polytope in $\mathbb R^3$ is *$k$-equiprojective* if its orthogonal projection along every direction not parallel to a facet has $k$ sides. Shephard ([1968, Problem IX](https://doi.org/10.2307/3612678)) asked for a method to construct every equiprojective convex polyhedron. This is also Problem 76 of the Open Problems Project ([problem statement](https://topp.openproblem.net/p76)), where a construction for any fixed $k$ is requested. Hasan and Lubiw ([2008](https://doi.org/10.1016/j.comgeo.2007.05.002)) gave a recognition algorithm based on compensating edge-facet incidences. Buffière and Pournin ([2025, Theorems 1.3 and 4.2](https://arxiv.org/html/2307.11366v2)) gave the equivalent criterion in terms of aggregated normal cones and a formula for $k$. We use that criterion to prescribe the normal data before constructing any polytope.

Choose nonzero vectors $u_1,\ldots,u_n$ on distinct unoriented lines, spanning $\mathbb R^3$. On the unit sphere let $G_i=u_i^\perp\cap S^2$. Divide each $G_i$ into elementary open arcs at all its intersections with the other circles. We call such an arc a *panel*; it separates two chambers of the arrangement, on the positive and negative $u_i$-sides.

**Theorem 1** (Shephard’s construction problem). Fix $k$ and choose the vectors above with $3\le n\le k$. On each $G_i$ mark either all panels, or exactly one panel in each antipodal pair. If $q$ circles have all their panels marked, require $n+q=k$.

Give each marked panel $e$ a positive coefficient $t_e$, and each unmarked panel coefficient zero. At every arrangement vertex $p$, require

$$
\sum_{i:p\in G_i}\bigl(t_i^+(p)-t_i^-(p)\bigr)u_i=0 ,
\tag{1}
$$

where $t_i^+(p)$ is the coefficient immediately along the tangent $p\times u_i$, and $t_i^-(p)$ the coefficient on the other side. Assign a vector $x_C=0$ to one chamber. In crossing a panel $e$ of $G_i$ from its negative chamber to its positive chamber, add $t_eu_i$. The resulting chamber vectors are well defined, and $\operatorname{conv}\{x_C\}$ is $k$-equiprojective. Every full-dimensional convex $k$-equiprojective polytope arises by this construction, up to translation.

The $u_i$ need not be unit vectors; $t_e$ is the length divided by $\lVert u_i\rVert$ when the panel represents an edge. For fixed directions and marked panels the equations are linear. To decide whether strictly positive coefficients exist, one can require $t_e\ge1$ on the marked panels, since a solution with strictly positive coefficients can be rescaled. The whole positive solution family gives the outputs.

### Integrating the panel coefficients

The chamber adjacency graph is dual to the arrangement on the sphere. On a small oriented circuit around $p$, the crossing in the tangent direction $p\times u_i$ contributes $-t_i^+(p)u_i$; the crossing on the other side contributes $t_i^-(p)u_i$. The boundary cycles of the dual faces generate the cycle space, since the dual is a cell decomposition of $S^2$. Therefore (1) gives path independence.

Set $h(y)=\langle x_C,y\rangle$ for $y$ in the cone over the closure of $C$. Adjacent linear forms agree on their common panel since their difference is parallel to $u_i$. At a lower-dimensional cell the incident chambers are connected by panels containing the cell, so the forms agree there as well. Thus $h$ is a continuous piecewise-linear homogeneous function. On a generic affine line with direction $v$ its slope jumps by $t_e|\langle u_i,v\rangle|$ at a crossing of panel $e$ in $G_i$. Nonnegative coefficients make $h$ convex, first on generic lines and then on all lines by continuity. Hence $h=\max_C\langle x_C,\cdot\rangle$ is the support function of $P=\operatorname{conv}\{x_C\}$.

At an interior point of a panel the exposed face is the convex hull of the two adjacent gradients. It is a segment in direction $u_i$ precisely when $t_e>0$. Conversely, the relative interior of an edge normal cone is two-dimensional. It lies inside the arrangement walls, since the support function is linear on the chambers, so it must meet a panel interior. Thus the edge directions of $P$ are exactly the $u_i$, and they span $\mathbb R^3$. For an input polytope with those edge directions, its normal fan is refined by this arrangement: each wall of the normal fan is perpendicular to its edge. Its support function therefore gives chamber vectors satisfying (1).

The same integration applies to signed coefficients satisfying (1), without guaranteeing convexity. It gives the usual edge-length coordinates for piecewise-linear support functions and Minkowski deformations; see Meyer ([1974](https://doi.org/10.1090/S0002-9947-1974-0338929-4)) and Brandenburg, Grillo and Hertrich ([2026, Section 3](https://doi.org/10.1007/s00454-026-00875-1)). Here the fan used before marking is the normal fan of the zonotope generated by the $u_i$.

### Recovering the shadow size

An edge direction $u_i$ has *aggregated normal cone* equal to the union of the closed outer normal cones of all edges parallel to $u_i$. On $G_i$ this union is the closure of the marked panels. For a generic projection direction $d$, the plane of shadow normals $d^\perp$ meets $G_i$ at an antipodal pair of panel interiors. The shadow edges from direction $u_i$ are counted by the marked ones. Thus the prescribed rule gives $n+q$ sides. The count is locally constant away from directions parallel to facets: an intersection with the interior of an edge normal cone can enter or leave only at a facet normal bounding that cone. This extends the count to all projection directions in the definition.

For the converse, the aggregated-cone criterion of Buffière and Pournin ([2025, Theorems 1.3 and 4.2](https://arxiv.org/html/2307.11366v2)) says exactly that each antipodal pair contains one or two marked panels, with the same multiplicity on each circle. A direct way to see the necessity is to compare the two shadows on either side of a plane $p^\perp$, where $p$ is an arrangement vertex. On an incident circle $G_i$, let $m_i^+$ and $m_i^-$ be the number of marked panels in an antipodal pair just to either side of $p$, in the tangent orientation $\tau_i=p\times u_i/\lVert u_i\rVert$. For $d\in p^\perp$ generic within that plane, the shadow plane for direction $d+\varepsilon p$ meets $G_i$ near $p$ at angular coordinate $s$ with

$$
\tan s=-\frac{\varepsilon}{\langle d,\tau_i\rangle}.
$$

The opposite intersection is at the same coordinate relative to $-p$. The change in the shadow count from $\varepsilon<0$ to $\varepsilon>0$ is consequently

$$
-\sum_{i:p\in G_i}\operatorname{sgn}(\langle d,\tau_i\rangle)(m_i^+-m_i^-).
$$

The other intersections do not change panels for sufficiently small $|\varepsilon|$. The sum is zero for an equiprojective polytope. As $d$ rotates through a direction parallel to a particular $u_i$, only that sign changes, since the $u_i$ are on distinct lines. Taking generic $d$ on the two sides shows $m_i^+-m_i^-=0$. The antipodal count is therefore constant on $G_i$, and it is positive since $u_i$ occurs as an edge direction. This proves that the two allowed kinds of marks exhaust all inputs to Theorem 1.

### Finitely many construction types for each $k$

The arrangement has at most $n^2-n+2$ chambers and $2n(n-1)$ panels. These bounds follow by inserting one great circle at a time and by counting its intersections with the other circles. For each $n\le k$ there are finitely many labelled incidence types; they can be specified by the sign vectors

$$
\bigl(\operatorname{sgn}\langle u_1,y\rangle,\ldots,\operatorname{sgn}\langle u_n,y\rangle\bigr)
$$

realized by $y\in\mathbb R^3$. Each nonzero realizable sign vector defines one spherical cell, and specializing signs to zero gives its faces. This yields the panel incidences and the cyclic boundaries used in (1). For each of these finitely many sign data and marking patterns, realizability of the directions and feasibility of the lengths are finite polynomial conditions over the reals. Sign realizability is expressed by an existential condition for the presence of each sign vector and its negation for absence. Real quantifier elimination gives the admissible parameter families and an algebraic sample for every nonempty family. This sample step does not restrict the coordinates of the other outputs.

The face lattice follows from the arrangement and the marked panels. Merge adjacent chambers across panels of coefficient zero. Chambers with the same gradient form precisely one such merged region: the normal cone of that gradient is convex, and a generic path through its interior can cross only zero panels. Which merged chamber closures contain each original cell gives the sets of vertices of all exposed faces. Thus the construction also enumerates the combinatorial types for each fixed $k$, without having to recognize proposed polyhedra.

## 2. Minkowski indecomposability

Buffière and Pournin ([2025, Questions 6.1 and 6.2](https://arxiv.org/html/2307.11366v2)) asked whether an equiprojective polytope can be Minkowski indecomposable, and whether one can be indecomposable when every aggregated cone is a half-plane. The questions appeared in their 2023 preprint and the journal article of 2025. A polytope is indecomposable if in every expression as a Minkowski sum its summands are homothetic to it or are points.

**Corollary 2**. An indecomposable seven-equiprojective polytope exists.

*Proof.* Put $a=e_3$, $b_1=e_1$, $b_2=e_2$, $b_3=e_1+e_2+3e_3$, and $c_i=b_i+a$. Let

$$
T_1=\operatorname{conv}(0,a,-b_1),\qquad T_2=\operatorname{conv}(0,a,-b_2),
 \qquad T_3=\operatorname{conv}(0,-a,b_3).
$$

The construction is given by the support function

$$
h=h_{T_1}+h_{T_2}+h_{T_3}-h_{[0,a]} .
\tag{2}
$$

On $G_a$ the three triangle folds have coefficient one on the respective semicircles $x>0$, $y>0$, $x+y<0$. Exactly one or two of these inequalities hold away from their boundaries. Subtracting the segment leaves coefficient zero or one, with precisely one marked panel in each antipodal pair. The positive set has three separate arcs; it is given away from boundaries by $xy(x+y)>0$. In each leaf direction $b_i,c_i$ only $T_i$ contributes, with coefficient one on one semicircle. All coefficients are nonnegative, so (2) is convex by the integration argument, and the seven directions all have multiplicity one.

In a Minkowski decomposition both support functions are linear on every chamber of the seven-circle arrangement, since their convexity gaps there add to zero. Their nonnegative panel coefficients add to those of $h$, so each is supported on the marked panels. The only planes containing three or more directions in this arrangement are the triples $\{a,b_i,c_i\}$. Indeed two directions from the same leaf pair span with $a$, and one chosen from each leaf pair could be coplanar only if its third height in $\{3,4\}$ were the sum of two heights in $\{0,1\}$. This is impossible.

At a crossing of only two circles the two directions are independent, so (1) forces each coefficient’s jump to vanish. Thus in a summand each leaf coefficient is constant on its active semicircle. At each antipodal endpoint pair of a triple, all three directions switch between active and inactive. The dependence $a+b_i-c_i=0$ forces the three jump magnitudes to agree. Consequently the two active arcs of $G_a$ touching the two antipodal endpoints of this triple have equal coefficients. Number the six endpoints in cyclic order so the active arcs are $(0,1),(2,3),(4,5)$. Pairing $0$ with $3$, $1$ with $4$, and $2$ with $5$ identifies all three coefficients. Every summand’s array is now a nonnegative scalar multiple of the original, so integration gives a homothety up to translation, or a point.

**Corollary 3**. Every full-dimensional three-dimensional polytope whose edge-direction aggregates are all half-planes is Minkowski decomposable.

*Proof.* Each circle has exactly one marked semicircle and switches at its two antipodal endpoints. Group the endpoint pairs as $p_j,-p_j$, $1\le j\le m$, and put $F_j=p_j^\perp$. Let $d_j$ be the number of incident directions and $s_j\ge1$ the number switching at this pair. Thus $\sum_j s_j=n$. Each switching direction contributes nontrivially to (1) at both rays. Each nonswitching incident direction contributes at most once, since both adjacent panels are unmarked at one antipode. Each of the two balances requires at least three nonzero terms because any two distinct directions are independent. Hence $d_j+s_j\ge6$.

If one of the two balances at a selected pair uses only switching directions, give those directions the magnitudes of their jumps constantly on the corresponding marked semicircles and give the other directions zero. This reproduces the balance at that ray and its negative at the opposite ray, with no other changes. It therefore integrates to a nonzero polygon in $F_j$ up to translation. A small positive multiple can be subtracted from the original support function while preserving nonnegative coefficients. This gives a planar Minkowski summand, which cannot be homothetic to the full-dimensional polytope. The other summand is not homothetic either, since then their difference in support functions would make the polygon homothetic or a point. This alternative applies in particular if $d_j-s_j\le1$. Otherwise assume $d_j-s_j\ge2$ for every $j$.

Consider signed perturbations supported on the marked semicircles and constant across every intersection not in a selected pair. The original lengths need not have this extra constancy. Each selected pair incident to a circle other than its own endpoints contributes one subdivision point in its marked semicircle. The number of independent perturbation variables is therefore

$$
N=\sum_j d_j \ \ge\ \max(6m-n,n+2m)\ \ge\ 4m.
$$

Their balance map takes values in $\bigoplus_j(F_j\oplus F_j)$, of dimension $4m$, since the unselected balances already vanish. The sum of these target vectors is identically zero: the signed coefficient jumps telescope on each oriented circle. The summation map from this direct sum to $\mathbb R^3$ is onto. Indeed $m\ge2$, as a single switch pair would put all directions in one plane, and two distinct $F_j$ span $\mathbb R^3$. Thus the balance map has rank at most $4m-3$, so its kernel has dimension at least three.

Choose a perturbation in this kernel not proportional to the original array. Adding and subtracting small multiples keeps every marked coefficient positive and every unmarked coefficient zero. Both resulting support functions are convex and their average is the original support function, up to a translation. Neither is a homothety of the original, since homothety only scales the array. This supplies the required decomposition.

**Corollary 4**. Seven is the smallest possible shadow size, and the smallest possible number of distinct edge directions, for an indecomposable equiprojective polytope in $\mathbb R^3$.

*Proof.* A whole-plane aggregate lets us subtract a small positive segment in that direction, so it already implies decomposability. Call a two-dimensional span with at least three of the edge directions a *rich plane*. A direction can switch its marked status only at a ray perpendicular to a rich plane, because at a crossing of just two circles their coefficients cannot jump. Each partial circle switches an odd number of times in one half-turn by the antipodal marking rule. If there are at most six directions, each direction belongs to at most two rich planes, as each uses two distinct other directions. Thus every partial circle switches once per half-turn, and its aggregate is a half-plane. Corollary 3 excludes indecomposability in that case. The seven-direction example of Corollary 2 attains the bound, and the number of sides is at least the number of directions.

## Appendix. The six-equiprojective case

**Theorem 5**. Every six-equiprojective polytope is of one of the following forms: a quadrilateral prism; a sum of two triangles in distinct planes with disjoint edge directions; or a sum of two triangles in distinct planes sharing one edge direction, plus a positive segment parallel to it. Exactly four combinatorial types occur, with vertex-edge-facet counts

$$
(8,12,6),\qquad (8,13,7),\qquad (8,14,8),\qquad (9,16,9).
$$

*Proof.* Use the marked arrays and write $n+q=6$. At a rich plane of exactly three partial directions, if any switches then all three switch: a nonswitching direction is absent on both adjacent panels at one of the two normal rays, and two independent vectors cannot balance a nonzero jump there. When all the switched semicircles of a triple have constant lengths and the opposite jumps balance, those lengths alone give a planar triangle by the integration argument. Its panel array is zero on other directions.

For $n=3$ all directions are full and their weights are constant, giving three segments. For $n=4$, the partial directions require a rich plane and the only possible one has three directions. The outside direction is full with constant weight, so it supplies a transverse segment; the remaining planar polygon has four edges. For $n=5$, a rich four-direction plane, if any, similarly forces the outside direction to be full and gives a quadrilateral prism.

With $n=5$ and no rich four-direction plane, two triples are needed to cover the four partial directions. They share just one direction $a$, and there cannot be a third triple: it could contain at most one label from each of the first two. If $a$ were partial, it would have to switch in the all-partial triple, and could not also switch in the other triple by odd parity. At the antipode where it is absent, the required switch of the other partial direction in that triple could not balance using just two directions. Thus $a$ is full. In each triple the two directions unique to it have constant lengths on their marked semicircles, so the jumps of the $a$-coefficient at its two opposite rays are negatives of one another. They determine the $a$-coefficient of a triangle for that triple. Subtract the two triangle arrays; the remaining $a$-coefficient is constant. It is strictly positive on the open overlap of the two complementary semicircles, since their boundary lines are distinct. This is the asserted sum with a parallel segment.

For $n=6$ every direction is partial. A plane of five directions leaves an outside direction unable to switch. If every rich plane is a triple, each direction can occur in at most two; odd parity then forces a unique switch pair, and the triples that switch partition the six labels into two disjoint triples. There is no additional rich triple, since it would take two labels from one of those planes. This gives two triangles. Finally, if there is a four-direction plane, the two directions outside it must occur together in the only possible other rich plane, a triple with one shared direction $a$. Both outside directions and $a$ switch there. By parity $a$ does not switch at the four-direction plane. Its coefficient has equal values at the two ends of its active semicircle by the balance against the constant coefficients of the two outside directions. Its only possible internal jump is at a normal of the four-direction plane, so that jump is zero. The three other directions in the four-direction plane then balance on their own. Once again there are two triangles with disjoint edge directions. The converse in each case follows from the marking rule: in the first case the polygon contributes four and the segment two; in the second each triangle contributes three; in the third the common direction is made full by the segment and the other four directions remain partial.

For the type count in the two-triangle construction, take the $x$-axis along the common line of the planes and use coordinates $y,z$ in which the sum projects onto a rectangle. Each triangle has two $x$-bounds as functions of its ordinate. If it has no edge parallel to the common line, the width vanishes at both extremes and exactly one bound has a strict bend. If it has such an edge, both bounds are affine and one extreme has positive width. The bounds for the sum are sums of the corresponding bounds. With no parallel edge in either triangle there are four triangular lateral faces. Opposite-side bends give four quadrilaterals as the other faces, whereas bends on the same side give five. This gives the last two counts by Euler’s formula, and the rectangle with its indicated subdivisions determines all incidences. If exactly one triangle has a parallel edge, the lateral faces are three triangles and one pentagon, and the graphs of the bounds give three quadrilaterals. There are six vertices over the corners of the rectangle and two over the ends of the unique bend, giving $(8,13,7)$. If both have parallel edges and a positive parallel segment is added, both bounds are affine and all four corner fibers have positive width, giving a cube combinatorially. The prism also has the cube type.

For examples with two bends, take the triangles

$$
\operatorname{conv}\{0,(1,1,0),(0,2,0)\},
  \qquad
  \operatorname{conv}\{0,(\pm1,0,1),(0,0,2)\}.
$$

The two signs give the same-side and opposite-side bends, respectively. For one bend, replace the first triangle by the triangle on $0,(1,0,0),(0,1,0)$. The cube gives the remaining type. The known 6-equiprojective gyrobifastigium ([Hasan et al. (2022), Section 5](https://arxiv.org/pdf/1009.2252#page=7)) is an example of the opposite-bend type.

### AI usage

OpenAI Dot assisted with developing, checking, and writing the arguments.

## References

1. G. C. Shephard. [Twenty problems on convex polyhedra: Part I](https://doi.org/10.2307/3612678). *Mathematical Gazette* 52 (1968), 136-147.
2. The Open Problems Project. [Problem 76: Equiprojective polyhedra](https://topp.openproblem.net/p76).
3. M. Hasan and A. Lubiw. [Equiprojective polyhedra](https://doi.org/10.1016/j.comgeo.2007.05.002). *Computational Geometry* 40 (2008), 148-155.
4. T. Buffière and L. Pournin. [Many equiprojective polytopes](https://doi.org/10.1007/s00454-024-00681-7). *Discrete & Computational Geometry* 74 (2025), 337-357. [First preprint, 2023](https://arxiv.org/abs/2307.11366v1).
5. W. Meyer. [Indecomposable polytopes](https://doi.org/10.1090/S0002-9947-1974-0338929-4). *Transactions of the American Mathematical Society* 190 (1974), 77-86.
6. M.-C. Brandenburg, M. Grillo and C. Hertrich. [Decomposition polyhedra of piecewise linear functions](https://doi.org/10.1007/s00454-026-00875-1). *Discrete & Computational Geometry* 76 (2026), 2526-2567.
7. M. Hasan, M. M. Hossain, A. López-Ortiz, S. Nusrat, S. A. Quader and N. Rahman. [Some non-trivial examples of equiprojective polyhedra](https://arxiv.org/abs/1009.2252). *Geombinatorics* 31 (2022), 170-177.
