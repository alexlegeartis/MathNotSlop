# Original question

For a convex polyhedron with $v\ge4$ vertices, Shephard asked in 1968:

> “does there always exist a plane section of $P$ which is a convex $n$-gon with $n \ge \sqrt v$?” *Shephard, [Problem VI (1968)](https://www.cambridge.org/core/journals/mathematical-gazette/article/abs/div-classtitletwenty-problems-on-convex-polyhedra-part-iidiv/5096937AAC1E620F249706B2A6A1DE6B)*

Immediately afterward he asks more generally whether a universal exponent $0<d<1$ works in place of $1/2$. The planes in these questions are arbitrary affine planes.



**Theorem 1**. *For every integer $k\ge0$, there is a bounded simple rational convex polyhedron $P_k\subset\mathbf R^3$ with $2^{k+1}+2$ vertices such that every affine plane section has at most $4+4k$ sides.*



At $k=10$ the bound is $44<\sqrt{2050}$. Moreover $4+4k=o((2^{k+1}+2)^d)$ for every fixed $d>0$. Thus both questions have negative answers. This is an upper construction, not a sharp lower estimate or an evaluation of the full extremal function.

# Local cutting mechanics

Start with any rational tetrahedron $P_0$ and designate one active vertex. Place a total chronological order on faces, breaking ties by labels (the four original faces can be ordered arbitrarily). At each stage cut off every active vertex by an independent very small truncation; the cut creates one triangle. A vertex of a simple 3-polyhedron has three incident facets; its three edges are the pairwise intersections of those facets near the vertex. For each cut at a vertex $v$, the three new vertices are independently chosen on the relative interiors of those old edges close to $v$. In the three edge coordinates of the simplicial tangent cone, the cut plane has intercepts $t_1,t_2,t_3>0$ and equation $\sum_j x_j/t_j=1$. The deleted cap in the cone lies in the tetrahedron spanned by $v$ and the three intercepts. For sufficiently small independent choices this tetrahedron lies in the region where the old polyhedron equals its tangent cone, and in any given neighborhood of $v$. Different cap neighborhoods can be disjoint; on an edge with both endpoints cut keep the new endpoints distinct. Choose cuts small enough to preserve a relative interior point in each old facet. The new polyhedron remains simple: each new vertex lies on the new triangle and the two old facets of its carrier edge, and every retained old vertex is unchanged locally.

If the incident faces of $v$ in order are $A,B,C$ with $C$ newest, call $D$ the new cut face. The new vertices have facet lists $(A,B,D),(A,C,D),(B,C,D)$. Make exactly the last two active, and retire all other vertices, including the first child. Every new active vertex has its own birth triangle $D$ as its newest face. The active population doubles at each stage. Every truncated vertex is replaced by three, so before the $k$-th total truncation stage the vertex recurrence is $v_{j+1}=v_j+2\cdot2^j$, with $v_0=4$, giving $v_k=2^{k+1}+2$.

# Four active vertices per facet

A cut triangle $F$ starts with exactly two active vertices, and at its next step these can give four active descendants on $F$: each parent on which $F$ is the newest old face retains $F$ in both active children. After this one opportunity, at any active vertex on $F$ its birth triangle is strictly more recent than $F$, so $F$ is retained by at most one of that vertex’s two active children. A vertex not incident to $F$ cannot give a child on $F$: its children inherit only subsets of its own old incident facets together with their birth triangle. Hence every newer facet always has at most four active vertices. For each original facet the same count starts with at most one active vertex, doubles at most on the first step, and is subsequently nonincreasing.

# Generic invariant: every coplanar quadruple is cofacial

At each stage we select the new intercepts so that every four distinct coplanar vertices of the present polyhedron lie on one of its facets. This is vacuously satisfied by the initial tetrahedron. Fix one quadruple of vertices in the post-cut combinatorial type. A retained old vertex has as carrier its singleton; a new vertex has as carrier the old edge on which it is chosen. Homogenize $\mathbf R^3$ by using $(x,1)\in\mathbf R^4$, and associate to each carrier $U_i$ the linear span of its one or two old endpoint vectors.

#### Linear transversal criterion.

A list of linear subspaces $U_1,\dots,U_s$ admits one linearly independent vector from each if and only if $\dim\sum_{i\in I}U_i\ge |I|$ for every subset $I$. Necessity is direct. For sufficiency, induct on $s$. If a nonempty proper subset is tight, take independent representatives for it by induction, then quotient by its span. Each subset $J$ of the remaining indices has projected sum dimension at least $|J|$ by applying the condition to the union of $J$ with the tight subset. Lift the representatives. If no proper nonempty subset is tight, choose a nonzero vector from the last subspace and quotient by its span: each nonempty subset of the remaining indices had dimension at least its cardinality plus one, and loses at most one. Induction applies again. This also handles $s=1$, where the condition is precisely nonzero dimension.

For our four carriers, the determinant of their actual homogenized vertices as a polynomial of the independent intercept parameters can be identically zero only when this criterion fails. In detail the edge endpoint vectors span the carrier space; independent choices in the subspaces yield, by multilinearity of the determinant, an independent selection of old endpoints. The intercept polynomial takes a nonzero value when specialized to those endpoints (intercept parameter zero or one), so cannot vanish identically, even on an arbitrarily small open positive box of admissible intercepts.

Failure on a subset of size one or two is impossible: each carrier is nonempty, and two different surviving vertices cannot have the same singleton. Failure for three would require their old endpoint union to have affine span of dimension at most one. No three distinct old vertices of a convex polyhedron are collinear, because one would fail to be an extreme point. Thus such three carriers would have to use only an old pair $p,q$. But at most two resulting vertices can use only that pair: either singleton surviving endpoints, or, if $pq$ is an edge, at most one new intercept for each endpoint actually cut, in place of its singleton. This excludes the three-subset failure.

Thus a forced coplanarity requires all old endpoints of the four carriers to belong to one old affine plane. If there are at least four distinct old endpoints, the inductive invariant says four of them lie in a facet. No three are collinear, so this uniquely determines their plane and all endpoints belong to that facet. If there are only three endpoints, at least two distinct carrier edges are needed for four vertices: one carrier edge can account for at most two vertices supported on its endpoints, and the remaining old endpoint at most one singleton. Two such carrier edges share a vertex, and any two incident edges of a simple 3-polyhedron share a facet. This places all three endpoints in one old facet. Two or fewer distinct endpoints cannot account for this quadruple. In all forced cases the four resulting vertices belong to the surviving clipped old facet.

Finally the quadruples with a nonidentically zero determinant are finite in number. Their zero sets have empty interior, so one can avoid them simultaneously while remaining in any nonempty open box of allowed small positive intercepts. Since the choices can be taken rational and incidence equations with rational old vertices give rational new coordinates, the stages may all be rational. This proves the generic invariant.

# Uniform control of every plane

Sections already have at most four sides for a tetrahedron. By the generic invariant and the active facet count, no plane can contain five active vertices at any stage: any four of the five on a plane force it to be a facet plane (three noncollinear), so all five would be on that facet. If five or more active vertices exist, there is therefore a common radius $\varepsilon>0$ such that no affine plane can meet the closed $\varepsilon$-balls around five of them. Otherwise take a sequence of planes meeting five active balls of radii tending to zero, select a fixed subset of five by finiteness, and pass to a subsequence of unit plane normals and bounded offsets. The limit plane would contain those five vertices. If fewer vertices are active there is nothing to prove.

At each stage choose the cap neighborhoods within these $\varepsilon$-balls, and then choose the generic intercepts as above. Every plane $H$ meets at most four of the resulting deleted caps. Restricting the truncation halfspaces to $H$ clips the old section by planar halfplanes; only cuts whose deleted cap meets $H$ can remove any point of the old section. Parallel or containing cut planes either have no effect or remove the section and do not increase its complexity. Clipping a convex polygon by a single halfplane retains subsegments of its old sides and contributes at most one new side. If the old section is lower-dimensional it stays so. Thus the number of sides of every section of $P_k$ is at most $4+4k$, as claimed. This uniformly controls planes chosen after the construction as well as supporting/tangent planes and planes through vertices.

# Related Work

The exact square-root question is restated in Croft, Falconer and Guy (Croft, Falconer, and Guy 1991, B10, p. 61); Shephard’s original (Shephard 1968, Problem VI) also asks whether any power bound exists. Klee’s section and projection characterizations (Klee 1959) address when sections of a convex set are polyhedral, not the quantitative lower bound in Problem VI. Tóth (Tóth 2008) studies low line-stabbing numbers for subdivisions of space; those partitions are a different object from our actual affine sections of a convex polyhedron. Orthogonal projections, arbitrary cycles in a polyhedral graph, and section polygons are not interchangeable. Targeted searches, including recent literature, did not identify an exact earlier answer; we make no priority assertion.

# AI Usage

OpenAI Dot developed the chronological truncation construction, the carrier-space genericity argument, and the uniform bound on all affine sections, and checked the exact original wording.

# AI Reviewers

An independent OpenAI reviewer checked the source and both formulations, the rational intercept and cofacial arguments, the active-vertex multiplicities, and the uniform section bound. No computer-assisted enumeration or formal verification was used.





Croft, Hallard T., Kenneth J. Falconer, and Richard K. Guy. 1991. “Polygons, Polyhedra, and Polytopes.” In *Unsolved Problems in Geometry*, 48–78. Springer.





Klee, Victor. 1959. “Some Characterizations of Convex Polyhedra.” *Acta Mathematica* 102: 79–107.





Shephard, Geoffrey C. 1968. “Twenty Problems on Convex Polyhedra Part II.” *The Mathematical Gazette* 52 (382): 359–67. <https://doi.org/10.2307/3611851>.





Tóth, Csaba D. 2008. “Convex Subdivisions with Low Stabbing Numbers.” *Periodica Mathematica Hungarica* 57: 217–25.




