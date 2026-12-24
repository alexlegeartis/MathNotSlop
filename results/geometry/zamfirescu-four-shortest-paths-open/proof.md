# Original question

Write $\mathcal S$ for the space of closed convex surfaces in three-space with the Pompeiu–Hausdorff metric. Zamfirescu calls an intrinsic shortest path a *segment*, and uses *most* in the sense of residual subsets of this Baire space. In 1995 he asked:

“Is it true, for most convex surfaces $S\in\mathcal S$, that any two points of $S$ are joined by at most 3 segments?”

**Theorem 1**. *There is a nonempty Hausdorff-open neighborhood of the cube surface in which every convex surface has a pair of points joined by at least four distinct intrinsic shortest paths. Hence the set of convex surfaces on which all pairs have at most three is not residual.*

# Uniform metric and curve stability near a full-dimensional convex body

Translate so the cube $K_0=[-1/2,1/2]^2\times[-1/2,1/2]$ has center zero. For convex bodies $K$ close to $K_0$ in Hausdorff distance, uniformly $B(0,r)\subset K\subset B(0,R)$ for fixed $0<r<R$. In fact $(1-\eta)K_0\subset K\subset(1+\eta)K_0$ with $\eta\to0$, by the support-function characterization and $h_{K_0}\ge1/2$ on the unit sphere. Their radial parametrizations $p_K(u)=\rho_K(u)u$, $u\in S^2$, converge uniformly to $p_{K_0}$. They are also uniformly Euclidean Lipschitz: the Minkowski gauge is subadditive and $1/r$-Lipschitz, including without symmetry via the estimates in both directions, and $\rho_K(u)=1/\|u\|_K$ with $\|u\|_K\ge1/R$. The inverse radial direction $x\mapsto x/|x|$ is uniformly Lipschitz on the boundaries. Lifting a short spherical arc proves $d_K(x,y)\le C|x-y|$ on each boundary, with a uniform constant $C$. Here $d_K$ denotes the intrinsic metric.

For clarity, uniform intrinsic distance convergence under the radial identification follows also without a smoothness theorem. Project points and paths on $\partial K$ to $(1-\eta)K_0$ using Euclidean nearest-point projection; it is 1-Lipschitz, lands on its boundary, and moves boundary points by at most $2\eta\max_{x\in K_0}|x|$ by comparison with the corresponding radial points. On the scaled cube the endpoints of the projected path may be replaced by the corresponding radial endpoints at intrinsic cost $O(\eta)$ by the uniform bound. This gives $$(1-\eta)d_{K_0}(p_{K_0}(u),p_{K_0}(v))
 \le d_K(p_K(u),p_K(v))+O(\eta).$$ For the opposite inequality project paths on $\partial((1+\eta)K_0)$ into $K$, in the same fashion. The constants are uniform in $u,v$. This establishes the desired uniform convergence. Hausdorff proximity of surfaces implies that of bodies by taking convex hulls; thus the argument gives an open neighborhood in the original metric.

Shortest paths on a compact convex boundary exist (it is a compact length space, by the uniform intrinsic/ambient comparison just proved, or use compactness of approximately shortest curves). If boundaries and endpoints converge, shortest paths parametrized with constant speed on $[0,1]$ are uniformly Euclidean Lipschitz by the distance bounds. Any uniformly convergent subsequence limits to a curve on the limiting boundary. Lower semicontinuity of length and convergence of endpoint distances show it is minimizing. The limit has constant speed: the Lipschitz bound in intrinsic distance passes to the limit by uniform intrinsic convergence and total length equals the limiting bound; equivalently, equality in the triangle inequalities for the subintervals forces exact lengths. This also applies to concatenations of shortest pieces whose total lengths converge to the limiting distance, when parametrized by normalized arclength.

# Cube corridors and four gate functions

Let $x_0,y_0$ be the centers of the bottom and top faces. Every path from $x_0$ to $y_0$ first reaching the top has to leave the bottom at a bottom edge. The initial piece before first reaching the bottom boundary has length at least $1/2$; the final piece after last meeting the top boundary has length at least $1/2$; between those two points the vertical displacement is one. Equality forces both face pieces to shortest perpendicular edge paths, and the middle piece to the vertical straight segment over the same horizontal edge midpoint. These four paths all exist, and exhaust the length-two minimizers.

Choose four pairwise disjoint compact gates $Z_i$ on the four side faces, each a small closed disk around the center of that side face, lying in its relative interior. Each central geodesic meets the interior of its own gate at normalized time $1/2$ and never meets another. Choose an open corridor on the cube surface around each central geodesic, contained in the union of the bottom, top and its designated side face, away from their other edges, except that endpoint neighborhoods in bottom and top may be shared by all corridors. Such strips can be taken as small ambient neighborhoods of the path inside the surface. Exactly the two necessary bottom–side and side–top hinge edges are allowed in its corridor. On every nearby surface carry $Z_i$ by the radial homeomorphism. For endpoints in the radial images of small fixed neighborhoods of $x_0,y_0$, define $$f_i^K(x,y)=\min_{z\in Z_i^K}[d_K(x,z)+d_K(z,y)].$$ These functions are continuous in the endpoints and converge uniformly to the cube functions under the radial identifications, by the uniform distance lemma and minimization over the common compact gate parameter.

Two stability claims, both uniform after sufficiently shrinking the surface and endpoint neighborhoods:

#### Perturbed surfaces.

Every actual minimizer in the perturbed surface meets at least one gate and no minimizer meets two. Otherwise choose a convergent sequence to the cube and central endpoints and use shortest-curve compactness. Its limit is a central minimizer. Convergence of radial directions forces it to meet its correct open gate for large indices (the midpoint test); if it met another gate earlier or later, pass to a subsequence of those times and use closedness of the other gate, also impossible. Thus $d_K(x,y)=\min_i f_i^K(x,y)$. If all four values tie, each gate supplies an actual minimizer via arbitrary shortest halves through an attaining gate point, and the four are distinct.

#### The exact cube.

In the exact cube, all paths attaining the gate cost near the central endpoints can be chosen by concatenating shortest halves, and every such minimizing concatenation lies in the correct designated corridor. Otherwise choose a counterexample sequence of endpoints converging to the centers. The cost converges to two, so the limit path by arclength compactness is a length-two central path. It meets that particular closed gate (take convergence of attaining gate points and their arclength times), so must be the one central geodesic in the corridor. Uniform convergence to that compact path inside an open corridor gives a contradiction. Unfolding the three faces of the corridor yields a length-preserving development of its paths into the plane; the bottom–side and side–top hinges glue by the usual flat rotations. Thus each gate cost is at least the straight endpoint distance in this development. Conversely the unfolded straight segment for sufficiently small endpoint displacements stays in the corresponding corridor, crosses the two hinge interiors, and intersects the interior of its gate, by continuity from central straight segment. So the gate cost on the cube is exactly the unfolded straight distance.

# Matching the four branch lengths by a stable sign box

Use horizontal coordinates $a=(a_x,a_y)$ of the cube bottom endpoint and $b=(b_x,b_y)$ of the top endpoint, centered on the axis. The square of the unfolded $+x$ corridor distance is $(2-a_x-b_x)^2+(a_y-b_y)^2$; the $-x$ version is $(2+a_x+b_x)^2+(a_y-b_y)^2$. The $+y,-y$ formulas interchange $x$ and $y$. These follow by adding the unit side-face height to the two distances of the endpoints from their designated bottom/top edges, preserving the transverse coordinate through both hinge unfoldings.

Set $$A=a_x+b_x,\quad B=a_y+b_y,\quad
 C=(a_y-b_y)-(a_x-b_x),\quad D=(a_y-b_y)+(a_x-b_x).$$ These are invertible linear endpoint coordinates. Fix $D=4d$ with small $d>0$, and use a sufficiently small cube $[-e,e]^3$ in $(A,B,C)$. The slice center corresponds to $a=(d,d),b=(-d,-d)$, so choose the whole box in the stable endpoint neighborhoods from the previous section. For each nearby surface use the same endpoint parameters carried radially. On each surface define $$F_1=f_{+x}^2-f_{-x}^2,\quad F_2=f_{+y}^2-f_{-y}^2,\quad
 F_3=f_{+x}^2-f_{+y}^2 .$$ On the cube the formulas give $F_1=-8A,\ F_2=-8B,\ F_3=(B-A)(4-A-B)+CD$. Apply in every surface the pointwise invertible row operation $$(F_1,F_2,F_3)\longmapsto
 \left(F_1,F_2,F_3-\frac{4-A-B}{8}(F_1-F_2)\right)=:\widetilde F .$$ On the cube $\widetilde F=(-8A,-8B,CD)$ exactly. Thus its components have strict opposite signs on the corresponding opposite faces of the box. Uniform convergence of the gate costs preserves these signs for all surfaces sufficiently close to the cube; the perturbation tolerance may depend on $d,e>0$ fixed. Poincaré–Miranda gives a zero of the transformed map in the box. One may prove it from Brouwer by multiplying signs as needed, then taking the continuous self-map of the box that moves opposite each component and clamps back to the box: strict signs exclude a boundary fixed point, and an interior fixed point is a zero. The row operation is invertible so all original differences vanish and all four costs tie. The first stability claim gives four distinct globally minimizing segments for each such surface. This proves the theorem.

# Farthest-point multiplicity: Problem 1

There is a separate, stronger question on the same page of the original paper. Writing $F_x$ for the global farthest points from $x$ in the intrinsic metric, Zamfirescu asks in Problem 1 whether, on most surfaces, every $x$ and every $y\in F_x$ are joined by at most three segments. The same four-gate construction, with a further geometric argument, answers this question as well.

**Theorem 2**. *There is a Hausdorff-open neighborhood of the cube in which every convex surface has two mutually unique farthest points joined by at least four shortest paths.*

On the exact cube the face centers $x_0,y_0$ are mutually unique farthest points. A side-face point at height $t\in[0,1]$ above the bottom has distance from $x_0$ at most $\sqrt{(1/2+t)^2+1/4}\le\sqrt{5/2}<2$, by unfolding the bottom and that side. Bottom-face points are closer still. For a top point $b=(b_x,b_y)$ put $a=\max(|b_x|,|b_y|)$, and unfold through the side in its maximum signed coordinate direction. The transverse coordinate along the unfolded straight path stays between $0$ and the corresponding coordinate of $b$, hence within the faces. Its squared length is at most $(2-a)^2+a^2<4$ for $a>0$. At $a=0$ we have the point $y_0$ at distance $2$. Reflection gives the converse.

Uniform intrinsic metric convergence with radial identification implies that for all sufficiently close surfaces and endpoints $x,y$ sufficiently close to $x_0,y_0$ respectively, $$d_K(x,z)<d_K(x,y)\quad\text{if }d_K(y,z)\ge1/2 .$$ Otherwise, a sequence of counterexamples converging to the cube and face centers would, after taking a subsequence of radial directions of $z$, supply a point at distance at least $1/2$ from $y_0$ and at distance at least $2$ from $x_0$, a contradiction. The same holds with $x,y$ exchanged.

Convex surfaces, with their intrinsic metrics, are Alexandrov surfaces of curvature at least zero. The completed space of directions at a point is a circle of length at most $2\pi$ (Rouyer and Vîlcu 2017, sec. 2). Angles between geodesics are at least their Euclidean comparison angles, and the opposite side of a geodesic hinge is at most the Euclidean hinge length with the true angle (Toponogov comparison).

At a four-way gate tie $x,y$ choose one minimizing segment through each gate, and mark the four points at distance $s=1/4$ back from $y$ along these segments. In the limit $K\to K_0$, $x\to x_0$, $y\to y_0$, the four paths converge subsequentially to their designated central cube paths, by the compactness and disjoint-gate arguments above. Distances between distinct marked points in the limit are $\sqrt2s$ or $2s$, since they lie in the flat top face. Their Euclidean comparison angles at $y$ thus tend to $\pi/2$ or $\pi$. Consequently, uniformly in sufficiently small surface and endpoint neighborhoods, all six comparison angles, and therefore all true angles between the four initial directions towards $x$, are at least $5\pi/12$.

In the tangent direction circle these four directions have four successive gaps, each at least $5\pi/12$. Since the total length is at most $2\pi$, the largest gap is at most $2\pi-3(5\pi/12)=3\pi/4$. Hence every direction of a geodesic out of $y$ is at angular distance at most $3\pi/8$ from one of the chosen minimizing segments back to $x$. This does not assume smoothness or that every direction of the completed circle is represented by a geodesic.

Shrink the neighborhoods so $L=d_K(x,y)\ge3/2$. For any point $z$ with $0<r=d_K(y,z)<1/2$, take a shortest path from $y$ to $z$ and the chosen segment from $y$ to $x$ with angle $\alpha\le3\pi/8$. Hinge comparison gives $$d_K(x,z)^2\le L^2+r^2-2Lr\cos\alpha
 \le L^2+r^2-2Lr\cos(3\pi/8)<L^2,$$ because $r<1/2<3\cos(3\pi/8)\le2L\cos(3\pi/8)$. Together with the argument for $d_K(y,z)\ge1/2$, this proves $F_x=\{y\}$. Reversing endpoints uses the same argument in the bottom face and proves $F_y=\{x\}$.

The endpoint neighborhoods in the sign-box proof can be chosen as small as needed: choose its fixed coordinate $D$ and box width sufficiently small first, then choose the Hausdorff tolerance. Thus every surface in a common nonempty Hausdorff-open neighborhood supplies the asserted pair. Problem 1 is refuted, separately from Problem 2.

# Related Work

Zamfirescu (Zamfirescu 1995, sec. 5) discusses configurations with four paths and proves generic assertions about the farthest point of most starting points. Neither produces a Hausdorff-open set carrying such multiplicity for some unrestricted pair. Cut-locus realizations of O’Rourke and Vîlcu (O’Rourke and Vîlcu 2023) allow specified branching on chosen convex polyhedra; their later work (O’Rourke and Vîlcu 2025) asks when the cut locus follows polyhedral edges. Neither asserts persistence of a four-path pair under arbitrary Hausdorff perturbations through convex surfaces. Rouyer and Vîlcu (Rouyer and Vîlcu 2017) extend the generic-in-starting-point result to most Alexandrov surfaces; it is distinct from the universal-in-$x$ requirement of Problem 1. We answer Problems 1 and 2, but not Problems 3 and 4 about pairs realizing the global diameter, and do not assert exactly four paths. Targeted searches, including recent work, found no exact earlier answer; no absolute priority is claimed.

# AI Usage

OpenAI Dot developed the four-gate model, derived the exact three-variable sign-box identities, and proved the stability estimates and checked the historical source.

For the extension to Problem 1, OpenAI Dot proved the cube-center farthest-point estimate and used Alexandrov hinge comparison to obtain mutual unique antipodality.

# AI Reviewers

An independent OpenAI reviewer checked the source and Baire-category scope, the intrinsic distance comparison and curve limits, the gate choices, and the sign-box argument. No formal verification is claimed.

A separate independent OpenAI reviewer checked the Problem 1 primary statement, comparison-angle cover, hinge inequality and global farthest-point compactness.

## References

O’Rourke, Joseph, and Costin Vîlcu. 2023. “Cut Locus Realizations on Convex Polyhedra.” *Computational Geometry* 114: 102010.

———. 2025. “Skeletal Cut Loci on Convex Polyhedra.”

Rouyer, Joël, and Costin Vîlcu. 2017. “Farthest Points on Most Alexandrov Surfaces.” <https://arxiv.org/abs/1412.1465v2>.

Zamfirescu, Tudor. 1995. “Points Joined by Three Shortest Paths on Convex Surfaces.” *Proceedings of the American Mathematical Society* 123 (11): 3513–18. <https://doi.org/10.2307/2161100>.

