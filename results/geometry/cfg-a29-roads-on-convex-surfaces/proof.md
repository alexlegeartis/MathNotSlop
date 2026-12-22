# The question

In *Roads on planets*, Croft, Falconer, and Guy ask whether the length of the shortest curve on a convex surface is $\tfrac12 A\epsilon^{-1}+o(\epsilon^{-1})$, with $A$ the surface area (Croft, Falconer, and Guy 1991, Problem A29, p. 39). A road is a continuous rectifiable path on the surface, and we count its traversal length. The statement below concerns the separately posed leading-term question, not the exact finite-radius minimum on a sphere, the optimality of spirals, the comparison with networks, or a finer two-sided remainder.



**Theorem 1**. *Let $M=\partial K$ for a compact convex body $K\subset\mathbb R^3$ with nonempty interior. Denote by $L_\epsilon$ the infimum of lengths of roads on $M$ that come within distance $\epsilon$ of every point of $M$. For either intrinsic distance on $M$ or ambient Euclidean distance, $$\lim_{\epsilon\downarrow0}2\epsilon L_\epsilon=\operatorname{area}(M).$$ For intrinsic distance, $L_\epsilon\ge \operatorname{area}(M)/(2\epsilon)-\pi\epsilon/2$ for every $\epsilon>0$.*



# Intrinsic lower bound

Write $d_M$ for intrinsic distance and $B(q,r)$ for the closed intrinsic ball. A convex surface with its intrinsic metric is a geodesic Alexandrov surface of curvature at least zero. The directions at a point form a circle of angular length $\alpha\le2\pi$; we use the Euclidean hinge comparison for this curvature bound (Alexander, Kapovitch, and Petrunin 2024, Theorem 8.14(c) and §8E).



**Lemma 1**. *For $p,q\in M$ and $r>0$, $$\operatorname{area}B(q,r)\le\pi r^2,\qquad
 \operatorname{area}\bigl(B(q,r)\setminus B(p,r)\bigr)\le 2r\,d_M(p,q).$$*





*Proof.* Assume first $p\ne q$ and set $d=d_M(p,q)$. Use a minimizing geodesic from $q$ to $p$ as the zero direction. Represent directions at $q$ by angles in a half-open interval of length $\alpha$ centered at zero. For every minimizing segment from $q$, use its length $\rho$ and initial angle $\theta$ to assign it the planar point $(\rho\cos\theta,\rho\sin\theta)$. Include the origin for the constant path. Work on this realized planar domain only.

For two such segments, the actual angle is at most the ordinary smaller planar angle: if $b=|\theta-\theta'|$, then $\min(b,\alpha-b)\le\min(b,2\pi-b)$. Hinge comparison says the distance between their endpoints is at most the Euclidean opposite side for the actual angle. It is therefore no larger than the distance between the two representing planar points. This proves that the endpoint map is well-defined and $1$-Lipschitz. It maps the realized points in the planar disk of radius $r$ onto $B(q,r)$, proving the first bound. If $p=q$, the crescent bound is immediate and one may use any direction as zero for the ball bound.

For any planar representative $w$ of $x$ we also have $d_M(p,x)\le |w-(d,0)|$. The intrinsic crescent is consequently covered by the endpoint image of the planar crescent $B_{\mathbb R^2}(0,r)\setminus B_{\mathbb R^2}((d,0),r)$ intersected with the realized domain. Hausdorff outer measure cannot increase under this map. At height $y\in[-r,r]$ the planar crescent has slice length $\min(d,2\sqrt{r^2-y^2})\le d$. Integrating gives the second bound. ◻



Sample an arclength-parametrized road of length $L$ with mesh at most $\delta$. Its closed intrinsic $\epsilon$-neighborhood is contained in the union of balls of radius $r=\epsilon+\delta$ at the sample points. Begin with the first disk and bound each later addition by its difference from the preceding disk. The sum of distances between successive centers is at most $L$. The lemma bounds the area by $\pi(\epsilon+\delta)^2+2(\epsilon+\delta)L$. Letting $\delta\downarrow0$ yields the asserted finite-radius bound.

# Graph squares and the upper bound

Each $p\in M$ has a local Lipschitz graph chart over a planar disk. Indeed, project perpendicular to the ray from a fixed interior point to $p$. Their projections agree, and an interior ball shows that the projected $p$ is interior to the projected body. The upper branch is a finite concave graph locally, and the lower branch is separated near $p$. Shrinking the disk gives a Lipschitz graph; finitely many such charts with smaller compact cores cover $M$.

At almost every surface point there are charts of arbitrarily small slope $s>0$. In the preceding charts differentiability holds almost everywhere and gives a unique supporting plane. With that plane as projection plane, the projected point is interior: a support line to the projection there would produce a second supporting plane. The local concave graph has derivative zero at the point. Its supergradients are locally bounded, and any limiting supergradient there is zero, by passing to the limit in the supergradient inequality. Shrinking therefore makes the slope at most $s$. On any closed square in this chart the graph lift is $J=\sqrt{1+s^2}$-Lipschitz for intrinsic distance, by lifting straight segments, and projection is $1$-Lipschitz. These charts also identify intrinsic two-dimensional Hausdorff area with usual surface area: the rough charts preserve null sets, and for every $s>0$ the small-slope charts cover almost all of the surface and compare both areas to planar area within factors $1$ and $1+s^2$; partition into countably many Borel pieces and let $s\downarrow0$.

Fix $\eta,s>0$. Finitely many small-slope chart neighborhoods cover all but $\eta$ area. Within them choose finitely many closed planar squares whose graph interiors are disjoint, losing at most another $\eta$ area. To do so, process the charts in order, subtracting earlier closed squares. In each open remainder take finitely many squares from an interior-disjoint dyadic exhaustion up to null sets, losing at most $\eta/m$ if there are $m$ charts. Square boundaries have zero area, and the sum of the planar areas selected is at most $\operatorname{area}(M)$ by projection.

Delete the interiors of the selected graph squares from $M$. The remainder is compact and has area at most $2\eta$. In each of the fixed rough compact cores its planar projection is compact and has area at most $2\eta$. Use sufficiently fine closed grid squares meeting that compact set, inside the wider rough chart. The area of their union is at most $3\eta$, by continuity of measure of shrinking neighborhoods of the compact projection. Thus the remainder can be covered by finitely many additional chart squares of total planar area at most $C\eta$, with lift constant bounded by a fixed $J_0$ from the rough atlas.

On a square of side $\ell$ and lift constant $J$, divide the square into $\lceil J\ell/(2\epsilon)\rceil$ equal horizontal strips, and follow their midlines in alternating directions, connecting them along the side. The lifted path intrinsically $\epsilon$-covers the graph square and has length at most $$\frac{J^2\ell^2}{2\epsilon}+2J\ell.$$ Connect the finitely many lifted sweeps by paths of bounded length independent of $\epsilon$. For fixed $s,\eta$, the resulting intrinsic road gives $$\limsup_{\epsilon\downarrow0}2\epsilon L_\epsilon
 \le (1+s^2)\operatorname{area}(M)+J_0^2C\eta .$$ Let $s,\eta\downarrow0$. This settles the intrinsic asymptotic and gives the ambient upper bound as well.

# Ambient lower bound

The intrinsic lower bound alone does not address the ambient coverage condition. Use the same disjoint good chart interiors $W_i$, and shrink their closed squares slightly to compact graph patches $R_i\subset W_i$ losing at most an additional $\eta$ area altogether. Fix $\delta>0$ so that every $R_i$ is at ambient distance at least $2\delta$ from $M\setminus W_i$. If $\epsilon<\delta$, coverage of $R_i$ can come only from visits of the road to $W_i$ that pass within $\delta$ of $R_i$.

The open time preimages of the pairwise disjoint $W_i$ give disjoint visit intervals. A relevant visit not starting at a global curve endpoint must spend at least $\delta$ in traversal length from its entry to within $\delta$ of $R_i$. Allowing two boundary visits, there are at most $L/\delta+2$ relevant visits, of total length at most $L$. Project their closures onto their corresponding chart planes. The Euclidean disk-chain argument gives each projected $\epsilon$-tube area at most $2\epsilon$ times its length plus $\pi\epsilon^2$. The projected tubes collectively cover the shrunken planar squares. The graph lifts multiply area by at most $1+s^2$, hence $$\operatorname{area}(M)-3\eta
 \le (1+s^2)\big[(2\epsilon+\pi\epsilon^2/\delta)L+2\pi\epsilon^2\big].$$ Take the infimum over ambient roads and the lower limit as $\epsilon\downarrow0$. Then let $s,\eta\downarrow0$ to finish.

# Related work

On the round unit sphere, Gerlach and von der Mosel construct embedded, thick sphere-filling ropes (Gerlach and Mosel 2011). Pimentel proves that a rectifiable simple closed spherical curve covering in intrinsic radius $0<\epsilon\le\pi/2$ has length at least $2\pi/\sin\epsilon$, with the bound attained by those ropes at $\epsilon=\pi/(2n)$ (Pimentel 2026, Corollary 5). In particular the round intrinsic leading term is already available in that class. Here the leading term holds on every convex boundary in $\mathbb R^3$, with arbitrary rectifiable paths and either distance convention.

# AI Usage

OpenAI Dot developed the moving-ball comparison and the tangent-square construction, including the localized lower bound for ambient distance, and drafted the proof.

# AI Reviewers

An independent OpenAI reviewer checked the original question’s scope, the hinge and area comparisons, the chart construction and leftover coverage, and the ambient visit estimate.





Alexander, Stephanie, Vitali Kapovitch, and Anton Petrunin. 2024. *Alexandrov Geometry: Foundations*. Vol. 236. Graduate Studies in Mathematics. American Mathematical Society. <https://anton-petrunin.github.io/book/>.





Croft, Hallard T., Kenneth J. Falconer, and Richard K. Guy. 1991. *Unsolved Problems in Geometry*. Problem Books in Mathematics. Springer. <https://doi.org/10.1007/978-1-4612-0963-8>.





Gerlach, Henryk, and Heiko von der Mosel. 2011. “On Sphere-Filling Ropes.” *American Mathematical Monthly* 118 (10): 863–76. <https://doi.org/10.4169/amer.math.monthly.118.10.863>.





Pimentel, J. V. M. 2026. “The Mean Distance to a Simple Closed Curve on the Sphere.” <https://arxiv.org/abs/2609.09638>.




