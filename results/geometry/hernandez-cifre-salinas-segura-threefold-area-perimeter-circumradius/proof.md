# The area–perimeter–circumradius diagram for threefold-symmetric convex bodies (2001)

**Original question.** [Hernández Cifre, Salinas and Segura Gomis (2001), §6, p. 11](https://www.emis.de/ft/20113#page=11) specify the complete system for the threefold-symmetric (A,p,R) triple among their six open cases. Their Table 4.2 (21) supplies the sharp upper curve; the lower bound is missing.

## Theorem

Let K be a planar convex body invariant under rotation by 2π/3 about a point. Write A=area(K), p=perimeter(K), R=circumradius(K)>0. A triple (A,p,R) is attainable if and only if

    3√3 R ≤ p ≤ 2π R,  L_R(p) ≤ A ≤ U_R(p).

Put S=π/3 and P_j=j sin(S/j), for integers j≥1. For 3√3 R < p < 2π R let s=p/(6R); there is a unique m≥2 with P_{m−1}<s≤P_m. There is a unique b∈[S/m,S/(m−1)) satisfying

    a=S−(m−1)b,    sin a+(m−1)sin b=s.

Define
    L_R(p)=(3R²/2)[sin(2a)+(m−1)sin(2b)].

At the endpoints L_R(3√3 R)=3√3 R²/4, L_R(2π R)=π R². The lower bound is attained by a cyclic 3m-gon whose successive half central angles are the sector list (a,b,…,b) repeated three times; the endpoints are the equilateral triangle and disk. At an interior threshold P_m the polygon is regular. The choice of position of a within a sector has no effect on the formula; no claim that these are the only possible general-body minimizers is needed.

The already-known sharp upper bound is
    U_R(p)=3√3 R²/4 + [p/(12φ)](p−3√3 R cos φ),
where φ is the unique positive solution of p sin φ=3√3 R φ in (0,π/3] for p>3√3R, with the continuous limit at lower endpoint φ=0. It is attained by replacing the sides of the anchored equilateral triangle by identical outward circular arcs at half-angle φ. In particular every area in the closed interval [L_R(p),U_R(p)] is attained with the exact same values of p and R. No other original triple is addressed.

## Proof

### 1. Anchoring and endpoint cases

Translate the centre of 3-fold rotation to the origin. The minimal enclosing circle is unique: for two distinct candidate centres of radius R the parallelogram identity gives a smaller radius at their midpoint. Rotation maps a minimal enclosing circle to a minimal enclosing circle, so its unique centre is the rotation centre. Compactness gives a point v0∈K on the enclosing circle; rotate the body so v0=(R,0). By invariance v1 and v2, the rotations of v0 by 2π/3 and 4π/3, belong to K. In particular T=conv{v0,v1,v2}⊂K⊂D_R, the radius-R disk. The three v_i are the fixed anchors in what follows. Conversely any convex body in D_R containing T has circumradius R (if a circle with centre c contains the three anchors, average the three squared distances, R²+|c|², hence its radius is at least R).

Perimeter is monotone under inclusion by Cauchy's formula p(K)=∫_0^{2π} h_K(u_θ)dθ, and strictly so for proper inclusion between compact convex bodies: a strict support-function inequality persists on a nonempty interval. Thus 3√3R≤p≤2πR, and equality at either end requires respectively T or D_R. Their areas are the declared limiting values. Henceforth p lies strictly between the endpoints.

### 2. Finite symmetric minimizers are cyclic

For any given 3-fold invariant polygon inside D_R containing T and with perimeter p, let N be a positive integer such that its number of vertices is at most 3N. Consider the family of all polygons with at most 3N vertices, inside D_R, containing T, invariant by the fixed rotation and with perimeter p. Each is the convex hull of a 3N-tuple from D_R, permitting repeated points. The convex-hull map on these tuples is continuous in Hausdorff distance, and the anchor, symmetry and fixed perimeter requirements are closed there. Consequently this is a nonempty compact family. Areas are continuous in Hausdorff distance on compact convex bodies. A minimizer Q exists; it is full dimensional since T⊂Q. Discard collinear redundant or repeated entries and keep its extreme polygon vertices. All anchors remain vertices: no point of the circle is a nontrivial convex combination of other points of D_R.

Suppose an extreme vertex P is in the open disk. The origin lies in the interior of T, so cyclic order of boundary vertices agrees with their radial angles, and no ray from the origin contains more than one boundary point. The anchor rays therefore separate the vertex orbit P, σP, σ²P into three disjoint open angular sectors (σ=rotation by 2π/3). Within the sector of P, its immediate predecessor A0 and successor B0 both lie in the closed sector, possibly at its endpoints. No two orbit members are adjacent; their incident edges are distinct, though an anchor can be a shared neighboring vertex. In the case of one interior vertex per sector this same nonadjacency still holds. Every retained polygon vertex is strict, so sufficiently small simultaneous movements of the three orbit vertices preserve convexity and their exact cyclic order: for each directed edge of the original strict convex polygon, all other vertices lie strictly on its interior side, and these finitely many inequalities persist. The moved vertices can also be kept inside the open disk and original open sectors.

The ellipse {x: |x−A0|+|x−B0|=|P−A0|+|P−B0|} is nondegenerate since A0,P,B0 are not collinear. It passes through P. Put the chord A0B0 on the horizontal axis; the half of the ellipse on the outward side of that chord has height f(t)=β sqrt(1−(t−t0)²/α²)>0 at P, where α,β>0. Its height is strictly concave, with a unique maximum. Any point of its open upper half admits arbitrarily close points of smaller height (even if it is the maximum). Choose such P' near P and simultaneously replace σ^jP by σ^jP' for j=0,1,2. By the strict-edge observation the new polygon is admissible, stays anchored, preserves the symmetry and has no more than 3N vertices. Its perimeter is exactly unchanged: each changed orbit vertex has the same sum of lengths to its two unchanged neighbors, and the changed edges are all distinct. Its area decreases: the shoelace difference for the affected edges equals the difference of the outward triangle areas with fixed chord A0B0, and those triangle areas are strictly smaller for P'. The three differences add, since the incident edge sets are disjoint. This contradicts minimality. Thus every vertex of Q lies on ∂D_R.

### 3. Exact angular optimization at fixed perimeter

In one of Q’s anchor-to-anchor sectors, let x_1,…,x_m be the successive *half* central angles. All are positive and Σx_j=S=π/3. The other two sectors repeat exactly by invariance. The chord lengths and oriented areas of triangles with the origin give
    p=6R Σ sin x_j,
    area(Q)=(3R²/2) Σ sin(2x_j).

Since Q minimizes area among all admissible polygons with at most 3N vertices, its x-vector minimizes the latter finite sum subject to sum x=S and sum sin x=s at its actual m. Every sufficiently small positive constrained variation yields another admissible cyclic 3m-gon anchored at the same three points, with the same order and perimeter, and 3m≤3N. The case m=1 is the triangle and would have p=p_min, so m≥2.

If all x_j are equal, they equal S/m, and s=P_m. Otherwise the two constraint gradients (1,…,1) and (cos x_1,…,cos x_m) are independent, since cos is strictly decreasing over (0,S]. Lagrange multipliers λ,μ therefore give
    2 cos(2x_j) = λ cos x_j+μ.
The equation is quadratic in cos x_j, so there are at most two values of x. Denote the two actual distinct values by a<b. Subtract the equations at a,b: λ=4(cos a+cos b). The Hessian of the objective minus λ times the sine-sum constraint minus μ times the ordinary sum is diagonal with entries
    −4 sin(2x_j)+λ sin x_j
      =4 sin x_j(cos a+cos b−2cos x_j).
In particular its entries at a are strictly negative. If a occurred in two or more coordinates, a tangent vector supported there with components +1,−1 would satisfy both linearized constraints. The full rank regularity gives an actual smooth feasible path through x with this tangent by the implicit function theorem. Along it the Lagrangian second derivative equals the displayed negative quadratic form (the first derivative of the Lagrangian is zero and both constraints are exactly constant). This contradicts even local minimality. Thus exactly one angle is smaller and all other m−1 are equal, or all m angles are equal. For m=2 the two distinct-values case already has one smaller, and the same stationary argument needs no nonzero tangent directions.

It follows that a=S−(m−1)b, S/m≤b<S/(m−1), and
    s=(m−1)sin b+sin a.
The function of b on the indicated interval is strictly decreasing except for zero derivative at the first endpoint: derivative (m−1)(cos b−cos a)<0 for b>S/m. Its range is exactly (P_{m−1},P_m]. The sequence P_j=j sin(S/j) is strictly increasing with limit S because sin t/t is strictly decreasing for 0<t≤S (differentiate). Since p_min/(6R)=sin S=P_1 and p_max/(6R)=S, there is a unique m≥2 and then a unique b as in the theorem. Substituting these into the area formula proves that the finite-family minimizer has area exactly L_R(p). Conversely any such gap list yields an admissible anchored convex cyclic polygon, so the bound is attained. This also proves the lower inequality for every polygon in the original family (and N was arbitrary). 

The equivalent scalar optimization with prescribed sum of central angles and sum of their sines, maximizing the sum of their half-angle sines, is in B. Bogosel (2024), Proposition 5, printed pp. 6–7. The above direct fixed-perimeter minimization is included for a self-contained derivation; the angular concentration pattern is not claimed new.

### 4. Exact-perimeter polygon approximation and continuity

For general K as anchored above, take finite nets in K of mesh tending to zero, include their three rotations and all anchors, and take their convex hull Q_j. These are anchored invariant polygons, contained in K, converging to K in Hausdorff distance. Their perimeters p_j≤p tend to p by the support-function formula. To keep the polygon perimeter exactly p at every step, fix an anchored regular 3M-gon H⊂D_R with perimeter p_H>p; it exists since the perimeters approach 2πR. For each j set
    t_j=(p−p_j)/(p_H−p_j)∈[0,1),
    K_j=(1−t_j)Q_j+t_j H.
Each is a polygon (Minkowski sums of polytopes are polytopes), invariant, contains all the anchors, lies inside D_R, and therefore has circumradius R. Cauchy's formula and support-function linearity give p(K_j)=p exactly. Because t_j→0, K_j→K in Hausdorff distance. Area continuity and the finite bound imply A(K)≥L_R(p). The endpoint cases were handled separately. There is no tacit assumption about a bound on the number of vertices in this limiting argument.

For completeness the lower curve is continuous: as s↑P_m within branch m, a,b→S/m; as s↓P_{m−1} in branch m, a→0 and b→S/(m−1), matching the preceding branch. As s→P_1 from above, m=2 and similar convergence gives the triangle. As s→S, m→∞ and maximum half-angle≤S/(m−1)→0. Uniformly sin(2x)=2x+O(x³), and Σx³≤max x²·S→0, so L_R(p)→(3R²/2)2S=πR².

### 5. Upper curve and filling the region

The sharp upper inequality U_R(p) is already Table 4.2 (21), p. 6 of the original source, with φ determined by note (3) and extremal TC described p. 7. We use this published upper bound, not claim it as new. Its positive branch is unique because sin φ/φ strictly decreases on (0,π/3]; at the endpoints it equals respectively 1 and (3√3)/(2π), exactly the required ratio 3√3R/p.

We verify that the stated upper examples can share the same anchors. In coordinates where a triangle side is the horizontal chord of length √3R at height R/2, replace it by the outward circular arc of half-angle φ with radius ρ=√3R/(2sinφ)=p/(6φ). Its centre is at height c=R/2−ρ cosφ≤0 for 0<φ≤π/3. The arc graph is y=c+sqrt(ρ²−x²), |x|≤√3R/2. Since ρ≥R, the difference between the enclosing circle's graph sqrt(R²−x²) and this arc graph is nonnegative: it vanishes at the two endpoints, is an even function, and for x≥0 has derivative x(1/sqrt(ρ²−x²)−1/sqrt(R²−x²))≤0. Thus the arc stays within D_R. Its two rotations complete a simple closed curve: each arc stays in its own closed anchor sector (the polar angle of points on the positive graph is monotone along it, since the arc bows toward the origin-relative outer side and x/y is strictly monotone), or equivalently in the side cap outside the triangle, and separate side caps inside D_R meet only at anchors. The latter follows because the anchor chord halfplanes have outward normals at 120°, so the intersection of two side caps is only their common anchor in the disk: adding the two inequalities forces the projection on their sum-unit-vector to be ≥R. The tangent rotates monotonically along each arc; the intervening exterior turn at each join is 2π/3−2φ≥0. Total turn is 2π. This simple closed curve bounds a convex body (a standard monotone-turn characterization), containing T, inside the disk, with 3-fold invariance. Its perimeter is three times the length 2ρφ and hence p. Its area is triangle area plus three circular-segment areas
    3√3R²/4 + 3ρ²(φ−sinφ cosφ)
      =3√3R²/4 + p(p−3√3R cosφ)/(12φ).
At φ=0 or π/3 use the triangle or disk.

Fix p,R and let K_- be the anchored lower polygon and K_+ this existing anchored upper example. For t∈[0,1], (1−t)K_-+tK_+ is still invariant, contains each anchor (choose that same anchor in both summands), and lies in D_R. Its circumradius remains exactly R, its perimeter exactly p by linearity, and its area varies continuously with t. The intermediate value theorem yields all areas between the two extremal values; the bounds exclude all others. This is the complete feasible diagram.


## Related work and scope

[Favard (1929), §10](https://doi.org/10.24033/asens.797) and [Santaló (1961), p. 95](https://ciaem-iacme.org/wp-content/uploads/2019/05/Sobre-los-sistemas-completos-de-desigualdades-entre-tres-elementos-de-una-figura-convexa-plana.pdf#page=14) study the unrestricted planar extremum, whose exceptional side need not have three rotated copies. [Bogosel (2024), Proposition 5 and Theorem 6](https://arxiv.org/pdf/2402.05648#page=6) solves the unrestricted optimization and gives the equivalent inverse angular concentration pattern. The present fixed-perimeter simultaneous vertex-orbit argument derives the exact threefold-symmetric lower boundary, not a new scalar angular theorem. The upper bound and both perimeter endpoints were already known in the 2001 source; no claim about the other five missing triples or uniqueness among all minimizers. If the class includes the degenerate singleton, it gives the single triple $(0,0,0)$.

## AI usage and review

OpenAI Dot carried out the mathematical research, proof and source investigation. A separate OpenAI Dot researcher independently checked the full proof, original printed question and the scope of the closest earlier work. No human review or formal verification is claimed.
