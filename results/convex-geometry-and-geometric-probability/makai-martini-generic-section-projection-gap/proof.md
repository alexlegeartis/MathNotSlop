# A generic strict gap between projected sections and projections (1996)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 24 December 2026; revised 1 January 2027.

## Abstract

We prove that, on a dense open set of convex bodies in every dimension $d\ge3$, the $k$-dimensional projection of every affine hyperplane section has uniformly smaller volume than the body's projection, for every $2\le k<d$. This proves the 1996 statement of Endre Makai, Jr. and Horst Martini, reopened as a conjecture in 2004 for the intermediate ranks, and gives the origin-symmetric version. The proof reduces the obstruction to two-dimensional projections and uses polynomial interpolation of first jets and a finite-dimensional incidence argument.



Write $P_E$ for orthogonal projection onto a linear space $E$. In the remark added on 11 December 1995 and published by Makai and Martini [5, p. 458], the authors announced a uniform bound below one on a dense open set of bodies. With the correction described below, the quantity they bound is
$$
  \frac{\operatorname{vol}_k(P_E(K\cap(L+x)))}{\operatorname{vol}_k(P_E K)}
$$
where the bound is to hold over all linear $k$-spaces $E,L$ and translations $x$, for the intermediate ranks $1<k<d-1$. Their 2004 paper [6, §4, p. 255] corrected the erroneous printed multiplier $V_k(K|E)$ to its reciprocal and explicitly restored the statement as a conjecture; it also formulated the equivalent generalized plane-shadow statement and credited an earlier announcement without proof by Gruber [1, Theorem 31] in the symmetric case. The ordinary rank $d-1$ case was already established by Makai and Martini [5, Theorem 4 and Lemmas 1–2], using Zamfirescu [8, Theorem 1].

> Does a dense open set of convex bodies have the uniform strict projected-section ratio bound for every pair of $k$-spaces and every translation, for $1<k<d-1$?
> Makai and Martini [5, p. 458], corrected and reopened in [§4, p. 255](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/33678F8B58FC936D2D2256DA1E9DDE1A/S0008439500021287a.pdf/on-maximal-dollarkdollar-sections-and-related-common-transversals-of-convex-bodies.pdf#page=10) [6] (2004), paraphrased.


**Theorem 1.** For every $d\ge3$, a dense open subset of the full-dimensional compact convex bodies in $\mathbb R^d$, in the Hausdorff topology, has the following property. For every integer $2\le k<d$, there is a number $0\le c_k(K)<1$ such that, for every $k$-space $E$ and every affine hyperplane $H$,
$$
 \operatorname{vol}_k(P_E(K\cap H))\le c_k(K)\operatorname{vol}_k(P_EK).
$$
The same dense open conclusion holds in the subspace of origin-symmetric bodies.


Every affine $k$-flat lies in a hyperplane. Empty sections have volume zero, and $P_EK$ has positive $k$-volume because it contains an open ball in $E$. Thus the theorem gives the corrected ratio bound; enlarging $c_k(K)$ to $(1+c_k(K))/2<1$ gives strict inequality. Take the finite maximum for a single constant over all ranks.

**Proof.** For an orthonormal frame $f=(f_1,\ldots,f_k)$, write $P_f(x)=(\langle f_i,x\rangle)_{i=1}^k$. This map is onto, with right inverse $y\mapsto\sum_i y_i f_i$, and identifies projected $k$-volume with Lebesgue volume on $\mathbb R^k$.

Call a pair of projecting space $E$ and affine hyperplane $H$ an equality pair if
$$
             P_E(K\cap H)=P_E K.                                 \tag{1}
$$
Projecting both sides of (1) onto any two-plane contained in $E$ gives (1) for that plane. Thus to exclude all ranks at least two we need only exclude rank two.

*Closedness.* The bodies admitting an equality pair for a fixed rank form a closed subset of the space of nonempty compact sets. Indeed, suppose $K_j\to K$ in Hausdorff distance and equality holds for orthonormal frames $f_j$ and hyperplanes $H_j=\{x:\langle\eta_j,x\rangle=b_j\}$, where $|\eta_j|=1$. All $K_j$ lie in a common compact ball. Since each $H_j$ meets $K_j$, the offsets $b_j$ are bounded; the frames and unit normals lie in compact sets. Pass to limits $f,\eta,b$ along a subsequence. For each $x\in K$, choose $x_j\in K_j$ tending to $x$, and then $y_j\in K_j\cap H_j$ with $P_{f_j}y_j=P_{f_j}x_j$ using equality. Compactness gives a further subsequence $y_j\to y\in K$. Passing to the limit in both equations yields $y\in H$ and $P_fy=P_fx$. Hence equality also holds for $K$. In particular, the set $G$ of bodies without a two-dimensional equality pair is relatively open, both in the space of convex bodies and in its symmetric subspace.

*Density.* Fix a body $K$ and a Hausdorff tolerance $\epsilon>0$. The classical smooth support approximation of Schneider [7, Theorem 3.3.1 and the discussion on p. 160] allows us to choose a body $K_0$ within $\epsilon/2$ of $K$ whose spherical support $h_0$ is smooth and whose curvature matrix $\nabla_S^2h_0+h_0I$ is positive definite. The construction commutes with orthogonal transformations, in particular with negation; adding a small ball ensures positive curvature. If $K$ is origin-symmetric, take $h_0$ even. Extend $h_0$ smoothly to an annulus and then to the ambient space using a smooth radial cutoff equal to one near the unit sphere.

We shall use the formula for the unique support point of a differentiable support function:
$$
 X_h(u)=h(u)u+\nabla h(u)-\langle u,\nabla h(u)\rangle u,\quad |u|=1. \tag{2}
$$
Here $h$ denotes an ambient extension of the spherical support, and the difference of the last two terms is its tangential gradient. To recall why small finite-dimensional perturbations are allowed, for a unit vector $u$ and a unit tangent $v\perp u$ the quadratic form of the curvature matrix is
$$
 \mathcal C(h;u,v)=h(u)-\langle u,\nabla h(u)\rangle+
                  \langle v,D(\nabla h)(u)v\rangle.                 \tag{3}
$$
The unit orthogonal pairs form a compact set. Thus the strict positivity of (3) for $h_0$ persists uniformly for $h=h_0+\sum_e c_e\phi_e$ when the coefficients $c_e$ of any fixed finite family of smooth functions $\phi_e$ are sufficiently small. The support $h_0$ also dominates on the sphere the support of a positive-radius ball. Uniformly small perturbations preserve domination of a ball of half that radius. The positively homogeneous extension $H(x)=|x|h(x/|x|)$, $H(0)=0$, is continuous at the origin since the spherical support is bounded, and has positive semidefinite Hessian off the origin: the radial direction contributes zero and (3) controls the tangent directions. Its restrictions to lines not through the origin are convex. On lines through the origin they are convex as well, because the two one-sided slopes are ordered by $h(u)+h(-u)>0$, a consequence of the ball margin. Hence $H$ is sublinear. The classical support-function criterion [7, Theorems 1.5.10, 1.7.1, Lemma 1.7.9 and §2.5] gives a compact convex body with this support; the ball margin gives nonempty interior by the order-preserving support representation. The support point is the gradient of $H$ at $u$, by Schneider [7, Corollary 1.7.3], giving (2). An even $h$ gives an origin-symmetric body by uniqueness. Moreover the Euclidean Hausdorff distance of compact convex bodies equals the uniform difference of their spherical support functions [7, Theorem 1.8.11]. We restrict the coefficient ball further so that $h$ differs from $h_0$ by less than $\epsilon/2$ uniformly. Every allowed coefficient then gives a body within $\epsilon$ of $K$, with symmetry retained when $K$ is symmetric. These conditions concern a fixed finite family; it remains to choose the family so the support points can avoid being coplanar.

Put $m=3d+2$ and $D=4m+1$. Use as coefficient functions all
$$
 \phi_e(z)=z_1^{e_1}\cdots z_d^{e_d}+(-z_1)^{e_1}\cdots(-z_d)^{e_d},
 \qquad e\in\{0,\ldots,D\}^d.
$$
Write $p_c(z)=\sum_e c_e z^e$. The perturbation of $h_0$ is $p_c(z)+p_c(-z)$, so all such perturbations are even, irrespective of the symmetry of $K$. This fixed finite coefficient space contains the symmetrization of every polynomial of total degree at most $D$.

For every orthonormal pair $v,w$, take the $m$ sample normals
$$
 u_i=\frac{1-t_i^2}{1+t_i^2}v+\frac{2t_i}{1+t_i^2}w,\qquad
 t_i=\frac{i}{m},\quad 0\le i<m.
$$
They are unit vectors in the open half-circle with positive $v$-coordinate, so none is antipodal to another. They are distinct since the ratio of the $w$-coordinate to one plus the $v$-coordinate is $t_i$. If a $k$-plane with $k\ge2$ has an equality pair, choose $v,w$ in that plane. Every $X_h(u_i)$ lies in the equality hyperplane. Indeed, its projection belongs to $P_EK$; any point of the equality section with the same projection has the same inner product with $u_i$, and must coincide with the unique support point.

*Independent perturbations.* We verify that the finite perturbation family can move these $m$ support points independently. For any finite family of distinct points $a_1,\ldots,a_s$ in Euclidean space, put
$$
  Q_i(z)=\prod_{j\ne i} \langle a_i-a_j,z-a_j\rangle^2 .
$$
Then $Q_i(a_i)>0$, while both $Q_i(a_j)$ and its first derivative at $a_j$ vanish for $j\ne i$. The polynomial
$$
 Q_i(z)\bigl(A_i+\langle B_i,z-a_i\rangle\bigr)
$$
has degree at most $2(s-1)+1$. At $a_i$, its value is $Q_i(a_i)A_i$, and gradient is $A_i\nabla Q_i(a_i)+Q_i(a_i)B_i$. Thus any prescribed value and gradient are achieved by solving first for $A_i$ and then for $B_i$. The sum over $i$ simultaneously achieves the prescribed first jets at all points. Apply this interpolation at $a_1,\ldots,a_s=(u_i,-u_i)_{i=0}^{m-1}$, which are distinct. For each prescribed support-point displacement $x_i$, prescribe the polynomial value $\langle u_i,x_i\rangle$ and gradient $x_i$ at $u_i$, and zero value and gradient at $-u_i$. The degree bound is $2(2m-1)+1\le D$. Symmetrization $p(z)+p(-z)$ retains these jets at $u_i$. By (2) its displacement of $X_h(u_i)$ is exactly
$$
 \langle u_i,x_i\rangle u_i+x_i-\langle u_i,x_i\rangle u_i=x_i.      \tag{4}
$$

*Avoiding incidence.* Let $N$ be the dimension of the coefficient space. For the finite family $h_c=h_0+p_c+p_c(-\cdot)$, define the incidence equations
$$
 F_i(c,v,w,\eta,b)=\langle\eta,X_{h_c}(u_i(v,w))\rangle-b,\qquad
 0\le i<m.
$$
Use the ambient smooth extensions in this formula so that $F$ is a $C^1$ map on the full Euclidean coefficient space and the full $\mathbb R^{3d+1}$ parameter space, not just on orthonormal pairs and unit normals. For the relevant parameter points, (4) shows that the derivative in the coefficient variables is onto $\mathbb R^m$: given any vector of target values $y_i$, take $x_i=y_i\eta$. The full derivative is then onto as well.

At each zero of $F$ having surjective derivative, the regular-level theorem supplies a local $C^1$ manifold of dimension $N+3d+1-m=N-1$. Such manifolds have countably many charts, and the image of each chart under the coefficient projection has $N$-dimensional measure zero. One may see the latter directly by restricting a $C^1$ chart map to countably many compact boxes on which it is Lipschitz and covering a box in $\mathbb R^{N-1}$ by $O(\delta^{-(N-1)})$ small cubes; their images have total $N$-dimensional covering volume $O(\delta)$. This is the regular-level and lower-dimensional-image argument of Guillemin and Pollack [3, Ch. 1, §4, p. 21 and Appendix 1, p. 205; see also pp. 68–69]. Therefore the coefficient projection of all regular zeros is null. A positive-radius coefficient ball has positive measure, so it contains a coefficient outside this null set. All zeros representing an orthonormal pair and a unit normal would be regular, hence this permitted perturbation has none. Our necessary condition for equality now excludes all equality pairs in every rank at least two. This proves density of $G$ and, using even perturbations, density in the symmetric subspace.

*Uniform gap.* Finally fix $K\in G$ and a rank $2\le k<d$. If no $c_k(K)<1$ works, for each $j\ge0$ choose a frame $f_j$ and hyperplane $H_j$ with
$$
  \operatorname{vol}_k(A_j)>\frac{j}{j+1}\operatorname{vol}_k(Q_j),
 \quad A_j=P_{f_j}(K\cap H_j),\quad Q_j=P_{f_j}K.
$$
Every $A_j$ has positive volume, hence is nonempty. As above, pass to limits of the frames, normals and offsets. All $A_j$ are compact convex sets in a common bounded ball. By compactness of the nonempty compact subsets of that ball in the Hausdorff metric, extract a further subsequence $A_j\to A$; the limit is compact and convex (approximate any two points in the limit and pass convex combinations to the limit). For the limiting frame $f$, $Q_j\to Q=P_fK$ in Hausdorff distance, since the maps $P_{f_j}$ converge uniformly on $K$. For any $a\in A$, choose $a_j\in A_j$ tending to $a$ and lifts $y_j\in K\cap H_j$; a compactness argument yields a lift $y\in K\cap H$ with $P_fy=a$. Thus $A\subset P_f(K\cap H)\subset Q$.

The volume functional is continuous on the nonempty compact convex sets, including lower-dimensional limits [7, Theorem 1.8.16]. Taking limits in the last displayed inequality gives $\operatorname{vol}_k(A)\ge\operatorname{vol}_k(Q)$. If $A\ne Q$, then, since $Q$ is the closure of its interior, it has an interior point outside the closed set $A$. A small open ball about it lies in $Q\setminus A$, giving a positive volume deficit. Therefore $A=Q$, contrary to the absence of an equality pair. This proves the claimed uniform gap, for every rank and every $K\in G$. The bound for affine sections follows because a flat of dimension at most $k<d$ has a nonzero normal orthogonal to its direction space and is contained in a hyperplane.

*Generalized plane shadows.* For completeness, the generalized plane-shadow formulation also follows. In the 2004 definition [6, p. 255], let illumination be parallel to $E^\perp$. The cylinder $K+E^\perp=P_E^{-1}(P_EK)$ has boundary $P_E^{-1}(\partial_E(P_EK))$, since orthogonal projection is continuous and open. A transverse $k$-flat projects affinely and bijectively to $E$, so it intersects each fiber over a point of that boundary in exactly one point. The generalized plane-shadow condition requires that point to belong to the shadow boundary and hence to $K$. Consequently the flat section projects onto the entire boundary of $P_EK$. Take a hyperplane containing the flat. Its projected section is compact convex and contained in $Q=P_EK$; if it contains the boundary of $Q$ it contains $Q$. For instance, if it missed a point of $Q$, strict separation by a linear functional would give a maximum of that functional on $Q$ at a boundary point outside the section, a contradiction. This would give equality (1), which has been excluded. Hence the generalized plane-shadow condition never occurs for bodies in $G$.
□

## Related work
Zamfirescu [8, Theorem 1, pp. 172–174] uses general-position polytope approximation and a count of the vertices of a section. The argument here instead moves finitely many support points independently by even polynomial perturbations of smooth support functions. The intermediate-rank conjecture is empty in dimension three.

Gruber and Sorger [2] study measures of typical ordinary shadow boundaries. Jottrand [4, Theorem 5, §2.3, pp. 56–63] extends sharpness (singleton boundary fibers) and infinite $(k-1)$-measure to typical pairs of bodies and $k$-spaces. Since an affine graph of a convex projection's boundary has finite measure, generalized plane shadows are excluded for these pairs. Here one dense open set of bodies works for *every* projecting subspace, with a uniform volume gap even for arbitrary affine hyperplanes. No claim concerns the minimum number of vertices of polytopes without shadow boundaries.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/754d3717fc8787076929ae7ee618f5ee0e02a206/results/convex-geometry-and-geometric-probability/makai-martini-generic-section-projection-gap/lean) verifies both original formulations and the stronger hyperplane gap, including the origin-symmetric case, by the jet and regular-zero argument above. The missed-boundary-fiber theorem gives the shadow assertion via the cylinder argument. Coordinate product and Euclidean norms induce the same topology; orthonormal coordinates identify the volumes.

The five explicit established inputs are smooth positive-curvature support approximation, support realization with the gradient formula, the support-metric inequality, nullity of the lower-dimensional regular-zero image, and continuity of convex volume [7, 3]. The proof checks their hypotheses. All sixteen modules were independently replayed; the twenty-five reported axiom checks use only standard Lean axioms. Tau Ceti's [sublinear support representation](https://github.com/TauCetiProject/TauCeti/blob/0698a933365521231f83e529576c223a591d4ab1/TauCeti/Analysis/Convex/SublinearSupport.lean#L96) (28 December 2026) predates this Lean work but not the first version of the note. It proves the representation ingredient, not the curvature-to-support-point criterion, and is not imported here.

## AI Usage
OpenAI Dot developed the proof, checked the source formulations, and prepared the matched formalization.

## AI Reviewers
Separate AI reviewers checked the source, mathematical proof and exact formal coverage, and independently replayed all sixteen Lean modules. This is not human peer review.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/convex-geometry-and-geometric-probability/makai-martini-generic-section-projection-gap/note.pdf) used support-function interpolation on each Grassmannian. The revision uses a two-plane reduction and common rational samples, spells out support stability and limit arguments, and records formal coverage. The theorem and historical scope are unchanged.

## References

[1] Peter M. Gruber. Baire categories in convexity. In Peter M. Gruber and Jörg M. Wills, eds., *Handbook of Convex Geometry*, volume B, pp. 1327–1346. North-Holland, 1993. [doi:10.1016/B978-0-444-89597-4.50021-4](https://doi.org/10.1016/B978-0-444-89597-4.50021-4).

[2] Peter M. Gruber and Hartwig Sorger. Shadow boundaries of typical convex bodies. Measure properties. *Mathematika*, 36(1):142–152, 1989. [doi:10.1112/S0025579300013644](https://doi.org/10.1112/S0025579300013644).

[3] Victor Guillemin and Alan Pollack. [*Differential topology*](https://web.math.ucsb.edu/~bigelow/books/guillemin_pollack.pdf). Prentice-Hall, 1974.

[4] Louise Jottrand. [*Shadow boundaries of convex bodies*](https://discovery.ucl.ac.uk/id/eprint/1384789/). PhD thesis, University College London, 2012.

[5] Endre Makai, Jr. and Horst Martini. On bodies associated with a given convex body. *Canadian Mathematical Bulletin*, 39(4):448–459, 1996. [doi:10.4153/CMB-1996-053-7](https://doi.org/10.4153/CMB-1996-053-7).

[6] Endre Makai, Jr. and Horst Martini. On maximal $k$-sections and related common transversals of convex bodies. *Canadian Mathematical Bulletin*, 47(2):246–256, 2004. [doi:10.4153/CMB-2004-024-3](https://doi.org/10.4153/CMB-2004-024-3).

[7] Rolf Schneider. *Convex bodies: the Brunn–Minkowski theory*, volume 44 of Encyclopedia of Mathematics and its Applications. Cambridge University Press, 1993. [doi:10.1017/CBO9780511526282](https://doi.org/10.1017/CBO9780511526282).

[8] Tudor Zamfirescu. On two conjectures of Franz Hering about convex surfaces. *Discrete & Computational Geometry*, 6:171–180, 1991. [doi:10.1007/BF02574683](https://doi.org/10.1007/BF02574683).
