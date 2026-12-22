# The conjecture

A convex body is a *body of revolution* if its sections perpendicular to a line are Euclidean balls centered on that line; it is an *affine body of revolution* if it becomes one under an affine isomorphism. The axis need not contain the point through which the given sections are taken. Bor, Hernández-Lamoneda, Jiménez-Desantiago and Montejano asked whether the affine property of the sections implies that of the body (Bor et al. 2019, Remark 2.5). Montejano later stated the conjecture in all ambient dimensions at least four:

> Then $B$ is an affine body of revolution. *Montejano, Conjecture 4.5, p. 869 (2023) (Montejano 2023)*

Here the hypothesis in that conjecture is that every hyperplane section through the origin is an affine body of revolution, with the origin interior to $B$ by the convention on p. 857.



**Theorem 1**. *Let $d\ge4$, and let $B\subset\mathbb R^d$ be a convex body with $0\in\operatorname{int}B$. If its section by each linear hyperplane is an affine body of revolution, then $B$ is an affine body of revolution.*



# Revolution directions and their limits

For an affine body of revolution $K$, let $L$ be its affine axis and $R$ the linear direction of its parallel round slices, as transported from a Euclidean representation. We call $R$ a revolution direction. In that representation write $r(t)$ for the slice radius at height $t$, and $a(t)$ for its center on the axis. If an affine subspace $J$ of dimension at least two meets the body properly, and height is not constant on $J$, then $K\cap J$ is also an affine body of revolution. Its revolution direction is $R\cap\operatorname{dir}J$. Indeed, at height $t$ the slice is a ball of squared radius $$r(t)^2-\operatorname{dist}(a(t),J_t)^2,\qquad
 J_t=J\cap\{\text{height}=t\},
 \label{eq:profile}$$ when the slice has interior in $J_t$. The center is the orthogonal projection of $a(t)$ onto $J_t$. It varies affinely in $t$, and the subtracted term is a quadratic polynomial of degree at most two, since $J_t$ translates affinely in $t$. If height is constant, a full-dimensional section is an ellipsoid. In the planar case a revolution direction is the negative eigendirection of an affine reflection.

In dimensions at least three, a nonellipsoidal affine body of revolution has a unique revolution direction (Montejano 2023, Corollary 4.4). We use the following continuity facts. Normalize each body by subtracting its centroid and applying the inverse positive square root of its covariance. On full-dimensional convex bodies these operations are Hausdorff-continuous: all moments converge since the boundaries have measure zero, and covariances are positive definite. In moving subspaces we use nearby orthogonal identifications. An affine body of revolution becomes a Euclidean body of revolution after this normalization. In its Euclidean representation the centroid is on the axis and the covariance is scalar on the complementary hyperplane, and any two affine normalizations to mean zero and covariance $I$ differ by an orthogonal map. Thus the revolution direction of a nonellipsoidal body of dimension at least three varies continuously: a subsequential limit of normalized rotation directions leaves the normalized limit invariant, and uniqueness applies. Ellipsoids cannot converge to a full-dimensional nonellipsoid.

We also need a planar version of uniqueness. Near a given nonelliptical planar body $E$, two distinct affine reflection directions of the same body have their angle bounded away from zero. Otherwise take a sequence converging to $E$ with two such directions whose angle tends to zero. After centroid and covariance normalization both reflections are orthogonal, and their product is a nonidentity rotation with angle tending to zero. Powers of these rotations approximate any fixed rotation. Passing to the limit shows that the normalized $E$ is a disk, a contradiction.

# The projective incidence argument

Let $K_H=B\cap H$, where $H$ is a linear hyperplane, and let $\Omega$ be the set of $H$ for which $K_H$ is not an ellipsoid. Sections by moving linear subspaces are continuous in Hausdorff distance, by uniform continuity of the radial function of $B$ from 0. In particular $\Omega$ is open. For $H\in\Omega$ write $R_H$ for the revolution direction of $K_H$. Let $\ell_H=\mathbb P(R_H^\perp)$ be the projective line in the dual space (using a Euclidean identification). It contains the projective point of a normal to $H$.

Fix $H_0\in\Omega$, with normal $u_0$, and let $e$ be a nonzero direction vector of its affine axis $L_0$. The space $W=H_0\cap e^\perp$ has dimension $d-2\ge2$. Choose $v_*\ne0$ in $W$ orthogonal also to a point of $L_0$. Then $J_*=H_0\cap v_*^\perp$ contains the entire affine axis. Its trace $B\cap J_*$ is not an ellipsoid: an ellipse meridian through the axis would determine the entire rotation body as an ellipsoid. Also $J_*\ne R_{H_0}$.

For distinct $H,H'$ near $H_0$ with $J=H\cap H'$ near $J_*$, the directions $R_H\cap J$ and $R_{H'}\cap J$ are both revolution directions of the nonellipsoidal trace $B\cap J$, by the section rule. Both are close to $R_{H_0}\cap J_*$. They agree by uniqueness when $d\ge5$, and by planar reflection separation when $d=4$. It follows that $\ell_H$ and $\ell_{H'}$ intersect: both lie in the projective plane annihilating the common $(d-3)$-space. They are distinct, since equality would give $R_H=R_{H'}=J$, making the trace an ellipsoid.

Choose $w\in W$ independent of $v_*$, and take the three vectors $$v_1=v_*,\qquad v_2=2v_*+\delta w,\qquad v_3=3v_* .$$ For $i=1,2,3$ let $H_i$ have normal $u_i=u_0+\epsilon v_i$. Take first $\delta>0$, then $\epsilon>0$, sufficiently small. All six pair intersections from $H_0,H_1,H_2,H_3$ are near $J_*$: their normals are, respectively, $u_0,v_i$ or $u_i,v_i-v_j$. Hence the four dual lines meet pairwise.

The lines $\ell_{H_0},\ell_{H_1},\ell_{H_2}$ are not coplanar. The three normals $u_0,u_1,u_2$ are independent in $e^\perp$, whereas $R_{H_0}^\perp$ is not contained in $e^\perp$ since $R_{H_0}$ is complementary to the axis direction. Thus these three lines concur at a point $P$. The fourth line also passes through $P$: any line missing $P$ but meeting two of the three lies in their plane, so it cannot meet the third.

Moreover $P\ne[u_0]$, for otherwise $R_{H_i}=H_i\cap H_0$ and the corresponding trace would be an ellipsoid. Therefore $P$ lies outside $\mathbb P(e^\perp)$, since $[u_0]$ is the intersection of that hyperplane with $\ell_{H_0}$. The three normals $u_1,u_2,u_3$ are independent in $e^\perp$, by affine independence of $v_1,v_2,v_3$. Consequently the three anchor lines $\ell_{H_1},\ell_{H_2},\ell_{H_3}$ are noncoplanar. Shrink the neighborhood of $H_0$ to avoid the three fixed anchors. For every $H$ in this neighborhood, its intersection with each anchor remains close to $J_*$, so $\ell_H$ meets the three lines and contains $P$.

We have proved locally that $R_H=H\cap\Lambda$, where $\Lambda$ is the linear hyperplane with normal $P$; $H\ne\Lambda$ since $P\ne[u_0]$ and the neighborhood may be shrunk again. The local point $P$ is unique on overlapping neighborhoods: if each $\ell_H$ there contained two fixed distinct points, it would be one fixed line, yet its normal point $[u]$ ranges over an open set. Hence $\Lambda$ is constant on each connected component of $\Omega$.

# Connecting the nonellipsoidal sections

We show that every $H_0\in\Omega$ belongs to a full pencil of hyperplanes contained in $\Omega$, by finding one axis point $p$ of $K_{H_0}$ with nonzero height such that all linear hyperplanes containing $p$ are in $\Omega$. Take the height coordinate to be zero at the original 0; the axial interval of $K_{H_0}$ is $[a,b]$, $a<0<b$. The slice radius $r$ is positive inside and continuous at the endpoints by concavity and compactness.

If $r^2$ is not a single quadratic on $(a,b)$, there is a level $t_*$ where it is not locally quadratic. If $t_*\ne0$, choose the axis point at $t_*$ as $p$. For a hyperplane $H\ne H_0$ through $p$, the trace space $J=H\cap H_0$ contains $0,p$, so height is nonconstant there. Its transverse slices have positive radius near $t_*$, since the trace goes through the axis at that level. Formula (1) implies that $B\cap J$ cannot be an ellipsoid: the squared radii of an ellipsoid on parallel levels are quadratic. If $t_*=0$, choose $p$ at any nonzero interior height on the axis instead. The trace has positive radius near zero because 0 is an interior point in $J$, so the same argument applies, even when the axis does not contain 0.

If $r^2$ is quadratic, at least one endpoint radius is positive, since otherwise the body would be an ellipsoid. Choose $p$ at such an endpoint on the axis. The trace contains a nontrivial segment in that endpoint disk, which belongs to its boundary at a supporting height. Indeed $J$’s constant-height direction has dimension $d-3\ge1$ and $p$ is the center of the disk. Again the trace is not an ellipsoid.

In each case $K_H$ is not an ellipsoid because its section $B\cap J$ is not one. The pencil through $p$ is a connected projective space and contains $H_0$. Any two of these pencils intersect: take a hyperplane containing the two witness vectors. Thus $\Omega$, if nonempty, is connected, and a single $\Lambda$ satisfies $R_H=H\cap\Lambda$ on $\Omega$. It is not itself in $\Omega$, as the local argument gives $H\ne\Lambda$.

# Recovering the body

We use a radial observation. A convex body containing 0 in its interior is an ellipsoid if each linear two-plane cuts out an ellipse. For a unit vector $u$ with opposite radial lengths $r_+,r_->0$, the equation $A(u)t^2+D(u)t=1$ of the radial endpoints has coefficients $$A(u)=1/(r_+r_-),\qquad D(u)=1/r_+-1/r_- .$$ Extend these coefficients by homogeneity of degree two and one. On each two-plane they are the quadratic and linear parts of its normalized ellipse equation. Thus $D$ is linear, and $A$ is a positive quadratic form by the parallelogram law and continuity. This gives one ellipsoid with exactly the body’s radial lengths. In particular, when $\Omega$ is empty, the theorem follows.

Otherwise $B\cap\Lambda$ is an ellipsoid, and we give $\Lambda$ an inner product $q$ in which it is a ball. Fix a vector $e_0$ transverse to $\Lambda$ and write $\Lambda_t=t e_0+\Lambda$. For any $H\ne\Lambda$, the sections $B\cap H\cap\Lambda_t$ are $q$-balls in these affine planes: they are homothetic to the section at zero, both when $K_H$ is an ellipsoid and when it is a revolution body with direction $H\cap\Lambda$. In both cases their centers vary affinely in $t$ on the interval of proper slices.

At any nonzero interior height $t$, every affine hyperplane in $\Lambda_t$ is cut out by a linear $H$, by taking its linear span. Thus every proper hyperplane section of $B\cap\Lambda_t$ is a $q$-ball. About any interior point of this slice, every two-plane section is therefore a $q$-disk. The radial observation makes the slice an ellipsoid; its quadratic part is proportional to $q$, since that is so on each two-plane and any two directions lie in a two-plane. Hence every interior height slice is a $q$-ball.

Let $c(t)\in\Lambda$ be its center in coordinates $\Lambda_t=t e_0+\Lambda$. Put $W_H=H\cap\Lambda$ and write $H\cap\Lambda_t=t e_0+t b_H+W_H$ with $b_H\perp_q W_H$. The section center in these coordinates is $t b_H+\operatorname{proj}^{q}_{W_H}c(t)$. It follows that $\operatorname{proj}^{q}_{W_H}c(t)$ is affine in $t$ wherever the section is proper. Choose two different directions $W_H$. Both sections are proper near zero, and the two projections have trivial joint kernel. Thus $c(t)=c_0+t c_1$ near zero. For any interior height $t$, choose two different directions cutting its slice properly, by taking the linear spans of two different hyperplanes through an interior point in $\Lambda_t$. Each is proper on an interval containing 0 and $t$ by convexity. Its affine projection agrees near zero with the projection of $c_0+t c_1$, hence agrees at $t$. The two projections again determine the center, so $c(t)=c_0+t c_1$ throughout. An affine shear and translation now place all centers on one line in the common Euclidean metric of the slices. Rotation invariance extends to the two extremal levels by closure. This proves the theorem.

# Related work

Bor et al. proved the existence of an ellipsoidal section in the symmetric case in dimensions at least five (Bor et al. 2021, Theorem 1.4); Montejano restated that partial result in (Montejano 2023, Theorem 4.10). Zawalski (Zawalski 2024, Theorem 1.2) proved the analogous claim in dimensions at least four for origin-symmetric star-convex bodies with $C^3$ boundary. The argument here treats all convex bodies, without smoothness or central symmetry, and does not address the separate problem for orthogonal projections.

# AI Usage

OpenAI Dot developed the projective incidence, planar reflection separation, axis-witness pencil, and common slice-center arguments. No numerical computation is used as proof.

# AI Reviewers

An independent OpenAI reviewer checked the original formulations and prior results, the projective matching and its dimension-four case, the noncentral pencil argument, and the final affine reconstruction.





Bor, Gil, Luis Hernández-Lamoneda, Valentín Jiménez-Desantiago, and Luis Montejano-Peimbert. 2019. “On the Isometric Conjecture of Banach.” arXiv:1905.05878v1. <https://arxiv.org/pdf/1905.05878v1#page=5>.





———. 2021. “On the Isometric Conjecture of Banach.” *Geometry & Topology* 25 (5): 2621–42. <https://doi.org/10.2140/gt.2021.25.2621>.





Montejano, Luis. 2023. “Convex Bodies All Whose Sections (Projections) Are Equal.” In *Proceedings of the 8th European Congress of Mathematics*. EMS Press. <https://doi.org/10.4171/8ECM/24>.





Zawalski, Bartłomiej. 2024. “On Star-Convex Bodies with Rotationally Invariant Sections.” *Beiträge Zur Algebra Und Geometrie / Contributions to Algebra and Geometry* 65: 495–509. <https://doi.org/10.1007/s13366-023-00702-1>.




