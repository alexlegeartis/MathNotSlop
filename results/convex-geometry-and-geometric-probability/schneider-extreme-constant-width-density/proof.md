# Density of extreme bodies of constant width

## Exact historical question and theorem

Rolf Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 1st ed., Encyclopedia of Mathematics and its Applications 44, Cambridge University Press (1993), §3.2 Notes, Note 11 “Relative indecomposability”, p. 157. [Exact 1993 text](https://djvu.online/file/1bwpaWGe418FE), lines 7344–7358; [bibliographic record](https://katalog.slub-dresden.de/en/id/0-272554200). After explaining relative extreme points and surveying Kallay's planar work, Schneider separately asks whether relative extremes of constant width have a similar curvature characterization “and whether they are dense in the set of all bodies of constant width.” We answer the density question affirmatively in every Euclidean dimension, for width normalized to one and Hausdorff topology, with extremality of shapes modulo translations under Minkowski convex combination (equal-width summands). The separate curvature characterization is not addressed.

Ryan Hynd, *On Extreme Constant Width Bodies in R^3*, Discrete & Computational Geometry 76 (2026), 838–865, [DOI 10.1007/s00454-025-00779-6](https://doi.org/10.1007/s00454-025-00779-6), online 27 September 2025, explicitly proves the density conclusion in dimension 3 from Meissner polyhedra plus their known density, and reports the planar characterization of Kallay, whose Reuleaux approximations give planar density. Thus the novel dimensional scope is d≥4. The proof below is uniform for d≥2 independently of those cases. First-dimension width-one intervals are all translates. The diameter-connected approximation lemma itself is the mechanism, not a claim to characterize extreme bodies.

## 1. Diameter-connected samples give a face

A convex body of width one has diameter one. For any unit $e$ its positive and negative support faces are singleton points $x_W(e),x_W(-e)$ and $x_W(e)-x_W(-e)=e$: points from those faces have scalar projection difference one, while their distance is at most one, forcing the difference vector exactly. Consequently $x_W(e)$ is Minkowski-affine and translation-covariant. For each fixed $e,p_+$ the subspace of width-one bodies with $x_W(e)=p_+$ is a compact convex model of all width-one shapes modulo translation: normalization uses the unique translate, and compactness follows from Blaschke selection because $p_+\in W\subset B(p_+,1)$, with width and the anchoring condition closed under Hausdorff convergence. The normalization respects Minkowski convex combinations because the support point does.

Let $P$ be a finite set of diameter one, with connected graph of unit-distance edges. Choose any edge $p_-,p_+$ and $e=p_+-p_-$. The set $\mathcal F_P$ of width-one bodies containing $P$ is contained in the above anchored model. It is a nonempty (completion theorem below), closed, convex face. To see the face property, write $W=\lambda W_1+(1-\lambda)W_2\in\mathcal F_P$ in the anchored model, $0<\lambda<1$. Simultaneously for each $p\in P$ select representations $p=\lambda p^1+(1-\lambda)p^2$, $p^j\in W_j$. On any unit edge $p,q\in P$, the difference $p-q$ is a strict convex combination of two vectors of length at most one, so strict convexity of the Euclidean ball forces $p^j-q^j=p-q$. Connectedness gives $p^j=p+t_j$ with $t_j$ independent of $p$. The edge $p_+,p_-$ forces $p_+^j$ to be the positive support point of $W_j$ in direction $e$, hence the prescribed anchor $p_+$, so $t_j=0$. Thus both $W_j$ contain $P$.

A maximizer of the continuous strictly convex functional $W\mapsto\int_{\mathbb S^{d-1}}h_W(u)^2\,du$ on $\mathcal F_P$ is an extreme point there, and thus in the full anchored model. Strict convexity follows because distinct continuous support functions differ on an open set of positive spherical measure. If $\delta_H(\operatorname{conv}P,K)<\epsilon$ for a width-one $K$, every $W\in\mathcal F_P$ satisfies $h_W(u)\ge h_K(u)-\epsilon$ by containment, and applying this also at $-u$ and using both width identities gives $h_W(u)\le h_K(u)+\epsilon$. Thus some extreme body lies within $\epsilon$ of $K$.

## 2. Euclidean width-one completion (self-contained, classical)

Extend the finite diameter-one $P$ to an inclusion-maximal compact set $W$ of diameter one; Zorn applies since all sets contain a fixed point, and the closure of a chain's union remains compact of diameter one. By maximality $W=\bigcap_{z\in W}\overline B(z,1)$, hence convex. It has interior: the mean $c$ of the points of $P$ belongs to $W$, and for every $z\in W$, the strict triangle inequality applied to $c-z$ gives $|c-z|<1$ (equality would force all distinct $p-z$ to be the same unit vector). Compactness gives a uniform gap and hence a ball about $c$ in $W$.

For any unit outer normal $u$ at $x\in\partial W$, let $A=\{x-z:z\in W,\ |x-z|=1\}$. Then $u$ lies in the closed positive cone of $A$. Here is a direct proof: $(c-x)\cdot a$ is uniformly negative for $a\in A$ by $|c-z|<1$ and $|x-z|=1$, so that cone is closed (weights in conical representations of bounded sums are bounded using $c-x$ and compactness of $\operatorname{conv} A$). If $u$ is outside the cone, choose a separating vector $v$ with $u\cdot v>0$, $a\cdot v\le0$ for all $a\in A$. Adding a sufficiently small positive multiple of $c-x$ makes the latter strict uniformly. A small step from $x$ in the resulting direction stays in every ball: near-active constraints have uniformly negative first derivative, other constraints have a uniform positive gap. This contradicts the support with normal $u$. Now write $u=\sum_j \alpha_j a_j$ with $\alpha_j\ge0,a_j=x-z_j\in A$. The vector $v=u/\sum_j\alpha_j$ is their convex combination with norm at most one. For every $z\in W$ the inequalities $|z-z_j|^2\le1$ give $(z-x)\cdot a_j\le-|z-x|^2/2$, hence the same with $v$, and then also with $u=v/|v|$. Thus $|(z-x)+u|\le1$ for every $z\in W$, so $x-u\in W$ by completeness. The width in direction $u$ is exactly one; $u$ was arbitrary.

## 3. Smooth reduction and a projectively embedded arc

Every width-one body can be approximated in support norm by smooth width-one bodies $K$ with spherical radius matrix $Q(u)=\nabla_{\mathbb S}^2h(u)+h(u)\mathrm{Id}$ satisfying $0<Q<I$. Indeed convolve $h$ by a smooth approximate identity of rotations (an average of support functions with width one is such), then take a small Minkowski mixture with the radius-$1/2$ ball. The last operation supplies positive lower and upper gaps because width gives $Q(u)+Q(-u)=I$ under the natural common tangent-space identification. For such a $K$, its support-point map $x(u)$ is smooth, its derivative on $T_u\mathbb S^{d-1}$ is $Q(u)$, and $x(-u)=x(u)-u$. It is injective: if $x(u)=x(v)$ for independent normals then it stays the same along their shorter normal arc, contradicting positive definite derivative; $v=-u$ is ruled out by width. Consequently $|x(u)-x(v)|=1$ only for $v=-u$, since the difference unit direction singles out the two support points and their normals.

For any chosen $\delta>0$, construct a smooth embedded regular arc in $\mathbb{RP}^{d-1}$ that is $\delta$-dense. Use the usual dense affine chart. The image of some finite Euclidean box is $\delta/4$-dense by compactness. A sufficiently fine Cartesian mesh in that box has $\delta/4$-dense image relative to the box. Traverse its grid vertices by an embedded snake path: run the lower-dimensional snake forward and backward at alternating levels, joining corresponding endpoints between levels; grid edges meet only at shared grid vertices, visited once. Smooth corners in disjoint arbitrarily small neighborhoods, retaining $\delta$-density and regularity. This also works in dimension one without bends. Lift the arc to a smooth $u(t)$ in $\mathbb S^{d-1}$; no pair of distinct arc parameters has the same or antipodal lift. Reparametrize to $0\le t\le L$ by the smooth positive definite quadratic form $Q(u)(I-Q(u))$:
\[
\langle Q(u(t))(I-Q(u(t)))u'(t),u'(t)\rangle=1.
\tag{1}
\]

## 4. The chain of exact unit distances

For $s>0$, consider two offset tracks
\[
P_s^+(t)=x(u(t))+s u(t),\qquad
P_s^-(t)=x(-u(t))-s u(t)=x(u(t))-(1+s)u(t).
\]
Write $D_s^\pm(t,h)=|P_s^\pm(t)-P_s^\mp(t+h)|^2$. For $0\le t,t+h\le L$, small $h\ge0$, uniformly in $t$ and small $s$,
\[
D_s^\pm(t,h)=(1+2s)^2-
[1+s(1+s)|u'(t)|^2]h^2+O(h^3).
\tag{2}
\]
The derivative has the uniform expansion $\partial_h D_s^\pm=-2[1+s(1+s)|u'|^2]h+O(h^2)$. In detail $P_s^\pm{}'$ are tangent to the sphere normal $u$, equal respectively to $(Q+sI)u'$ and $-( (1+s)I-Q)u'$. Thus the linear term vanishes; differentiating $u\cdot P_s^\pm{}'=0$ gives $u\cdot P_s^\pm{}''=-u'\cdot P_s^\pm{}'$. In either sign the quadratic coefficient in the squared distance is the negative of the quadratic form of
\[
(Q+sI)((1+s)I-Q)=Q(I-Q)+s(1+s)I,
\]
which is (2) by (1). Uniform remainder and derivative follow from smoothness on the compact arc. Positivity and smoothness hold after the optional tiny smoothing of the initial grid arc at endpoints as needed; all one-sided estimates at endpoints already follow from the compact arc.

Choose a fixed small $h_0>0$ so (2) is strictly decreasing in $h$ on $0<h\le h_0$ whenever the parameters lie on the arc, for all sufficiently small $s$. At $h=\tfrac32\sqrt{s}$ the value is $>1$, and at $h=\tfrac52\sqrt{s}$ it is $<1$, whenever those parameters are available, since $(1+2s)^2=1+4s+4s^2$. Starting at $t_0=0$ with the positive track, alternately move to the opposite track at the unique subsequent time at distance one, as long as such time within $h_0$ exists. Each step is between $\tfrac32\sqrt{s}$ and $\tfrac52\sqrt{s}$ (both strict for small $s$); if a full step is no longer possible, the final gap to $L$ is at most $\tfrac52\sqrt{s}$. For small $s$ there is at least one step. The chain is finite and exact.

All nonadjacent tracks still have distance at most one. For pairs with $|t-t'|\le h_0$, same-sign distances are uniformly $<1$ by taking $h_0,s$ small. Opposite-sign nonadjacent pairs have at least three steps, so their separation in parameters exceeds $\tfrac92\sqrt{s}$; monotonicity then makes the distance $<1$, as the upper contact bracket $\tfrac52\sqrt{s}$ lies between the pair. For pairs with $|t-t'|\ge h_0$, the limiting $s=0$ distances are uniformly $<1$ by compactness, distinct projective directions and the uniqueness of the antipodal diameter pair explained above. Small $s$ preserves this strict bound. Thus the set of sampled points has diameter one and its diameter graph contains a spanning chain.

Both even and odd subsequences now sample the full lifted arc with parameter error $O(\sqrt{s})$: internally they skip at most two steps, and each has an endpoint sample within two steps of each end. Since the projective image is $\delta$-dense, the normals of the combined two signed tracks approximate all spherical normals; for every $u$ either $u(t)$ or $-u(t)$ lies within projective-net error of $u$. Uniform continuity of the support map shows the sampled points approach all of $\partial K$ to within a quantity tending to zero as $\delta\to0$ then $s\to0$ with the arc fixed. All sampled points are at distance $s$ from their boundary origins. Therefore their convex hulls approximate $K$ in Hausdorff distance. Apply §1, and then the smooth approximation, to obtain the asserted density of extreme width-one bodies in every dimension.


