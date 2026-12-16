# A uniform volume upper bound from the two seam poles

**Theorem.** If a convex body has surface area \(S\) and two distinct boundary points whose spherical outward normal cones have area at least \(\pi\), then
\[
 \frac{V}{S^{3/2}}\le\frac1{3\sqrt{8+2\pi}}<0.08820.
\]
In particular, this applies to all perimeter-halving folds of convex sheets, including arbitrary smooth sheets by the continuity result in [attainment.md](attainment.md). Combined with the explicit rectangle, TOPP Problem 62's unit-area maximum lies strictly between \(0.06674\) and \(0.08820\). This bound does not identify an optimizer, and no sharpness for the point-cone constraint is claimed.

## The two normal holes

Assume positive volume, since the flat case is immediate. At each of the two specified points \(p_i\), let \(N_i=\{u\in S^2:u\cdot(p_i-y)\ge0\ \forall y\in K\}\) and \(\Omega_i=\operatorname{int}_{S^2}N_i\). Each is spherically convex, and its closure is inside an open hemisphere: if \(B(z,a)\) is an interior ball, then \(u\cdot(p_i-z)\ge a>0\) on \(N_i\). The two interiors are disjoint. Indeed a direction in the interior of \(N_i\) supports only at \(p_i\): if another point attained the same support value, a small change in the support direction toward that point would contradict interiority. Boundaries of these convex spherical regions have zero spherical area.

Put \(T=S^2\setminus(\Omega_1\cup\Omega_2)\) and
\[
 W=\{x:u\cdot x\le1\text{ for all }u\in T\}.
\]
This body contains the unit ball and is bounded since every spherical direction is within a distance less than \(\pi/2\) of \(T\), uniformly: if inside a hole, use that the closure of that hole is compact inside an open hemisphere. Its support function is exactly 1 on \(T\). The surface area measure \(S_K\) is supported in \(T\), because the support direction in either hole can come only from the corresponding singleton \(p_i\), of zero surface area. Minkowski's first inequality in \(\mathbb R^3\) thus gives
\[
 V(K)^{2/3}V(W)^{1/3}\ \le\ V(K,K,W)
 =\tfrac13\int h_W\,dS_K=S/3.
 \tag{1}
\]
Along a unit radial direction \(v\),
\[
 \rho_W(v)=\frac1{\max_{u\in T}u\cdot v}=\sec(\operatorname{dist}(v,T)).
 \tag{2}
\]
If \(v\in\Omega_i\), its distance to \(T\) is the distance to that hole's boundary, because the boundary belongs to \(T\). Thus \(V(W)=\frac13\int_{S^2}\rho_W^3\) separates into the unit-ball volume and two independent increments from the holes.

## Spherical erosion comparison

For a closed convex spherical region \(N\) contained in a hemisphere with area at least \(\pi\), let
\[
 N_r=\{v\in N:\operatorname{dist}(v,S^2\setminus N)\ge r\}\quad(r>0),\qquad A(r)=\operatorname{area}(N_r).
\]
At \(r=0\) set \(A(0)=\operatorname{area}(N)\). Write \(N=\bigcap_{a\in F}\{v:a\cdot v\ge0\}\), using its compact set \(F\) of unit spherical polar directions. Distance to the complement of an individual hemisphere, from the inside, is \(\arcsin(a\cdot v)\). Consequently \(N_r=\bigcap_{a\in F}\{v:a\cdot v\ge\sin r\}\). At every boundary point of a nonempty \(N_r\) with positive area, the minimum over compact \(F\) is attained at some active \(a\). The associated circle has geodesic radius \(\pi/2-r\) and geodesic curvature \(\tan r\), and its cap contains \(N_r\) globally. This verifies exactly the local supporting-circle definition of \(\lambda\)-convexity with \(\lambda=\tan r\), **also at corners and nonsmooth intersections**.

Use [Borisenko–Drach, *Extreme properties of curves with bounded curvature on a sphere*, Definition 1 and Theorem 2](https://arxiv.org/pdf/1605.09157#page=3). For this positive \(\lambda\), the perimeter of a \(\lambda\)-convex region with area \(A\) is at most the perimeter \(P_\lambda(A)\) of the \(\lambda\)-lens with that area. To invert their stated inequality, their lens area as a function of its perimeter \(p\) is
\[
 f_\lambda(p)=4\arctan\!\big(k\tan(\sqrt{1+\lambda^2}p/4)\big)-\lambda p,\quad k=\lambda/\sqrt{1+\lambda^2}.
\]
Here \(0<p<2\pi/\sqrt{1+\lambda^2}\), including the limiting cap at equality. This function has derivative
\(\lambda(1-k^2)\tan^2(\sqrt{1+\lambda^2}p/4)/(1+k^2\tan^2(\sqrt{1+\lambda^2}p/4))>0\).
Its range is the full area range \(0\) to the cap's area; \(N_r\) lies in a radius-\((\pi/2-r)\) cap, so its area and its perimeter are in the needed ranges. Perimeter monotonicity here follows from spherical Crofton: a great circle crossing a convex region's interior crosses the interior of any containing region, and has two transverse boundary intersections.

Let \(L\) be a spherical lune of area \(\pi\), and put \(a(r)=\operatorname{area}(L_r)\). For \(0<r<\pi/4\), \(L_r\) is precisely an intersection of two radius-\((\pi/2-r)\) spherical caps, so attains the lens bound. Coarea for the spherical distance to the complement gives \(A'=-P(N_r)\) and \(a'=-P(L_r)\) almost everywhere (on positive distance the gradient has norm one almost everywhere). In particular the areas are locally absolutely continuous on \(r\in(0,\pi/4)\) and continuous at \(0\); the same formula with zero area applies beyond extinction. It follows that
\[
 A(r)\ \ge\ a(r) \quad (r\ge0).
 \tag{3}
\]
Here are the comparison details without an ODE uniqueness assumption: in any open component where \(A-a<0\) and \(a>0\), the difference is nondecreasing, since
\(A'\ge -P_{\tan r}(A)\ge -P_{\tan r}(a)=a'\) almost everywhere, taking \(P_\lambda(0)=0\). The difference starts with nonnegative value at the left endpoint (or at \(r=0\)), impossible. Once \(a=0\) the inequality is automatic. Coarea absence of plateaus can be seen by differentiating along an arc to a nearest complement point at differentiability points of the distance; the derivative has absolute value one. The positive-distance levels bound the erosions.

Because \(\sec^3 r\) is increasing, layer-cake applied to (3) and (2) bounds the increment of each hole below by that of a lune \(L\) of area \(\pi\). Thus \(V(W)\ge V(W_0)\), where \(W_0\) is the masked body for the two opposite lunes \(\{\pm u_x>|u_y|\}\) on \(S^2\).

## Reference body volume and folding application

The allowed horizontal directions for these two lunes are the unit \(v=(v_x,v_y)\) with \(|v_x|\le |v_y|\). Their planar unit-support body is
\[
 Q=\operatorname{conv}\big(B^2(0,1),\ \pm\sqrt2\,e_1\big).
\]
Indeed both have polar body \(B^2(0,1)\cap\{|p_x|\le1/\sqrt2\}\), the convex hull of those allowed circle arcs. For each allowed unit \(v\), all normals \((\cos\theta\,v,\sin\theta)\), \(-\pi/2\le\theta\le\pi/2\), are allowed in space. Optimizing the constraint \( (x,y)\cdot v\cos\theta+z\sin\theta\le1\) over \(\theta\) and using both \(v,-v\) gives the horizontal section \(\sqrt{1-z^2}\,Q\) at \(|z|\le1\). Each planar tip adds area \(1-\pi/4\) to the disk (tangent triangle minus circular segment, or integrate that planar wedge), so \(|Q|=2+\pi/2\). Thus
\[
 V(W_0)=(2+\pi/2)\int_{-1}^1(1-z^2)\,dz=(8+2\pi)/3.
\]
Substitute into (1). The decimal comparison follows from \(314159/100000<\pi\) by squaring. The reference body is used only as a volume comparator. It is not asserted to arise by folding a sheet.

For a polygon sheet, at either seam fixed point having incident planar wedge \(\alpha\le\pi\), the folded cone angle is \(\alpha\); two sides of this single wedge are identified. Its spherical normal cone has area \(2\pi-\alpha\ge\pi\). For example: the tangent link on \(S^2\) has perimeter \(\alpha\), and its polar polygon has angles complementary to these side lengths, so spherical excess gives \(2\pi-\alpha\). The two poles of a positive-volume fold are distinct. This proves the bound for polygon sheets. Every fold of an arbitrary convex sheet is a Hausdorff volume limit of normalized polygon folds with the same limiting normalized arclength phase, as proved in [attainment.md](attainment.md); hence the same upper bound applies. Alternatively, for a nonflat limit the polygon pole images converge to the actual pole images, using the closest-point comparison in [AKP §3, Lemma 3.9](https://anton-petrunin.github.io/alexandrov/alexandrov.pdf#page=32). Normal cones are then upper semicontinuous under Hausdorff convergence (limit support inequalities), so each actual pole inherits normal cone area at least \(\pi\). No unstated curvature formula for a smooth sheet is required.
