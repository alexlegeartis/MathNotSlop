# Wider inscribed polytopes in centrally symmetric convex bodies (2017)

## Original question

For a bounded convex set with nonempty interior, let \(w(C)\) be its minimum Euclidean width over unit directions. Write \(\lambda_n(C)=\sup w(P)/w(C)\) over contained convex polytopes with at most \(n\) vertices, and \(\Lambda_n(\mathcal B)=\inf_{C\in\mathcal B}\lambda_n(C)\). Let \(\mathcal K^d\) and \(\mathcal M^d\) denote all such bodies and the centrally symmetric subfamily. Lassak's [2017 journal p.25](https://www.impan.pl/shop/en/publication/transaction/download/product/92128#page=5) and [March 2017 preprint p.4](https://arxiv.org/pdf/1703.10110v1#page=4) expressly ask whether the first estimate of Corollary 1.2, \(\Lambda_{2d}(\mathcal K^d)\ge 1/\sqrt d\), can be improved for centrally symmetric hosts, at least in dimension three, by analogy with his planar deltoid.

**Theorem.** For \(d=2k+e\ge2\), \(k=\lfloor d/2\rfloor\), \(e\in\{0,1\}\),
\[
\Lambda_{2d}(\mathcal M^d)\ge [27k/16+e]^{-1/2}>d^{-1/2}.
\]
In particular \(\Lambda_6(\mathcal M^3)\ge4/\sqrt{43}\), and in even dimension the improvement is by a factor \(\sqrt{32/27}\).

## Proof

Translate the center of \(C\) to the origin and set \(r=w(C)/2\). Since \(h_C(u)=h_C(-u)\ge r\) for all unit \(u\), the supporting-halfspace representation gives \(B(0,r)\subset\overline C\). This is the previously known ball reduction of [Gritzmann–Lassak (1989), Theorem (3), pp. 629, 633](https://web.archive.org/web/20190430224403id_/https://link.springer.com/content/pdf/10.1007%2FBF02187752.pdf#page=7). If \(C\) is nonclosed, scaling a polytope in the ball by \(1-\eta\), \(0<\eta<1\), puts it in \(\operatorname{int} C=\operatorname{int}\overline C\); letting \(\eta\) decrease to zero gives the same supremum. It suffices to construct the polytope in the ball.

Lassak's own planar deltoid has consecutive vertices
\[
A=r(1,0),\quad B=r(-1/3,2\sqrt2/3),\quad C'=r(-1,0),\quad D=r(-1/3,-2\sqrt2/3).
\]
A convex polygon's minimal width occurs perpendicular to an edge: on an interval with fixed supporting vertices its positive width is \(a\cos\theta+b\sin\theta\), strictly concave there. The altitudes to \(AB\) from \(C'\) and \(D\) are \(2r/\sqrt3\) and \(8r\sqrt3/9\); those to \(BC'\) from \(A\) and \(D\) are \(2r\sqrt{2/3}\) and \((4/3)r\sqrt{2/3}\). Reflection gives the remaining edges. Thus \(w(Q)=8r\sqrt3/9\), and the ratio to the diameter is \(c=4\sqrt3/9\). The printed factor in the source is twice this ratio, though its decimal approximation and coordinates are consistent with the ratio here.

Take \(k\) mutually orthogonal two-dimensional planes, and when \(e=1\) their orthogonal complementary line. Put a radius-\(r\) deltoid in each plane and a length-\(2r\) centered segment on the possible line. Their convex hull \(P\) lies inside the ball, is full-dimensional, and has at most \(4k+2e=2d\) vertices.

For any unit \(u\), let \(u_i\) and \(u_*\) be its orthogonal components, taking \(u_*=0\) if \(e=0\). Put \(L=w_u(P)/(2r)\). Monotonicity of width under containment and homogeneity of projected width give \(L\ge c\|u_i\|\) for every plane and \(L\ge\|u_*\|\) if the line is present. Hence
\[
1=\sum_i\|u_i\|^2+\|u_*\|^2\le (k/c^2+e)L^2=(27k/16+e)L^2.
\]
Taking the minimum over directions and the infimum over hosts proves the theorem, since \(27k/16+e<2k+e=d\).

For compact hosts, if boundary-inscribed vertices are desired, extend each generating vertex \(x_j\) radially to \(\alpha_jx_j\in\partial C\), \(\alpha_j\ge1\). Since the original hull contains zero, choose convex weights \(t_j\) with \(\sum_jt_jx_j=0\). The weights proportional to \(t_j/\alpha_j\) express zero in the new hull, so the latter contains each original \(x_j\), and therefore the original hull. Its width cannot decrease.

## Companion estimate

Replacing one deltoid by a regular pentagon of width ratio \(p=(1+\cos(\pi/5))/2=(5+\sqrt5)/8\) uses at most \(2d+1\) vertices. By the same proof,
\[
\Lambda_{2d+1}(\mathcal M^d)\ge[p^{-2}+(27/16)(k-1)+e]^{-1/2}>\sqrt{3/(3d-2)}
\]
for \(d\ge3\), since \(p^{-2}<4/3\). This also improves the second general-body bound of Corollary 1.2 for symmetric hosts with \(2d+2\) vertices. It is not a separate historical problem or an optimality claim.

## Related work

The reduction to a ball is due to Gritzmann–Lassak, [DOI:10.1007/BF02187752](https://doi.org/10.1007/BF02187752). Both planar blocks are in Lassak's 2017 paper, [DOI:10.4064/cm6856-7-2016](https://doi.org/10.4064/cm6856-7-2016). The new estimate follows by the orthogonal combination and its directional width bound. Neither the planar blocks nor the operation of taking a free sum is new. No optimal-width classification or all-body extension is claimed; no central symmetry of the contained polytope is imposed.

## AI Usage

OpenAI Dot developed the orthogonal combination, verified the width calculations, and prepared the proof.

## AI Reviewers

An independent OpenAI Dot researcher verified the exact original question, all mathematical steps, the two scope qualifications, the companion result and scoped mathematical priority. No human peer review or formal verification is claimed.
