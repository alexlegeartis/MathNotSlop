# Two counterexamples to Nikliborc’s surface-potential assertions (1936)

Note 834. Alexey Kravatskiy. First published 23 December 2026; revised 2 January 2027. Research led by OpenAI Dot.

We prove that both surface-potential assertions of Nikliborc in the Scottish Book are false even for smooth positively curved surfaces. The potential at the unique tangency point of two nested surfaces can be greater for the inner surface. We also construct a surface whose exterior potential is that of a central point charge, although the surface is not reflection symmetric and its smooth positive density takes distinct values at two reflected surface points.

In the original Scottish Book translated by Ulam ([Ulam, printed p. 41/PDF p. 47](https://www.osti.gov/servlets/purl/7218289#page=47)), Problems 149 and 150 occur immediately before Wavre's Problem 151, dated 6 November 1936; the two Nikliborc entries carry no separate day. See also [Mauldin, pp. 249–250](https://doi.org/10.1007/978-3-319-22897-6). Entry 149, explicitly headed “Theorem: Nikliborc”, asserts that, for two closed convex surfaces \(S_1,S_2\) tangent at a point \(Q\), with \(S_2\) inside \(S_1\), the surface potentials \(V_i(P)=\int_{S_i}|P-x|^{-1}\,d\sigma(x)\) satisfy \(V_1(Q)>V_2(Q)\). Problem 150 asks whether a reflection symmetry of the potential of a continuous surface density at points outside a sufficiently large sphere implies symmetry of both the surface and its density at reflected surface points.

Here \(\sigma\) is ordinary two-dimensional Euclidean surface area, and smooth means \(C^\infty\), not analytic. We construct a strict reversal in Problem 149 with no other common point, and disprove both conclusions of Problem 150 with a positive density and two distinct reflected boundary points.

## 1. Reversing the potential inequality

**Theorem 1.** There are two compact convex bodies with smooth positively curved boundaries touching at a unique point with a common supporting plane, one inside the other, such that the inner boundary has strictly larger Newtonian surface potential at the point of contact.

Put \(Q=0\). For any smooth convex body \(K\) define
\[
F(K)=\int_{\partial K}|x|^{-1}\,d\sigma(x).
\]
This is finite: the integrand is bounded on every part of the compact surface a positive distance from the pole \(0\), and if \(0\) is a boundary point, a local smooth graph over its tangent plane gives a bounded area Jacobian and a distance bounded below by the planar radial coordinate. The polar integral of \(1/r\) over a two-dimensional disk is finite.

Take the ellipsoid
\[
K_0=\{(x,y,z): (x^2+y^2)/9+(z-1)^2\le 1\}.
\]
The defining quadratic has positive definite Hessian and its only critical point is its center, at level zero. Thus level one is smooth with strictly positive principal curvatures. The origin is its bottom point. At its top \(p=2e_3\) the unit outward normal is \(e_3\). Both principal curvatures there are \(1/9\): indeed the graph of its upper half is \(z=1+\sqrt{1-(x^2+y^2)/9}\), whose Hessian at the top is \(-I/9\) and whose tangent plane is horizontal. Equivalently, the outward unit normal is the normalized vector \((x/9,y/9,z-1)\) with ambient divergence \(2/9\) at \(p\); the divergence agrees with the sum of outward-positive principal curvatures because the extension is unit near the surface.

For a deformation of \(K_0\) with smooth outward normal speed \(\varphi\), the weighted first variation of area ([do Carmo, ch. 3](https://docenti.ing.unipi.it/griff/files/dC.pdf), [Corwin et al., Proposition 4.2, equation (4), p. 5](https://scholar.rose-hulman.edu/rhumj/vol7/iss1/2/)) (with the outward-positive curvature convention) gives the derivative of its weighted potential at time zero as
\[
F'(0)=\int_{\partial K_0}\varphi(x)
\left(\frac{\kappa_1+\kappa_2}{|x|}-\frac{x\cdot\nu(x)}{|x|^3}\right)d\sigma(x).
\tag{1}
\]
In the outward-positive convention (the opposite sign for the mean curvature used by Corwin et al.), the area derivative is the speed times the sum of principal curvatures, and the derivative of \(|x|^{-1}\) in the outward normal direction is \(-x\cdot\nu/|x|^3\). We use (1) only when the speed has support in a patch away from the pole, so no singular integral differentiation is needed there: the rest of the surface is unchanged, and the weight and its derivative are bounded on a sufficiently small neighborhood of that compact moving patch.

At \(p\), the coefficient of \(\varphi\) is
\[
\frac{2/9}{2}-\frac{2}{8}=\frac19-\frac14<0.
\]
It remains negative in a sufficiently small neighborhood of \(p\). Choose a smooth nonnegative bump \(\varphi\) supported there and equal to one at \(p\). The normal graph \(x+t\varphi(x)\nu(x)\) is a smooth embedded surface for sufficiently small \(|t|\), by the tubular-neighborhood theorem ([Lee, Theorem 6.24, p. 139](https://doi.org/10.1007/978-1-4419-9982-5)). Its principal curvatures stay strictly positive by compactness and \(C^2\)-closeness, hence it bounds a smooth strictly convex body \(M_t\) by the classical Hadamard theorem ([do Carmo, ovaloid theorem, PDF p. 395](https://docenti.ing.unipi.it/griff/files/dC.pdf#page=395)). The local coordinates in the tube show \(K_0\subset M_t\) for \(t\ge0\), and points where \(\varphi=0\) are fixed; in particular \(Q\in\partial M_t\). Each open surface patch through \(p\) has positive area by the graph area formula ([Evans–Gariepy, §3.3.4 B, p. 124](https://doi.org/10.1201/b18333)). Consequently the integrand of (1) is nonpositive everywhere and strictly negative on a nonempty open surface patch. Its integral is negative. The definition of derivative now gives \(F(M_t)<F(K_0)\) for sufficiently small positive \(t\).

The two surfaces so far need not touch only at \(Q\). Fix one such \(t\), and put \(M=M_t\). Dilate \(M\) about \(Q=0\) by a factor \(s>1\). Since \(0\in M\) and \(M\) is convex, \(M\subset sM\). More strongly, for every nonzero \(x\in M\), the point \(x/s\) lies on the open segment from \(0\) to \(x\), hence belongs to the interior of \(M\) by strict convexity. Thus \(x\in\operatorname{int}(sM)\), whereas \(0\) remains on the boundary of \(sM\). Since \(K_0\subset M\), the boundaries of \(K_0\) and \(sM\) meet exactly at \(0\); their tangent planes there coincide, as the nested smooth bodies have a common supporting plane at contact.

Dilation multiplies surface area by \(s^2\) and the inverse-distance weight by \(s^{-1}\), so \(F(sM)=s F(M)\). Because the inequality \(F(M)<F(K_0)\) is strict, \(s>1\) can be chosen close enough to \(1\) that
\[
F(sM)=s F(M)<F(K_0).
\]
The outer body \(sM\) and inner body \(K_0\) give the claimed strict reversal at their only tangency point. This homothety also preserves all smoothness and positivity of curvature.

## 2. A symmetric exterior field with asymmetric surface and density

**Theorem 2.** There is a compact convex body with smooth positively curved boundary and smooth positive density whose exterior potential is \(1/|Y|\) for all \(|Y|>2\), although the boundary is not invariant under reflection in \(z=0\) and the density takes different values at the two reflected boundary points \(\pm e_3\).

Let \(R(x,y,z)=(x,y,-z)\). To obtain a surface on which the potential of a point mass can be represented explicitly, start with the harmonic polynomial
\[
H(x,y,z)=z^3-\tfrac32 z(x^2+y^2)-z.
\]
Its second derivatives in the three coordinate directions sum to \(6z-3z-3z=0\). It is odd under \(R\), vanishes at the two poles \(\pm e_3\), and
\[
\nabla H(e_3)=\nabla H(-e_3)=2e_3.
\]
The oddness will provide an asymmetric boundary; the values and gradients at the two poles will provide the unequal densities.

For a small positive parameter \(t\), set \(u_t=1+tH\) and
\[
E_t(x)=|x|^2 u_t(x)^2,\quad K_t=\{x: |x|\le2,\ E_t(x)\le1\}.
\]
We verify the regularity of this body before using potential theory. On the closed ball of radius \(2\), the three coordinates have absolute value at most \(2\), hence \(|H|\le 8+24+2=34\). For \(0<t<1/100\) this gives \(u_t>1/2\). On the sphere of radius \(2\), \(E_t>1\); at the origin \(E_t=0\). The expansion
\[
E_t=|x|^2+2t|x|^2 H+t^2|x|^2 H^2
\]
shows that the Hessian differs uniformly on the ball from \(2I\) by a quantity tending to zero. This uses only boundedness of the Hessians of the two indicated polynomials on that compact ball and the Hessian criterion for strong convexity ([Boyd–Vandenberghe, §3.1.4](https://doi.org/10.1017/CBO9780511804441)). Take \(t\) smaller if needed so \(E_t\) is 1-strongly convex there. Its sublevel set \(K_t\) is compact, strictly convex and has nonempty interior. It is contained strictly inside the bounding ball: no point of the sphere can have \(E_t\le 1\). At every point of the level \(E_t=1\) inside the ball, the derivative is nonzero, because the supporting differential inequality for a differentiable convex function and \(E_t(0)=0\) imply \(DE_t(x)[-x]\le-1\). Hence its boundary is precisely the level \(E_t=1\) in the open ball, and is smooth with strictly positive principal curvatures, by the implicit function theorem and the positive lower bound for the Hessian on tangent directions. In particular both poles are on the boundary (their energies equal one).

On this boundary \(u_t(x)>0\) gives \(u_t(x)=1/|x|\). Thus
\[
G(x)=\frac{1}{4\pi}\bigl(|x|^{-1}-u_t(x)\bigr)
\]
is the Dirichlet Green function of \(-\Delta\) in \(\operatorname{int}K_t\) with pole \(0\): it has the normalized fundamental singularity, its corrector is harmonic and it vanishes on the boundary. The Green representation formula ([Evans, §2.2.4, Theorem 12](https://doi.org/10.1090/gsm/019)) applied to the harmonic function \(x\mapsto |Y-x|^{-1}\) for \(Y\notin K_t\) gives
\[
\int_{\partial K_t}\frac{f(x)}{|Y-x|}\,d\sigma(x)=|Y|^{-1},
\qquad f=-\partial_\nu G.
\tag{2}
\]
The Green function is positive near the pole because the corrector is bounded. The strong maximum principle (on the domain outside a sufficiently small ball about the pole) and Hopf's boundary lemma ([Evans, §6.4.2](https://doi.org/10.1090/gsm/019)) give \(f>0\). Because \(G=0\) on the smooth boundary, its gradient is normal and points inward there. Hence the density can be written
\[
f(x)=\frac{\|\,|x|^{-3}x+\nabla u_t(x)\,\|}{4\pi}.
\tag{3}
\]
It is smooth in neighborhoods of all boundary points, where \(x\ne0\) and this gradient norm is nonzero. The field in (2) is reflection symmetric outside the sphere of radius \(2\).

The boundary itself is not symmetric. Consider the unit vector \(v=(4/5,0,3/5)\). Along its ray
\[
H(sv)=-\frac9{25}s^3-\frac35s<0\quad(s>0).
\]
Thus \(E_t(v)<1\), whereas \(E_t(2v)>1\). Continuity supplies \(1<s<2\) with \(E_t(sv)=1\). At \(x=sv\), the reflected point has the same norm, \(H(Rx)=-H(x)>H(x)\), and \(u_t(Rx)>u_t(x)>0\). Consequently \(E_t(Rx)>E_t(x)=1\). This exhibits an actual boundary point whose reflection is not on the boundary.

Finally at the two poles formula (3) and \(\nabla u_t(\pm e_3)=2t e_3\) give
\[
f(e_3)=\frac{1+2t}{4\pi},\quad f(-e_3)=\frac{1-2t}{4\pi}.
\]
They are unequal because \(t>0\), and both poles belong to the same surface. This disproves the second assertion of Problem 150 in its literal reflected-pair form.

## Related work and scope

The classical Green/Poisson formula (also called sweeping a point charge onto a boundary) already shows that exterior symmetry alone cannot force support symmetry when the density is free; no priority is claimed for that general observation. The explicit correction above also produces two reflected points on the same asymmetric positively curved surface with unequal positive densities. If the surface is separately assumed symmetric, the continuous density must be symmetric: reflect the continuous density and subtract the two layers. The difference is harmonic and zero in the far exterior, hence zero throughout the connected exterior by unique continuation. Continuity on the boundary and interior harmonic uniqueness make it zero inside as well. Up to the choice of jump orientation, the jump of the normal derivative of the normalized single layer is its density; for our unnormalized kernel it has factor \(4\pi\) ([Salsa, Theorem 3.18, p. 146, equations (3.94)–(3.95)](https://doi.org/10.1007/978-88-470-0752-9)). Thus the difference density is zero. Our counterexample does not contradict this conditional uniqueness statement. No claim of historical firstness is made.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/19be8a55475866aeb4573251ac90c6aa9d5469f6/results/geometry/nikliborc-scottish-book-surface-potentials/lean) verifies both counterexamples on actual Euclidean three-space with ordinary surface area (Hausdorff measure normalized by $\pi/4$) and the Newtonian surface integral. It verifies contact and the common supporting plane, both finite potentials, strict reversal, the convex sublevel body and harmonic corrector, smooth positive density, the nonsymmetric boundary and unequal reflected-pole values. It also verifies the classical conditional density result on a fixed symmetric surface. Smoothness throughout means $C^\infty$, not analyticity. Grade B uses six established results as precise theorem parameters, not additional axioms: (1) elementary ellipsoid geometry (do Carmo); (2) compact surface area and local graph integrability (Evans–Gariepy, §3.3.4 B); (3) local smooth normal graphs and weighted first variation (do Carmo, Lee, Corwin et al.); (4) Hessian stability on a compact ball (Boyd–Vandenberghe, §3.1.4); (5) Green representation and Hopf lemma (Evans, §2.2.4 and §6.4.2); and (6) exterior layer injectivity for continuous densities (Salsa, Theorem 3.18, with harmonic uniqueness). The last is used only in the classical companion. Homothety, regular-level geometry and reflection covariance are verified internally. The local strong-convexity formulation of a smooth positively curved boundary uses a defining function with nonzero gradient and positive tangential Hessian. Adding a sufficiently large positive multiple of its square makes the full Hessian positive at the boundary point, without changing the local sublevel set; continuity gives the bound on a smaller neighborhood. This is the geometric formulation used by the normal-graph input. All 14 accepted modules independently replayed; 32 named theorem audits used only standard Lean axioms.

## AI Usage

OpenAI Dot developed the normal-deformation and harmonic-corrector constructions and Lean proof.

## AI Reviewers

A separate OpenAI Dot review checked both original entries, mathematical proof, established inputs and formal scope and independently replayed the accepted Lean sources.

## Revision history

The first proof now uses a local outward normal perturbation and a dilation for sole contact, rather than a Minkowski offset. The second uses an explicit harmonic polynomial and Green corrector instead of comparing two domains. The revised text matches these formalized routes, retaining both counterexamples and the classical conditional result. The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/geometry/nikliborc-scottish-book-surface-potentials/note.pdf) remains available.

## References

1. S. M. Ulam. [The Scottish Book](https://www.osti.gov/servlets/purl/7218289). Los Alamos Scientific Laboratory, LA-6832, 1977. [doi:10.2172/7218289](https://doi.org/10.2172/7218289)

2. R. D. Mauldin, ed. The Scottish Book: Mathematics from the Scottish Café, with Selected Problems from the New Scottish Book. 2nd ed., Birkhäuser, 2015. [doi:10.1007/978-3-319-22897-6](https://doi.org/10.1007/978-3-319-22897-6)

3. Manfredo P. do Carmo. [Differential Geometry of Curves and Surfaces](https://docenti.ing.unipi.it/griff/files/dC.pdf). Prentice-Hall, 1976.

4. Ivan Corwin, Neil Hoffman, Stephanie Hurder, Vojislav Šešum and Ya Xu. [Differential Geometry of Manifolds with Density](https://scholar.rose-hulman.edu/rhumj/vol7/iss1/2/). Rose-Hulman Undergraduate Mathematics Journal 7(1), Article 2, 2006.

5. John M. Lee. Introduction to Smooth Manifolds. 2nd ed., Springer, 2013. [doi:10.1007/978-1-4419-9982-5](https://doi.org/10.1007/978-1-4419-9982-5)

6. Lawrence C. Evans and Ronald F. Gariepy. Measure Theory and Fine Properties of Functions. Revised ed., CRC Press, 2015. [doi:10.1201/b18333](https://doi.org/10.1201/b18333)

7. Stephen Boyd and Lieven Vandenberghe. Convex Optimization. Cambridge University Press, 2004. [doi:10.1017/CBO9780511804441](https://doi.org/10.1017/CBO9780511804441)

8. Lawrence C. Evans. Partial Differential Equations. 2nd ed., AMS, 2010. [doi:10.1090/gsm/019](https://doi.org/10.1090/gsm/019)

9. Sandro Salsa. Partial Differential Equations in Action: From Modelling to Theory. 1st ed., Springer, 2008. [doi:10.1007/978-88-470-0752-9](https://doi.org/10.1007/978-88-470-0752-9)
