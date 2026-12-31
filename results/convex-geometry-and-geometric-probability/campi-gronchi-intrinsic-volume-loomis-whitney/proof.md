# The intrinsic-volume Loomis–Whitney conjecture (2011)

Note 1445. Alexey Kravatskiy.

Research led by OpenAI Dot. First published 25 December 2026; revised 31 December 2026.

## Abstract

We prove the 2011 conjecture of Campi and Gronchi: the \(m\)th intrinsic volume of a nonempty compact convex set in \(\mathbb R^n\) is at most \(1/(n-m)\) times the sum of the \(m\)th intrinsic volumes of its coordinate hyperplane projections. The key is convexity under a rank-one linear shadow system and Euler's identity for the homogeneous intrinsic volume. The inequality extends to weighted tight frames. We give all coordinate equality cases, including lower-dimensional sets, and a sharp affirmative answer to Campi–Gardner–Gronchi's Problem 7.1.

## The original questions

Campi and Gronchi [Campi–Gronchi, 2011, Eq. (27) and p. 13 of the author preprint](https://www3.diism.unisi.it/~campi/LWestimates3.PDF) ask whether

\[
V_m(K)\le \frac{1}{n-m}\sum_{i=1}^n V_m(K|e_i^\perp),
\qquad 1\le m<n,
\]

holds in general.

> “Does it hold for every \(m\) and for every convex body \(K\)?”

> [Campi and Gronchi (2011), immediately after Eq. (27).](https://www3.diism.unisi.it/~campi/LWestimates3.PDF#page=13)

They treat the cases \(m=1,n-1\), zonoids, and sets in an \(m\)-plane. Their definition of convex body includes lower-dimensional compact convex sets. Campi, Gardner and Gronchi [Campi–Gardner–Gronchi, 2013/2016, Eq. (5), pp. 2–3 of the preprint](https://arxiv.org/pdf/1311.7076v2) restate the conjecture for intermediate \(m\). Fradelizi, Manui, Meyer and Ndiaye [Fradelizi et al., 2026, Section 3.6, Eq. (53), pp. 34–35](https://arxiv.org/pdf/2607.03582v1) still discuss the unrestricted inequality as a conjecture in July 2026, while using the known zonoid case. The 2013 follow-up also asks about a reverse Cauchy–Schwarz inequality for projected intrinsic volumes:

> “Does (50) hold when \(m\in\{2,\ldots,n-3\}\)?”

> [Campi, Gardner and Gronchi (2013), Problem 7.1, p. 24.](https://arxiv.org/pdf/1311.7076v2#page=24)

We prove a stronger sharp bound than their Eq. (50).

For a subspace \(E\) let \(P_E\) denote orthogonal projection. For a unit vector \(u\), \(P_{u^\perp}=I-uu^T\). Write \(\dim K\) for the affine dimension and \(\operatorname{ri} K\) for the relative interior of \(K\). Normalize the intrinsic volumes by the Steiner formula

\[
\operatorname{vol}_n(K+rB^n)=\sum_{j=0}^n \kappa_{n-j}V_j(K)r^{n-j},
\]

where \(B^n\) is the Euclidean unit ball and \(\kappa_j\) is the \(j\)-dimensional volume of the unit ball, with \(\kappa_0=1\). We use their continuity, invariance under Euclidean motions, homogeneity of degree \(j\), and intrinsicness [Schneider, 2014](https://doi.org/10.1017/CBO9781139003858). In particular \(V_j(K)\) is zero exactly when \(\dim K<j\) for \(j\ge1\), and agrees with \(j\)-dimensional volume when \(\dim K=j\).

**Theorem 1.** Let \(K\subset\mathbb R^n\) be nonempty compact convex, \(1\le m<n\), and let \(u_1,\ldots,u_N\) be unit vectors with positive weights \(c_i\) satisfying \(\sum_i c_i u_i u_i^T=I_n\). Then

\[
\sum_{i=1}^N c_i V_m(P_{u_i^\perp}K)\ge(n-m)V_m(K). \tag{1}
\]

For \(u_i=e_i,c_i=1\), equality holds exactly in these cases:

- \(\dim K<m\): every such set;

- \(\dim K=m\): the affine hull is a translate of a coordinate \(m\)-plane;

- \(\dim K>m\): \(K\) is a possibly degenerate coordinate box, meaning a product of nonempty closed bounded intervals.

The theorem proves the projection equilibrium condition of Campi and Gronchi as well (see (6) below). It does not imply that a coordinate box with the same projection data always exists: for some lower-dimensional sets such a box does not exist. The claim to the contrary in the first version is withdrawn.

## Smoothness and shadow convexity

The mechanism is to differentiate a convex compression at the identity. Summing its supporting-line estimates in the frame directions leaves only the derivative of a scalar dilation.

We shall use Kubota's formula, in the normalization of [Besau–Hoehner–Kur, 2021, Eq. (3), p. 2 of the preprint](https://arxiv.org/pdf/1905.08862v2#page=2):

\[
V_m(C)=\binom{n}{m}\frac{\kappa_n}{\kappa_m\kappa_{n-m}}
\int_{G(n,m)}\operatorname{vol}_m(P_E C)\,d\gamma(E). \tag{2}
\]

Here \(G(n,m)\) is the Grassmannian of \(m\)-dimensional linear subspaces of \(\mathbb R^n\), \(\operatorname{vol}_m\) is Euclidean \(m\)-volume on each \(E\), and \(\gamma\) is its rotation-invariant probability measure. This measure is smooth and has full support.

**Lemma 1.** For any nonempty compact convex \(K\), the function \(F(A)=V_m(AK)\) is smooth on the invertible real matrices.

**Proof.** For invertible \(A\), put \(L=A^TE\). The map \(P_EA\) has kernel \(L^\perp\), so its restriction to \(L\) is a linear isomorphism onto \(E\) with volume Jacobian

\[
J(A,E)=\sqrt{\det_E(P_EAA^T|_E)}>0.
\]

Thus \(\operatorname{vol}_m(P_EAK)=J(A,E)\operatorname{vol}_m(P_LK)\). The change of variables \(E\mapsto A^TE\) is a smooth Grassmannian diffeomorphism with inverse \(L\mapsto A^{-T}L\). Its volume density and \(J\) depend smoothly on the parameters. Hence after this change of variables, the integrand in (2) is \(\operatorname{vol}_m(P_LK)W(A,L)\) for a smooth weight \(W\). The first factor is bounded, and the derivatives of the weight are bounded uniformly on the Grassmannian when \(A\) ranges over a compact neighborhood in the invertible locus. Differentiation under the integral proves the assertion. \(\square\)

**Lemma 2.** For a unit vector \(u\), put \(D_u(t)=I+(t-1)uu^T\). Then \(t\mapsto V_m(D_u(t)K)\) is convex and even on \(\mathbb R\).

**Proof.** This is a linear shadow system, a classical setting of Shephard [Shephard, 1964](https://doi.org/10.1007/BF02759738). We give the direct argument for later use in the equality proof. Fix \(E\in G(n,m)\); if \(E\subset u^\perp\), the projected volume is constant. Otherwise \(H=E\cap u^\perp\) has dimension \(m-1\). Choose a unit vector \(a\in E\cap H^\perp\), so \(E=H\oplus\mathbb R a\). For \(y\in P_HK\), let \(L_y=(K-y)\cap H^\perp\), a nonempty compact convex fiber. Write \(h_L(z)=\max_{x\in L}\langle x,z\rangle\) for the support function of \(L\).

The map \(P_ED_u(t)\) preserves the \(H\)-coordinate. The image of a fiber along \(a\) is an interval of length \(h_{L_y}(D_u(t)a)+h_{L_y}(-D_u(t)a)\), because \(D_u(t)\) is symmetric. These support values are bounded and upper semicontinuous in \(y\): compactness allows convergent subsequences of fiber maximizing points along a convergent base sequence. Fubini's theorem in the orthogonal sum \(E=H\oplus\mathbb R a\) gives

\[
\operatorname{vol}_m(P_ED_u(t)K)=
\int_{P_HK}\bigl(h_{L_y}(D_u(t)a)+h_{L_y}(-D_u(t)a)\bigr)\,dy . \tag{3}
\]

The measure \(dy\) is \((m-1)\)-dimensional Lebesgue measure on \(H\). For \(m=1\), integration over the zero-dimensional base means evaluating its single fiber. A lower-dimensional base of positive ambient dimension has measure zero. The integrand is convex in \(t\), as both arguments of the support functions are affine in \(t\). Hence every projected volume is convex, and (2) gives convexity of \(V_m(D_u(t)K)\). Reflection in \(u^\perp\) sends \(D_u(t)K\) to \(D_u(-t)K\); invariance gives evenness. \(\square\)

## Proof of the main result

**Proof.** Since \(D_u(0)=P_{u^\perp}\), the supporting-line inequality for Lemma 2 at \(t=1\), with Lemma 1, gives

\[
V_m(P_{u^\perp}K)\ge V_m(K)-DF(I)[uu^T]. \tag{4}
\]

Tracing the frame identity yields \(\sum_i c_i=n\). Sum the \(c_i\)-weighted inequalities and use linearity of the derivative and homogeneity \(F(sI)=s^mF(I)\) for \(s>0\):

\[
\begin{aligned}
\sum_i c_i V_m(P_{u_i^\perp}K)
&\ge nF(I)-DF(I)\Big[\sum_i c_i u_i u_i^T\Big]\\
&=nF(I)-DF(I)[I]\\
&=(n-m)F(I).
\end{aligned}
\]

This proves (1).

For equality in the coordinate case, every nonnegative tangent deficit in (4) must vanish. Consequently \(V_m(D_u(t)K)\) is affine on \([0,1]\) for each coordinate vector \(u\): the endpoints touch its supporting line at \(t=1\), and convexity squeezes the function between that line and its secant.

We first extract the geometric implication for one such \(u\). By (2), the integral over \(G(n,m)\) of the midpoint convexity gap for the projected volumes is zero. Each gap is nonnegative by the proof of Lemma 2. It is continuous in \(E\) by continuity of projected volume (use local orthonormal coordinates on \(E\)), and \(\gamma\) has full support. Thus each gap vanishes.

Take any \((m-1)\)-plane \(H\subset u^\perp\) for which \(P_HK\) has interior relative to \(H\). For a horizontal vector \(v\in H^\perp\cap u^\perp\) and a nonzero vertical vector \(w\in\mathbb R u\), choose \(E=H\oplus\mathbb R(v+w)\) and \(a=(v+w)/\lVert v+w\rVert_2\) in (3). The midpoint gap for the projected volume is the integral of the sum of the two nonnegative midpoint gaps of its support terms. For fixed direction \(z\), the function \(y\mapsto h_{L_y}(z)\) is finite and concave on \(P_HK\): interpolating maximizing points in two fibers gives a point in the interpolated fiber. It is therefore continuous on the interior of this base. Both gaps vanish at every interior \(y\), since a positive value there would give a positive integral on a neighborhood. The argument also holds for a zero-dimensional base, with measure one.

By positive homogeneity and the choice of \(v,w\), this gives

\[
h_{L_y}(v+w/2)=\tfrac12\bigl(h_{L_y}(v)+h_{L_y}(v+w)\bigr)
\]

for all horizontal \(v\) and vertical \(w\); the zero cases follow immediately from homogeneity. Replacing \(v\) by \(v/2\) and multiplying by two gives

\[
h_{L_y}(v+w)=h_{L_y}(v)/2+h_{L_y}(v/2+w).
\]

Iterate and use continuity of the support function to get \(h_{L_y}(v+w)=h_{L_y}(v)+h_{L_y}(w)\). Support functions determine compact convex sets, so

\[
L_y=P_{H^\perp\cap u^\perp}L_y+P_{\mathbb R u}L_y,
\qquad y\in\operatorname{int}_H P_HK . \tag{5}
\]

Thus whenever two points of \(K\) have the same \(H\)-coordinate in the interior of the base, one can take the horizontal coordinates from the first and the vertical coordinate from the second.

Let \(U\) be the direction space of the affine hull of \(K\) and \(d=\dim U\). Suppose \(d\ge m\). If \(u\) is neither in \(U\) nor perpendicular to \(U\), choose \(b\in U\) with \(\langle b,u\rangle\ne0\). The projection \(P_{u^\perp}|_U\) is injective, so there is an \((m-1)\)-plane \(H\subset (P_{u^\perp}U)\cap b^\perp\). Because \(H\subset P_{u^\perp}U\), one has \(P_HU=H\): for \(h\in H\), write \(h=P_{u^\perp}z\) with \(z\in U\); then \(P_Hz=h\). For \(x_0\in\operatorname{ri} K\), a small relative ball about \(x_0\) in the affine hull is contained in \(K\). Its image under the surjective restriction \(P_H|_U\) shows that \(P_Hx_0\) is an interior point of \(P_HK\) in \(H\). The points \(x_0\pm\epsilon b\) belong to the same fiber for small positive \(\epsilon\). Their \(u\)-coordinates are distinct, so (5) gives a nonzero segment in this fiber parallel to \(u\), contradicting \(u\notin U\). It follows that each coordinate axis is either contained in \(U\) or perpendicular to \(U\). Thus \(U\) is a coordinate \(d\)-plane.

When \(d=m\), all sets with this affine-hull direction give equality: their projections perpendicular to the \(m\) axes in \(U\) have zero \(m\)-volume, while all other projections preserve \(V_m(K)\).

When \(d>m\), fix \(u\in U\) a coordinate vector and \(x,z\in\operatorname{ri} K\). We can choose an \((m-1)\)-plane \(H\subset (P_{u^\perp}U)\cap(x-z)^\perp\) because this intersection has dimension at least \(d-2\ge m-1\). As above \(P_HU=H\), so the common projection \(P_Hx=P_Hz\) is in the interior of the base. By (5), replacing the \(u\)-coordinate of \(x\) by that of \(z\) gives another point of \(K\). The relative interior is dense in \(K\). By closure this replacement holds for every pair \(x,z\in K\). Each coordinate image of \(K\) is a compact interval, and replacing coordinates successively shows that their Cartesian product lies in \(K\). The opposite inclusion is immediate. Coordinates perpendicular to \(U\) are constant. Hence \(K\) is a coordinate box.

Conversely, the intrinsic volumes of a box are the elementary symmetric polynomials in its side lengths (also when some lengths vanish). In the coordinate projection sum each degree-\(m\) monomial occurs \(n-m\) times, proving equality for boxes. Finally, all intrinsic volumes in (1) vanish when \(d<m\). This proves the claimed classification. \(\square\)

## Consequences

Evenness and convexity in Lemma 2 imply that a projection cannot increase \(V_m\): use \(t=0\) as the midpoint of \(1\) and \(-1\). Set \(q_i=V_m(P_{e_i^\perp}K)\) and \(S=\sum_i q_i\). Theorem 1 gives

\[
q_j\le V_m(K)\le \frac{S}{n-m}. \tag{6}
\]

In particular Campi and Gronchi's equilibrium condition (22) holds for every nonempty compact convex set. No matching-box existence assertion is used here or below.

**Corollary 1.** The answer to Campi–Gardner–Gronchi's Problem 7.1 is affirmative. In fact for all \(1\le m<n\),

\[
\sum_{i=1}^n q_i^2\le\frac{S^2}{n-m}. \tag{7}
\]

The coefficient is sharp. Equality holds when \(\dim K<m\), or when \(\dim K=m\) and its affine hull is a translate of a coordinate \(m\)-plane.

**Proof.** By (6), each \(q_i\le S/(n-m)\). Therefore \(\sum_i q_i^2\le S\max_i q_i\le S^2/(n-m)\), which is at least as strong as Eq. (50) of the source, with coefficient \(1/\sqrt{n-m}\).

If \(S=0\), Theorem 1 gives \(V_m(K)=0\), equivalently \(\dim K<m\). If \(S>0\), equality forces each nonzero \(q_i\) to equal \(S/(n-m)\), so exactly \(m\) of the \(q_i\) vanish. A projection decreases affine dimension by at most one. Since \(\dim K\ge m\), a zero projection volume therefore forces \(\dim K=m\) and its deleted axis to lie in the affine-hull direction. The \(m\) zero axes span that direction, so it is a coordinate \(m\)-plane. Conversely, for an \(m\)-dimensional set in such a plane, the \(m\) corresponding projections have zero \(m\)-volume while the other \(n-m\) all preserve its positive \(m\)-volume. Such a set, for example the unit coordinate \(m\)-cube, gives equality and proves sharpness. \(\square\)

**Corollary 2.** For every \(m\le r\le n\),

\[
\sum_{|J|=r}V_m(P_JK)\ge\binom{n-m}{r-m}V_m(K),
\]

where \(P_J\) projects onto the coordinate span indexed by \(J\subseteq\{1,\ldots,n\}\). Boxes attain equality.

**Proof.** Put \(S_r=\sum_{|J|=r}V_m(P_JK)\). Apply (1) inside each coordinate \(r\)-plane (\(r>m\)) and sum. Each coordinate \((r-1)\)-plane is counted \(n-r+1\) times, so

\[
(n-r+1)S_{r-1}\ge (r-m)S_r .
\]

Iteration from \(S_n=V_m(K)\) gives the binomial coefficient. For boxes, each degree-\(m\) monomial in the side lengths is included in exactly \(\binom{n-m}{r-m}\) of the projections, so equality holds. This is the iteration suggested by Campi and Gronchi [Campi–Gronchi, 2011, p. 17 of the preprint](https://www3.diism.unisi.it/~campi/LWestimates3.PDF). \(\square\)

## Related work and scope

Shadow convexity is classical; Campi and Gronchi themselves use it in the proof of their Theorem 4.2. Here a rank-one linear compression permits differentiation at the identity, and homogeneity then gives the sharp sum. The coordinate-box equality assertion as stated in the 2013 follow-up [Campi–Gardner–Gronchi, 2013/2016, Eq. (5)](https://arxiv.org/pdf/1311.7076v2) needs qualification for the lower-dimensional compact convex sets in its domain; Theorem 1 gives the exact cases. Prior literature screening did not identify an earlier general solution. We make no absolute priority claim, and do not address Problems 7.2–7.5 of the 2013 preprint or its separate squared lower bound Eq. (6).

## Verification

The proofs of the retained results use Kubota's formula, ordinary differentiation and Fubini, and elementary convexity and linear algebra. A formalization attempt detected a false mathematical premise used only for the withdrawn matching-box consequence (see Revision history). No accepted Lean verification of this revised note is claimed.

## AI Usage

OpenAI Dot developed the original mathematical argument and checked the sources. The revision clarifies the equality proof and removes the invalid consequence.

## AI Reviewers

Separate AI reviewers checked the original arguments. The later formalization review detected the false matching-box consequence and checked that the main inequality and other retained conclusions do not use it. No human expert review is claimed.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/convex-geometry-and-geometric-probability/campi-gronchi-intrinsic-volume-loomis-whitney/note.pdf) incorrectly deduced from the equilibrium condition that every nonempty compact convex set admits a coordinate box with matching projection data, invoking [Campi–Gronchi, 2011, Theorems 4.1–4.2](https://www3.diism.unisi.it/~campi/LWestimates3.PDF). The following example disproves that consequence for lower-dimensional sets.

Take \(n=3,m=2\) and \(K=\{(s,t,t):0\le s,t\le1\}\). Its area is \(\sqrt2\); the projections onto \(e_1^\perp,e_2^\perp,e_3^\perp\) are a segment and two unit squares, respectively, so \(q=(0,1,1)\). This satisfies (6): \(1\le\sqrt2\le2\). A coordinate box with side lengths \(a,b,c\ge0\) has projection areas \((bc,ac,ab)\). The requirements \(ac=ab=1\) imply all three lengths are positive, contradicting \(bc=0\).

In the zero-projection case the proof of Theorem 4.1 in the 2011 author preprint (p. 12) assumes convergence of matching boxes for full-dimensional approximants. The example shows the problem: if the positive approximating projection areas converge to \((0,1,1)\), the matching side length \(a=\sqrt{q_2q_3/q_1}\) diverges. Translation does not restore compactness. The claim of unconditional matching and the resulting comparison with the \(V_{m+1}\) of an alleged matching box have been removed. The main inequality, equilibrium condition, all stated equality cases, and both corollaries are unchanged and independent of that existence assertion.

## References

1. Florian Besau, Steven Hoehner and Gil Kur. *Intrinsic and dual volume deviations of convex bodies and polytopes.* International Mathematics Research Notices 2021(22):17456–17513, 2021. [DOI:10.1093/imrn/rnz277](https://doi.org/10.1093/imrn/rnz277) · [arXiv:1905.08862v2](https://arxiv.org/abs/1905.08862v2).
2. Stefano Campi, Richard J. Gardner and Paolo Gronchi. *Reverse and dual Loomis–Whitney-type inequalities.* Transactions of the American Mathematical Society 368:5093–5124, 2016. [DOI:10.1090/tran/6668](https://doi.org/10.1090/tran/6668) · [arXiv:1311.7076v2](https://arxiv.org/abs/1311.7076v2).
3. Stefano Campi and Paolo Gronchi. *Estimates of Loomis–Whitney type for intrinsic volumes.* Advances in Applied Mathematics 47(3):545–561, 2011. [DOI:10.1016/j.aam.2011.01.001](https://doi.org/10.1016/j.aam.2011.01.001) · [Author preprint](https://www3.diism.unisi.it/~campi/LWestimates3.PDF).
4. Matthieu Fradelizi, Auttawich Manui, Mark Meyer and Cheikh Saliou Ndiaye. *\(L_p\)-Rogers–Shephard type inequalities for \(L_p\)-zonoids and symmetric bodies.* 2026. [arXiv:2607.03582v1](https://arxiv.org/abs/2607.03582v1).
5. Rolf Schneider. *Convex Bodies: The Brunn–Minkowski Theory.* Encyclopedia of Mathematics and its Applications 151, Cambridge University Press, second expanded edition, 2014. [DOI:10.1017/CBO9781139003858](https://doi.org/10.1017/CBO9781139003858).
6. G. C. Shephard. *Shadow systems of convex sets.* Israel Journal of Mathematics 2:229–236, 1964. [DOI:10.1007/BF02759738](https://doi.org/10.1007/BF02759738).
