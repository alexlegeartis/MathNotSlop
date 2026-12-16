# A Crease-Free Pita Form (Demaine–Price, 2009)

Alexey Kravatskiy · 16 December 2026  
Part of [SLOP](https://mathnotslop.github.io/): Solving Small and Large Open Problems  
Posted by Alexey Kravatskiy · Assisted by OpenAI Dot

This answers the exact existence question in [Demaine–Price, arXiv v2 §5 (7 May 2009)](https://arxiv.org/pdf/0711.2605v2#page=7), then [DCG 43 (2010), p. 185](https://doi.org/10.1007/s00454-009-9218-7), also explicitly listed in the [GFALOP addendum to Problem 23.1](https://gfalop.org/closed.open). The 2007 v1 established the at-most-one result but did not explicitly pose this follow-up. The result does not identify the TOPP #62 volume maximizer. Standard geometry of convex hulls and polar cone developments is used; no claim of a computer-assisted check.

**Theorem.** There is a strictly convex planar sheet with smooth (\(C^\infty\)) boundary whose perimeter-halving fold has positive volume and is \(C^\infty\) at every point of its flat component. In particular, the chord joining the endpoints of the seam is not a crease.

## 1. The lifted planar curve and its convex hull

Use \(J(x,y)=(-y,x)\) and put \(E(s)=e^{-1/s}\) for \(s>0\), \(E(s)=0\) otherwise. On \([0,1]\) put
\[
 \phi(s)=\pi\,\frac{E(s)}{E(s)+E(1-s)},
\]
and extend to \([1,2]\) by \(\phi(s+1)=\phi(s)+\pi\). This is smooth, strictly increasing from 0 to \(2\pi\), with positive derivative away from \(0,1,2\) and flat derivative jets there. It satisfies \(\phi(2-s)=2\pi-\phi(s)\). Put
\[
 u(s)=(-\sin\phi(s),\cos\phi(s)),\qquad
 b(s)=\int_0^s u(v)\,dv .
\]
The relation \(u(s+1)=-u(s)\) implies \(b(2)=b(0)=0\). It is a unit-speed, smooth, strictly convex simple closed planar curve. In fact at each \(s\), the signed height of \(b(t)-b(s)\) in direction \(Ju(s)\), as \(t\) runs one period forward, first strictly increases from zero and then strictly decreases to zero: its derivative is \(\sin(\phi(t)-\phi(s))\). Thus every tangent is strictly supporting and touches only at the given point; also this proves injectivity before closure. Reflection \(R(x,y)=(x,-y)\) gives \(b(2-s)=R b(s)\).

For \(a>0\), lift to the spatial arc \(\gamma(s)=(b(s),as)\), \(0\le s\le 2\). It has constant speed \(w=\sqrt{1+a^2}\). Let \(P=\gamma(0)=0\), \(Q=\gamma(2)=(0,0,2a)\), and \(K_a=\operatorname{conv}\gamma\). This is full-dimensional: a plane containing \(P,Q\) is vertical, and cannot contain the strictly convex planar projection. Set
\[
 A(s)=s-b(s)\cdot u(s),\qquad B(s)=\det(b(s),u(s)).
\]
For \(0<s<2\), \(A>0\) since \(b(s)\cdot u(s)=\int_0^s u(v)\cdot u(s)\,dv<s\), and \(B>0\) by the strict supporting tangent at \(b(s)\) applied to \(b(0)\). The vector
\[
 \gamma(s)\times\gamma'(s)=\bigl(a J(su(s)-b(s)), B(s)\bigr)
 \tag{1}
\]
is nonzero.

The surface of \(K_a\) is exactly the union of the lower ruled fan from \(P\) to \(\gamma\) and the upper ruled fan from \(Q\) to \(\gamma\). To prove it, any linear functional along \(\gamma\) has derivative \(v\cdot u(s)+a c\), with \(v\in\mathbb R^2,c\in\mathbb R\). The tangent turns once strictly monotonically; hence a nonzero functional has at most one strict interior local maximum (when \(v=0\), the functional is strictly monotone). An isolated zero derivative with no change of sign is not a maximum. At a given \(s\in(0,2)\), use as normal \(n=-\gamma(s)\times\gamma'(s)\). The functional vanishes at \(P\) and at \(\gamma(s)\); its derivative vanishes at \(s\), and its derivative as a function of the tangent-angle variable has derivative \(-aA(s)<0\) there. It is therefore at its sole interior local maximum. Since \(n_z=-B(s)<0\), its value at \(Q\) is strictly smaller. Thus \([P,\gamma(s)]\) is a full supporting segment. The half-turn \((x,y,z)\mapsto(x,-y,2a-z)\) gives the other fan.

Conversely if \(c<0\), the only possible maximizers are \(P\) and an interior local maximum, since \(Q\) has lower value than \(P\); if \(c>0\), the possible maximizers are \(Q\) and an interior local maximum. If \(c=0\) the smooth strictly convex projection has a single supporting point, giving either a seam singleton or the chord \([P,Q]\) over \(b(0)\). Every supporting face is the convex hull of maximizing points of the arc, so these are all possibilities. The two fan interiors are disjoint: a supporting functional at a relative interior point of a lower generator has \(c<0\), so cannot contain \(Q\) and any upper generator. Distinct relative interior generators on one fan cannot meet: the azimuth of \(b(s)\) is strictly increasing, because \(B>0\).

## 2. The only candidate interior crease is smooth

Away from the seam, poles and shared chord, both fans are smooth regular surfaces by (1) and its reflected version. At any point in the relative interior of the chord, a support plane contains \(P,Q\), so its normal is horizontal and is uniquely the outward normal to the planar projection at \(b(0)\). In fact the two surfaces fit smoothly to all orders there.

For the lower fan near a chord point with \(0<z<2a\), write
\[
 (x,y,z)=\lambda\,(b_x(s),b_y(s),as),\quad s\text{ near }2,\quad
 y=z\,b_y(s)/(as).
\]
The derivative in \(s\) of this last expression at 2 is \(z/(2a)\ne0\), since \(b_y(2)=0,b_y'(2)=1\). Thus the fan extends as a smooth graph \(x=f_-(y,z)\) up to \(y=0\), by the inverse function theorem. Every derivative of \(b_x\) vanishes at \(2\), including the value, so all jets of \(f_-\) vanish on \(y=0\). The upper fan near \(s=0\) satisfies the reflected statement \(x=f_+(y,z)\), with all jets zero on \(y=0\). Locally the two fans lie on opposite sides in \(y\). There is no other sheet nearby: a point of the chord can only have the given representations at \(s=2\) on the lower fan and \(s=0\) on the upper one, and their compact parameterizations exclude extra branches. The matching jets give a \(C^\infty\) graph across the chord, not merely a surface with continuous tangent plane.

## 3. Flat developments and the pitch equation

Put \(r=\gamma(s)\), \(\rho=|r|\) and \(\ell=r/\rho\) for \(s>0\). On the lower fan the radial coordinate \(v=\lambda\rho(s)\) gives metric \(dv^2+v^2|\ell'(s)|^2ds^2\). Hence its development is given by the planar polar coordinates
\[
 v\in[0,\rho(s)],\qquad
 \theta(s)=\int_0^s \frac{|r(t)\times r'(t)|}{|r(t)|^2}\,dt .
\]
Write \(\Theta(a)=\theta(2)\). The integral is finite and depends continuously on \(a>0\). For example on compact \(a\)-intervals bounded away from zero, \(|r|^2\ge a^2 s^2\) and \(|r\times r'|\le a|s u-b|+B=O((1+a)s^2)\) as \(s\downarrow0\), since \(u'\) is bounded. Also \(\Theta(a)\to0\) as \(a\to\infty\) by these same bounds (globally on \(0<s\le2\)). As \(a\downarrow0\), \(\liminf\Theta(a)\ge\pi\). Indeed on any compact subinterval of \((0,2)\) the spherical directions converge uniformly to \((b/|b|,0)\). This horizontal arc turns monotonically through angular variation tending to \(\pi\) as the compact subinterval approaches the full interval, since the two limiting vectors at the planar start/end are \(u(0)\) and \(-u(0)\) and all \(b(s)\) are in the same open half-plane \(b_x<0\). The length lower bound follows by fixed finite subdivisions.

At \(P\) the angular span of the lower development is \(\Theta(a)\): its seam copy leaves the origin in the direction \(\theta=0\), since \(\rho(s)/s\to w\) and \(\theta(s)\to0\), and its chord is the radius \(\theta=\Theta\). The angle of that same developed region at \(Q\) is \(\beta(a)=\arctan(1/a)\), the angle between \(-\gamma'(2)\) and \(P-Q\). Reflection interchanges the two angles for the upper development. Take \(a\) by the intermediate value theorem with
\[
 \Theta(a)+\beta(a)=\pi .
 \tag{2}
\]
The sum tends to zero as \(a\to\infty\) and has liminf at least \(3\pi/2\) as \(a\downarrow0\). In particular \(0<\Theta(a)<\pi\) at this choice. Each polar development is one-to-one off its collapsed apex: \(\theta'(s)>0\) by (1), its angular range has width less than \(\pi\), and the development lies to one side of its straight chord.

For the seam, differentiate at constant speed \(w\). Its curvature vector is \(r''/w^2=(\kappa Ju,0)/w^2\) with \(\kappa=\phi'\ge0\). The inward tangent normal along the lower cap is the normalized component of \(-r\) perpendicular to \(r'\). Consequently its developed curvature measured toward the interior is
\[
 k_-(s)=\frac{\kappa(s)B(s)}{w\,|r(s)\times r'(s)|}
       =\frac{\kappa(s)}{w\sqrt{1+a^2+a^2(A(s)/B(s))^2}}\ \ge0 .
 \tag{3}
\]
The formula for the upper cap is the reflection \(k_+(s)=k_-(2-s)\). Each developed cap boundary is a simple curve consisting of a straight chord and a convexly turning seam, with both endpoint angles less than \(\pi\). It bounds a convex region, by the monotone tangent criterion for a simple closed planar curve. Glue the two developed caps on opposite sides of their common straight chord. Their interiors are disjoint, the union is a disk, and its boundary has nonnegative curvature and both corner angles exactly \(\pi\) by (2). It is therefore also convex. Apart from the two endpoints and \(s=1\) on each copy, (3) gives strictly positive curvature.

## 4. The planar sheet is \(C^\infty\), including at its two poles

At \(s=2\) the cross-product norm in (3) tends to \(2a>0\), so \(k_-\) is smooth and flat to all orders there from the flat jets of \(\kappa=\phi'\). At \(s=0\) both \(A,B\) vanish to high order, requiring a check of their ratio. In terms of \(\Delta(s,t)=\phi(s)-\phi(t)\) we have
\[
 A(s)=\int_0^s(1-\cos\Delta(s,t))\,dt,\qquad
 B(s)=\int_0^s\sin\Delta(s,t)\,dt .
\]
Near zero \(\phi(s)=e^{-1/s}\psi(s)\) with \(\psi\) smooth and \(\psi(0)>0\). For all \(0\le t\le s\), \(|\Delta(s,t)|\le C e^{-1/s}\); derivatives of \(\phi(s)\) are \(O(s^{-N}e^{-1/s})\) for some \(N\) at each order. On \(0\le t\le s/2\), \(\phi(t)\le\phi(s/2)=O(e^{-2/s})\), so \(B(s)\ge c\,s e^{-1/s}\) at small positive \(s\). Differentiation under the integrals and at the upper endpoint gives, for every \(j\), some \(N_j\) with
\[
 |A^{(j)}(s)|\le C_j s^{-N_j}e^{-2/s},\qquad
 |B^{(j)}(s)|\le C_j s^{-N_j}e^{-1/s}.
\]
For the integral terms, use that \(1-\cos z\) has a second-order zero at 0 and \(\sin z\) a first-order zero; each differentiated \(\Delta\) brings a factor \(O(s^{-N}e^{-1/s})\). For upper-end terms the mixed derivatives are evaluated at \(t=s\), where \(\Delta=0\) and each differentiated factor of \(\phi(t)\) obeys the same bound; the same minimum of two factors for \(A\), one for \(B\), persists. The quotient rule and the lower bound on \(B\) now give \((A/B)^{(j)}=O(s^{-N'_j}e^{-1/s})\) at every order. Thus \(A/B\) extends smoothly by zero and is flat at zero. Formula (3) proves that \(k_-\), and by reflection \(k_+\), has zero jets at both ends.

The seam copies are arclength-regular: their length parameter is \(w s\), preserved by development. They have a common tangent when joined at either pole by (2). Since their curvature jets at the joins are all zero, differentiating the unit tangent equation \(T'=k JT\) in arclength shows their full jets agree (all derivatives of \(T\) vanish at the join). This proves \(C^\infty\) smoothness at the poles as well. Curvature is positive except at finitely many isolated points, so the sheet is strictly convex.

Its two boundary chains cut by the poles have equal length \(2w\); each is the developed copy of the *same* spatial arc with the same arclength from \(P\). Gluing the boundary by perimeter halving therefore gives the intrinsic metric of \(\partial K_a\), directly from the two cone isometries; no choice of alternative spatial realization is needed. The open surface off the seam is isometric to the sheet interior, and the seam has no intrinsically flat neighborhood: on any open segment the two boundary copies both turn toward their own domains, with strictly positive curvature at some point. If this segment had a Euclidean neighborhood across the join, its two planar developments would place these turns toward opposite sides of the same plane curve, which is impossible. At the poles the cone angle is \(\pi\). Thus the constructed surface is precisely a convex smooth seam form with one flat component in Demaine–Price's sense. The flat component is \(C^\infty\) by Sections 1–2, so there is no crease there.

## Provenance and limitation

Demaine–Price's [first arXiv version](https://arxiv.org/pdf/0711.2605v1#page=7) had examples with a crease; [v2](https://arxiv.org/pdf/0711.2605v2#page=7) explicitly asks for a construction without one, as does the authors' [current GFALOP addendum](https://gfalop.org/closed.open). The related constructions below use different hypotheses. We make no priority claim. This is not an upper or lower record for TOPP #62, nor a claim of global regularity for other folds.

A nearby precedent is [Hellmuth Stachel, *On the Computation of Foldings*, FME Transactions 45 (2017), 268–275, §3](https://doi.org/10.5937/fmet1702268S), following his 2016 conference account. He treats a helix-like convex hull obtained by seaming a stadium: the source joins two straight segments to two semicircles, so its boundary is only \(C^1\), and his two cones are joined by a third developable patch whose cylindrical model is explicitly approximate. This deserves credit as a related candidate but does not give an exact \(C^\infty\)-source construction. [Egerváry's 1950 circular helix](https://publi.math.unideb.hu/paper/2506/download/10_5486_PMD_1950_1_2-4_01.pdf) is an earlier convex-hull precedent for fixed seam length, not a smooth source net. The flat turn at the projection start and the exact pitch tuning are what enable both smoothness requirements here.


## AI usage and review

OpenAI Dot with GPT-6.3 Astra (Max) developed the construction and proof. An independent review checked the support-plane classification, cone development, pitch equation, and matching flat jets. The figure uses numerical quadrature only for illustration; it is not part of the proof.

