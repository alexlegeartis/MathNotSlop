# The question

When the endpoints of a chord of fixed length travel around a convex plane curve, is there a regular convex curve to which every moving chord is tangent? Proppe, Stancu and Stern (Proppe, Stancu, and Stern 2022, 1) give a positive answer for $C^2$ curves of positive curvature and sufficiently short chords. They write:

> The case of a general convex curve $C$ remains an open problem.

There are two natural constructions: the convex core $K_L$, the intersection of the inward closed chord halfplanes (Proppe, Stancu, and Stern 2017, sec. 4.1), and the classical differential envelope, obtained by intersecting the line equation with its parameter derivative (Proppe, Stancu, and Stern 2022, sec. 3.1). We examine both.



**Theorem 1**. *Let $C$ be a regular analytic strictly convex closed plane curve. If its curvature vanishes anywhere, then for every sufficiently small $L>0$ some traveling length-$L$ chord line misses $K_L$. The boundary of $K_L$ has a corner, and the differential envelope has a cusp that precludes reparametrization as an embedded $C^1$-regular curve. Together with (Proppe, Stancu, and Stern 2022, Theorem 3.2), this characterizes the strictly convex analytic curves with a regular convex envelope for every sufficiently short chord: precisely those of positive curvature.*



# A chord that misses the core

Parametrize $C$ counterclockwise by arclength $\gamma(s)$. For short forward arcs $u-s>0$, the unit chord vector $e=(\gamma(u)-\gamma(s))/|\gamma(u)-\gamma(s)|$ approaches both endpoint unit tangents uniformly, by uniform continuity of $\gamma'$. Thus $\partial_u|\gamma(u)-\gamma(s)|=e\cdot\gamma'(u)>1/2$ throughout a uniform short arc. For each sufficiently small $L$ this gives a unique short forward $u(s)$ with chord length $L$, and $$u'(s)=\frac{e\cdot\gamma'(s)}{e\cdot\gamma'(u)}>0 .$$ This is good chord travel: $u$ increases by one perimeter when $s$ does. Both endpoints are strictly inside the other’s supporting tangent halfplane; hence $\det(e,\gamma'(s))<0<\det(e,\gamma'(u))$. The chord angle has positive derivative $\det(e,\gamma'(u)u'-\gamma'(s))/L$. Its winding number is one since the chord direction is uniformly close to the positively oriented tangent. Its clockwise unit normal $n$ therefore takes each direction once. With the origin in the interior, the offsets $H=n\cdot\gamma(s)$ are uniformly bounded below by some $r>0$ at short lengths, since the true supporting tangent lines have this property. Thus $K_L=\bigcap_s\{z:n\cdot z\le H\}$ contains a disk and is bounded. At every boundary point some constraint is active, by compactness.

Now choose different local coordinates at a flat point, with $C$ the graph of $f(x)=a x^p+o(|x|^p)$ and interior above. Here $a>0$ and $p\ge4$ is even: strict convexity, analyticity and zero curvature give exactly this first nonzero Taylor term. For half-length $h=L/2$ and a fixed real $t$ set $$m=a h^{p-1}t,\qquad d=(1+m^2)^{-1/2}.$$ The two abscissae of the local chord of slope $m$ have the form $h(s_h-d),h(s_h+d)$, where $$\frac{f(h(s_h+d))-f(h(s_h-d))}{a h^p}=2td.$$ On bounded intervals of the center variable the left side converges uniformly to $G(s)=(s+1)^p-(s-1)^p$. Both the prelimit difference and $G$ are strictly increasing by strict convexity. Since $G$ is onto, bracketing its solution $G(s(t))=2t$ proves existence of local centers and $s_h\to s(t)$. These local chords are the short forward chords, oriented left to right.

Denoting their intercepts by $b_h(m)$, we obtain $$\frac{b_h(a h^{p-1}t)}{a h^p}\ \longrightarrow\
 B(t)=\frac{(s(t)+1)^p+(s(t)-1)^p}{2}-t\,s(t).$$ Here $s$ is odd, $B$ is even and $s'(0)=1/p$. The averaged power has first derivative zero and second derivative $p(p-1)$ at the origin. Consequently $$B''(0)=\frac{p-1}{p}-\frac2p=\frac{p-3}{p}>0 .$$ Fix a small $t>0$ such that $B(t)>B(0)$. For every sufficiently small $h$ it follows that $$\tfrac12\bigl(b_h(m)+b_h(-m)\bigr)>b_h(0).$$ Each $z=(x,y)\in K_L$ satisfies $y\ge mx+b_h(m)$ and $y\ge -mx+b_h(-m)$. Their average puts all of $K_L$ strictly above the horizontal chord. At a lowest point of $K_L$ there is a horizontal supporting line, but the only chord with downward normal was just shown to miss the core. A chord with a different normal must be active. This gives two distinct supporting directions at the same point, hence a corner. In particular there can be no regular convex body supported by every moving chord in the specified orientation: its support function would prescribe exactly the defining halfplanes of $K_L$.

This argument through the corner only needs a $C^1$-regular strictly convex curve with a flat point of the displayed finite type. For example $x^4+y^4=1$ has $p=4$ on each axis. Reflection gives a bottommost point of $K_L$ on the vertical symmetry axis. Its quarter-turn images give four distinct corners, as the origin lies in the interior.

# A cusp on the differential envelope

Return to an interior origin. By the strict rotation proved above and analyticity, the exterior normal angle $\phi$ gives an analytic circular coordinate. Write $n=(\cos\phi,\sin\phi)$, $v=n'$. Solving $n\cdot E=H$, $v\cdot E=H'$ gives $$E=H n+H'v,\qquad E'=\rho v,\qquad \rho=H+H'' .$$ Near the bottom chord, $\phi=-\pi/2+\arctan m$. In local coordinates $H=-b_h(m)/\sqrt{1+m^2}$; changing origin adds only a first harmonic, which leaves $\rho$ unchanged. Thus $\rho=-(1+m^2)^{3/2}b_h''(m)$. The strict intercept inequality implies $b_h''>0$ somewhere, as otherwise $b_h$ would be concave on $[-m,m]$. Hence $\rho$ is negative somewhere. But its integral over the full turn equals that of $H$, which is positive.

The analytic function $\rho$ has an isolated sign-changing zero at some $\phi_0$. On either side of $\phi_0$ the two arcs of $E$ lie on the same side of $E(\phi_0)$ in projection onto $v(\phi_0)$, since that coordinate has derivative $\rho(\phi)\cos(\phi-\phi_0)$ and changes monotonicity at $\phi_0$. Each arc covers a common one-sided interval of projected coordinates. If both belonged locally to a regular embedded $C^1$ curve, its tangent at $E(\phi_0)$ would be parallel to $v(\phi_0)$ by limiting tangents; the curve would be a graph over that coordinate. The two points at each common projected coordinate would have to coincide and have the same tangent line. Their respective lines are parallel to $v(\phi_-)$ and $v(\phi_+)$ with $\phi_-<\phi_0<\phi_+$ arbitrarily close, which is impossible. This is a geometric cusp obstruction, not just a zero speed for one parametrization.

# Related work and scope

A chord on the scale of a square or a smooth rounding can already give a nonsmooth envelope (Proppe, Stancu, and Stern 2017, Remark 4.2), (Proppe, Stancu, and Stern 2022, Remark 3.1). Rochera (Rochera 2024) computes regularity thresholds for envelopes of prescribed polygon sides on special families of curves. Our counterexample fixes one analytic strictly convex curve and works for *every sufficiently short* length. Polygonal hypotheses and loci of fixed dividing points on the chord are different. The area formula of Holditch is unaffected: the later approximation argument (Proppe, Stancu, and Stern 2025) avoids assumptions on the envelope. We do not classify nonsmooth curves.

# AI Usage

OpenAI Dot developed the flat-point scaling, the inactive-chord argument, and the distinction between corners of the convex core and cusps of the differential envelope.

# AI Reviewers

An independent OpenAI Dot review checked short-chord travel and strict angle rotation, the finite-type scaling, the inactive line and corner, and the change of sign giving a cusp. It also checked the scope of the published positive-curvature theorem. No human or proof-assistant verification is claimed.





Proppe, Harald, Alina Stancu, and Ronald J. Stern. 2017. “On Holditch’s Theorem and Holditch Curves.” *Journal of Convex Analysis* 24 (1): 239–59. <https://doi.org/10.68381/jca24017>.





———. 2022. “Holditch’s Envelope.” *Communications in Optimization Theory*, Article 13. <https://doi.org/10.23952/cot.2022.13>.





———. 2025. “Approximation Approach to Holditch’s Theorem.” *Journal of Convex Analysis* 32 (3): 723–30. <https://doi.org/10.68381/jca32035>.





Rochera, David. 2024. “Curves That Allow the Motion of a Regular Polygon.” *Aequationes Mathematicae*. <https://doi.org/10.1007/s00010-024-01054-4>.




