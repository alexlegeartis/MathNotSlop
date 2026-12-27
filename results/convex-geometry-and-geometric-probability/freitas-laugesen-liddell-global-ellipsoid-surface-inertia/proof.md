::: slopquestion
Among all ellipsoids, is the sphere a global minimizer of $J/A^2$, where $A$ is surface area and $J$ is the second moment of uniform surface mass about its centroid?
:::

::: theorem
**Theorem 1**. *For every nondegenerate ellipsoid with surface $\Sigma$, surface centroid $c_\Sigma$ and area $A$, one has $$J=\int_\Sigma|x-c_\Sigma|^2\,dS(x)\ge\frac{A^2}{4\pi},$$ with equality if and only if the ellipsoid is a sphere.*
:::

# Spherical average

By translation and orthogonal coordinates write the ellipsoid as $S^{1/2}$ applied to the unit ball, where $S=\operatorname{diag}(a,b,c)$ has positive squared semiaxes. Its centroid is zero by symmetry. Let $T=a+b+c$, $D=abc$, $X=DS^{-1}$ and $g(u)=\sqrt{u^TXu}$ for $u$ on the unit sphere; set $M=\mathbb E g$ and $N=\mathbb E(1/g)$, with uniform probability measure. The area element of $S^{1/2}u$ is $4\pi g(u)d\sigma(u)$ by the cofactor Jacobian, so $A=4\pi M$ and $J/(4\pi)=\mathbb E[(u^TSu)g(u)]$. Because the scalar projection of a uniform sphere point is uniform on $[-1,1]$, $g(u)=2\mathbb E_v|u^TX^{1/2}v|$. For $w\ne0$ and $e=w/|w|$, the longitudinal weighted moment is $\mathbb E|u\cdot e|^3=1/4$ and each transverse one is $1/8$ by symmetry. Mixed moments vanish. Thus $$\mathbb E_u[(u^TSu)|u\cdot w|]=\frac{|w|}{8}(T+e^TSe).$$ Take $w=X^{1/2}v$. Then $|w|=g(v)$ and $w^TSw=D$, giving $$\frac{J}{4\pi}=\frac{TM+DN}{4}.$$ The desired inequality is equivalent to $4M^2\le TM+DN$.

# Scalar estimate

For $q>0$ put $G_q(z)=\sqrt{q+(1-q)z^2}$, $m(q)=\int_0^1G_q(z)\,dz$ and $n(q)=\int_0^1G_q(z)^{-1}\,dz$. Integration of $(zG_q)'=2G_q-q/G_q$ yields $2m=1+qn$. Cauchy--Schwarz followed by the substitution $w=z/G_q(z)$ gives $$qn^2\le\int_0^1\frac q{G_q(z)^2}\,dz
=\int_0^1\frac{\sqrt q}{\sqrt{1-(1-q)w^2}}\,dw\le m.$$ The final integrand comparison follows from $$(q+(1-q)w^2)(1-(1-q)w^2)-q=(1-q)^2w^2(1-w^2)\ge0.$$ It is strict unless $q=1$. Consequently $$(2+q)m+qn-4m^2=q(m-qn^2)\ge0,$$ with the same strictness.

# All axis ratios

Scale and reorder so $a\ge b\ge c=t>0$ and $ab=1$. Put $s=(a+b)/2\ge1$. Then $t\le b\le1$, $T=2s+t$, $D=t$, and $q_0=ts\le(1+b^2)/2\le1$. With $z=u_3$ uniform on $[-1,1]$ and independent uniform azimuth $\phi$, $$g(u)^2=z^2+t(b\cos^2\phi+a\sin^2\phi)(1-z^2).$$ Since $m(q)$ is concave and $n(q)$ convex, Jensen gives $1/2\le M\le m(q_0)=m\le1$ and $N\ge n(q_0)=n$. The lower bound uses $g(u)\ge |z|$. It suffices to show $4M^2-TM\le tn$. The convex quadratic $4x^2-Tx$ attains its maximum on $[1/2,m]$ at an endpoint. At $1/2$ it equals $1-s-t/2<0<tn$. At $m$, using $q_0=ts$, $$Tm+tn-4m^2=[(2+q_0)m+q_0n-4m^2]+(s-1)[(2-t)m-tn].$$ The first term is nonnegative by the scalar estimate. The second is nonnegative because $tn=(2m-1)/s\le 2m-1$ and $(2-t)m-tn\ge1-tm\ge0$. If the ellipsoid is not a sphere, $q_0<1$ (equality forces $a=b=t=1$); hence both endpoint inequalities are strict. For the sphere equality follows directly.

# Scope

Theorem 6 of [@fll] established only local minimality. The result above extends it globally within ellipsoids. It concerns surface, rather than solid-volume, inertia. The authors already exhibited nonspherical convex bodies of smaller ratio, so it does not claim global minimality among arbitrary convex surfaces.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the double-sphere average identity, sharp scalar comparison and azimuthal reduction. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked the exact source conjecture, cofactor Jacobian, spherical moments, scalar substitution and strict endpoint argument.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
