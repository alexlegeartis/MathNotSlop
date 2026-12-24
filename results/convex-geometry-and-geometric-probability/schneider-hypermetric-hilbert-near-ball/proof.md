# The conjecture

[Schneider (2005/2006), Section 8, p. 28](https://home.mathematik.uni-freiburg.de/rschnei/Wuhan.pdf#page=28) asks:

> “Are the only hypermetric Hilbert geometries of dimension $n>2$ the hyperbolic geometries?”

Equivalently, he asks whether a convex body $K$ in dimension $d>2$ is an ellipsoid if each $(K-x)^\circ-(K-x)^\circ$, $x\in\operatorname{int}K$, is a zonoid. He reasserts the equivalent rigidity conjecture for positive Crofton measures of Hilbert length in 2010.

<div class="theorem">

For every fixed $d\ge3$ and all sufficiently small nonzero $\varepsilon$, the convex body with support function $$h_\varepsilon(u)=1+\varepsilon u_1^4,\qquad u\in S^{d-1},$$ is nonellipsoidal and its Hilbert metric has a strictly positive Crofton density on all hyperplanes meeting its interior. In particular its Hilbert geometry is hypermetric.

</div>

For small $|\varepsilon|$ the spherical support Hessian $\nabla^2 h_\varepsilon+h_\varepsilon I$ is positive definite, giving a smooth positively curved body. An ellipsoid with the coordinate sign symmetries of $h_\varepsilon$ must have diagonal quadratic $h^2$, which along the $(e_1,e_2)$ great circle is affine in $u_1^2$. The square $(1+\varepsilon u_1^4)^2$ is not. It remains to prove positivity.

# Localization of inverse cosine transform

Write $Cg(v)=\int_{S^{d-1}} |\langle u,v\rangle|g(u)\,d\sigma(u)$ with unnormalized surface measure. On smooth even functions this is an isomorphism of the smooth function space, by the classical spherical-harmonic cosine-transform eigenvalues.

<div class="lemma">

Suppose smooth even functions $F_j$ converge uniformly on the sphere and in $C^\infty$ on a fixed open belt about the equator perpendicular to $u$, to a smooth even $F$. Then $(C^{-1}F_j)(u)\to(C^{-1}F)(u)$. The estimate uses finitely many belt derivatives and the full-sphere uniform norm, with constants invariant under rotations.

</div>

<div class="proof">

*Proof.* The distributional identity $(\Delta+d-1)|\langle v,w\rangle|=2\delta_{w^\perp}(v)$ follows from the jump in the equatorial normal derivative. Thus for $g=C^{-1}F$, $f=(\Delta+d-1)F/2=Rg$, where $R$ is the equatorial Funk integral. Average about the axis $u$; write the even zonal profiles of $F,f,g$ as $A(t),B(t),G(t)$ for $t=\langle v,u\rangle$. We have $$B=(L+d-1)A/2,\qquad
 L=(1-t^2)\partial_t^2-(d-1)t\partial_t.$$ The desired value is $G(1)$. For the Funk integral at latitude $t$, substitute $s=1-t^2$ and $y=sz^2$ in the standard spherical coordinate density $(1-z^2)^{(d-4)/2}$. With $\alpha=(d-2)/2$ this gives $$Q(s):=\frac{s^{(d-3)/2}B(\sqrt{1-s})}{|S^{d-3}|}
 =\int_0^s \frac{G(\sqrt y)}{\sqrt y}(s-y)^{\alpha-1}\,dy.$$ For even $d=2m+2$ one obtains $G(1)=Q^{(m)}(1)/(m-1)!$. For odd $d=2m+3$ set $$J(s)=\int_0^s Q(z)(s-z)^{-1/2}\,dz.$$ Fubini and the beta integral give $J(s)=\mathrm{B}(\alpha,1/2)\int_0^s G(\sqrt y)y^{-1/2}(s-y)^m\,dy$, hence $G(1)=J^{(m+1)}(1)/(m!\mathrm{B}(\alpha,1/2))$.

Split the even profile using a smooth cutoff $\chi$ equal to one on a narrower belt and supported in the given open belt. The near-equator part $\chi F$ has full smooth convergence, which suffices by inverse-transform continuity. Equivalently, $Q$ and its derivatives then vanish near zero, and the formulas above bound $G(1)$ in terms of finitely many derivatives; evenness makes $B(\sqrt{1-s})$ smooth at $s=1$.

For the other part, $(1-\chi)F$, $B$ vanishes near $t=0$, so $Q$ vanishes near $s=1$. The even-dimensional formula gives zero. In odd dimensions differentiate the integral for $J$ at $s=1$ directly: up to a dimension-dependent constant the result is $$\int_0^1 (1-t^2)^{(d-3)/2}t^{-(d-1)}B(t)\,dt .$$ Let $w(t)=(1-t^2)^{(d-3)/2}$. The operator $L$ is self-adjoint for weight $w$ because $w L=\partial_t((1-t^2)w\partial_t)$. Insert a smooth cutoff in $t^{-(d-1)}$ near zero, where $A$ vanishes. Integrating by parts twice moves $L+d-1$ from $A$ to this smooth multiplier. Boundary terms at one vanish since $(1-t^2)w\to0$ and all zonal functions and derivatives there are bounded. The resulting integral is bounded by a fixed constant times $\|A\|_\infty\le\|F\|_\infty$. This bounds the far part by the uniform norm and proves the lemma. ◻

</div>

# Crofton density is constant on a hyperplane

Let $q_x(v)$ denote the gauge of $K-x$. The Hilbert Finsler norm in Schneider’s normalization is $$F_x(v)=q_x(v)+q_x(-v)=h_{(K-x)^\circ-(K-x)^\circ}(v).$$ We recall the local form of the Pogorelov–Schneider argument. For smooth positively curved $K$, let $g_x=C^{-1}F_x$. This is smooth in $x$ and $u$. If $N$ is the normal at $x+v/q_x(v)\in\partial K$, implicit differentiation gives $$\partial_{x_i}q_x=\frac{q_x^2N_i}{\langle N,v\rangle},
 \qquad \partial_{v_i}q_x=\frac{q_xN_i}{\langle N,v\rangle}.$$ Hence $\partial_{x_i}q_x=q_x\partial_{v_i}q_x$, and mixed derivatives satisfy Hamel’s symmetry $\partial_{x_i}\partial_{v_j}F_x=\partial_{x_j}\partial_{v_i}F_x$. The reversed gauge obeys the same symmetry. Differentiate the cosine formula and use injectivity of the hemispherical transform on continuous odd functions (Funk’s theorem, as in). It gives $$u_j\partial_{x_i} g_x(u)-u_i\partial_{x_j}g_x(u)=0.$$ Thus $\nabla_x g_x(u)$ is parallel to $u$. On the connected set $H\cap\operatorname{int}K$ for a hyperplane $H$ normal to $u$, the value is constant. Denote it by $g(u,t)$ for $t=x\cdot u$. Integrating the cosine formula along straight segments gives $$d_K(x,y)=\int_{S^{d-1}}\int_{\min(x\cdot u,y\cdot u)}^{\max(x\cdot u,y\cdot u)}g(u,t)\,dt\,d\sigma(u).$$ This is the Crofton representation of Hilbert distance. If $g>0$ on the space of interior-meeting hyperplanes, this is a positive combination of cut metrics. For a cut and integers $a_i$ with sum one, its hypermetric sum is $2m(1-m)\le0$, where $m$ is the integer sum of weights on one side. Hence the metric is hypermetric. Equivalently, every local polar difference is a zonoid by the positive cosine representation. The same density gives the length formula for rectifiable curves by one-dimensional coarea.

# Uniform boundary rescaling

Use the compact family $K_\varepsilon$ for $|\varepsilon|\le\varepsilon_0$, small enough for uniform positive curvature. For a support normal $u$ let $p$ be its contact point. Coordinates $(w,z)$ centered at $p$ have tangential $w\in u^\perp$ and outward normal $z$. In a uniform local neighborhood the boundary is $$z=b_{\varepsilon,u}(w)=-\tfrac12Q_{\varepsilon,u}[w,w]+O(|w|^3),$$ with interior below the graph, $Q$ positive definite, and all required bounds uniform over the compact parameter and orthonormal-frame family.

For a hyperplane at inward depth $\delta>0$ choose $x=p-\delta u$ on it. Translate to $x$ and apply the linear map $T_\delta$ multiplying tangential coordinates by $\delta^{-1/2}$ and normal coordinate by $\delta^{-1}$. On every bounded region the rescaled body $K'=T_\delta(K_\varepsilon-x)$ has boundary graph $$z=1+\delta^{-1}b_{\varepsilon,u}(\sqrt\delta\,w)
 \longrightarrow 1-\tfrac12Q_{\varepsilon,u}[w,w]$$ in $C^\infty$, uniformly in the parameters. This follows by Taylor expansion and the compact smooth graph neighborhoods; the opposite boundary recedes outside every fixed bounded region. The rescaled bodies all contain a common Euclidean ball around zero.

The limiting unbounded paraboloidal set is $P_Q=\{(w,z):z\le1-Q[w,w]/2\}$, whose gauge is $$q_Q(w,z)=\tfrac12\left(z+\sqrt{z^2+2Q[w,w]}\right).$$ It vanishes in the downward normal direction. The gauges of $K'$ converge uniformly on the sphere to $q_Q$. Indeed for every positive $\lambda>q_Q(v)$, $v/\lambda$ lies strictly inside the limiting set, and for $0<\lambda<q_Q(v)$ strictly outside. Local solid graph convergence gives the corresponding inclusions or exclusions for small $\delta$. All gauges have a common Lipschitz bound by the common inball. Taking subsequences in the compact parameter and frame family and then using a finite net proves uniformity even at the poles.

Moreover the gauge convergence is $C^\infty$ on any closed equatorial belt $|z|\le a<1$ on the unit sphere. There $w$ is bounded away from zero. The radial intersection parameter $\lambda$ of the paraboloid satisfies $$\lambda z=1-\tfrac12\lambda^2Q[w,w].$$ It is bounded above and below, and the derivative of the defining equation is $z+\lambda Q[w,w]=\sqrt{z^2+2Q[w,w]}$, uniformly bounded away from zero. The implicit function theorem applied to the rescaled smooth graphs gives uniform smooth convergence of the parameter and its inverse. Convexity identifies it as the actual ray endpoint. Applying the same to $-v$, $$q_{K'}(v)+q_{K'}(-v)\longrightarrow F_Q(w,z)=\sqrt{z^2+2Q[w,w]}$$ uniformly everywhere and smoothly on every fixed belt. The limit is a centered ellipsoid support function, with a strictly positive smooth cosine generating density. By compact positive definite $Q$ its density at $u$ has a common positive lower bound. The localization lemma therefore yields a common $\delta_0>0$ such that the generating density for the rescaled polar difference at $u$ is positive for $0<\delta<\delta_0$.

For clarity, the unscaled density has the same sign at $u$. The polar difference is transformed by $T_\delta^{-T}$. For an invertible linear map $S$, the generating measure of the transformed body is the pushforward of $\|S v\|g(v)\,d\sigma(v)$ under $v\mapsto Sv/\|Sv\|$, since each support integrand transforms this way. As $S=T_\delta^{-T}$ fixes the ray of $u$, the smooth angular Jacobian and weight are strictly positive there. By hyperplane constancy, positivity at the chosen $x$ proves positivity on every hyperplane of inward depth below $\delta_0$.

# The remaining hyperplanes

We can decrease $\delta_0$ to less than $1/2$. For sufficiently small $|\varepsilon|$, an interior-meeting hyperplane not covered by the preceding argument from either side satisfies $|t|\le1-\delta_0/2$, using symmetry and $h_\varepsilon\to1$. Choose $x=tu$ on the hyperplane. This lies uniformly inside $K_\varepsilon$, since the bodies contain $(1-|\varepsilon|)$ times the unit ball. On this compact set, the Hilbert norms $F_{\varepsilon,x}$ converge in $C^\infty$ on the sphere, uniformly in $x$, to those of the ball (smooth transverse ray intersections). For the unit ball these norms are $$F_{0,x}(v)=\frac{2\sqrt{(x\cdot v)^2+(1-|x|^2)|v|^2}}{1-|x|^2}.$$ These are ellipsoid support functions, whose generating densities are positive with a uniform lower bound on the compact set. Inverse cosine continuity now gives positivity for all remaining hyperplanes when $|\varepsilon|$ is sufficiently small. The theorem follows.

# Related Work

The hyperplane-constancy and Crofton identities are classical Pogorelov–Schneider results and are explicitly credited. The new step is the uniform boundary positivity in a nonellipsoidal family, using parabolic normalization and equatorial localization instead of full smooth convergence at the poles. The positive Crofton results for hypersurface areas and non-Euclidean Minkowski norms in are different: they do not establish positive Hilbert length measures on nonellipsoidal domains. The general hypermetric-projective theorem of Schneider also yields positive Holmes–Thompson area Crofton measures for the classes of sets covered by that theorem. Searches of the precise rigidity conjecture through December 2026 found no exact prior solution. No claim is made for nonsmooth domains or absolute priority.

# AI Usage

OpenAI Dot developed the parabolic-normalization and inverse-transform localization argument and prepared the note.

# AI Reviewers

An independent OpenAI Dot review verified both primary formulations, the Abel inversion in both parities, the hyperplane constancy and the uniform boundary and interior estimates. No human peer review or Lean formalization is claimed.

Primary sources: [Schneider (2005/2006)](https://home.mathematik.uni-freiburg.de/rschnei/Wuhan.pdf#page=28), [2010 Oberwolfach Report, p. 153](https://ems.press/content/serial-article-files/46262#page=13).
