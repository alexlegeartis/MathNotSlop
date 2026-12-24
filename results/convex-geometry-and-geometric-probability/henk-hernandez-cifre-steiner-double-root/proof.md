-2.8ex -0.8ex -.2ex 1.45ex .2exThe conjecture Write $F_K(z)$ for the
polynomial equal to $\operatorname{vol}_n(K+zB^n)$ for $z\ge0$, and
$r(K)$ for the inradius. Conjecture 1.1 of [@henk p. 3 of the author
manuscript] asserts that $-r(K)$ has multiplicity $n-\ell$ precisely
when $K=L+r(K)B^n$ with $\dim L=\ell$. The case $\ell=1$ was still
explicitly posed for the Euclidean ball in [@saorin Conjecture 2.1.1,
p. 19]. A general-gauge counterexample was already given in [@general];
the Euclidean question remained separate, also from characterizations
under additional hypotheses in [@yepes].

::: theorem
**Theorem 1**. *There are origin-symmetric $C^\infty$ convex bodies
$K\subset\mathbb R^3$ with everywhere positive Gaussian curvature,
arbitrarily close to $B^3$ in smooth support functions, such that
$r(K)=1$ and $-1$ is an exact double root of $F_K$, yet $B^3$ is not a
Minkowski summand of $K$.*
:::

-2.8ex -0.8ex -.2ex 1.45ex .2exTwo integral conditions For smooth $f$ on
$S^2$, write $A_f=\nabla^2 f+fI$ on the tangent plane, and set
$$Q(f)=\int_{S^2}(f^2-|\nabla f|^2/2)\,d\sigma,
 \qquad C(f)=\frac13\int_{S^2}f\det A_f\,d\sigma.$$ These are
homogeneous of degrees two and three, and additive across disjoint
closed supports. Let $f$ be even, nonnegative, nonzero and zero near a
pair of antipodal poles. For sufficiently small $\varepsilon>0$,
$h=1+\varepsilon f$ is a support function with $I+\varepsilon A_f$
positive definite, hence gives a smooth positively curved convex body.
It contains the unit ball and lies in a slab of width two at the poles,
so $r(K)=1$. For $t=z+1$ the support-function volume formula gives, by
polynomial continuation,
$$F_K(z)=\frac13\int(t+\varepsilon f)\det(tI+\varepsilon A_f)d\sigma
 =\frac{4\pi}3t^3+\varepsilon t^2\int f\,d\sigma
 +\varepsilon^2 Q(f)t+\varepsilon^3 C(f).$$ Indeed
$\int\operatorname{tr}A_f=2\int f$, $\int f\operatorname{tr}A_f=2Q(f)$,
and $\int\det A_f=Q(f)$; for the last identity expand the determinant,
use $\int f\Delta f=-\int|\nabla f|^2$ and the integrated Bochner
identity $\int((\Delta f)^2-|\nabla^2 f|^2)=\int|\nabla f|^2$. Thus it
suffices to obtain $Q(f)=C(f)=0$. Then the double root is exact. If the
ball were a summand, the residual support function $\varepsilon f$ would
be even, nonzero and vanish on an open set. Its convex body would be
centrally symmetric and contained in the intersection of the hyperplanes
orthogonal to all those directions, hence zero, a contradiction. -2.8ex
-0.8ex -.2ex 1.45ex .2exBalancing disjoint bumps A smooth nonnegative
even function $f_0$ with positive $Q$ and zero on two small antipodal
caps can be built by logarithmic cutoff. Fix $R<\pi/4$ and smooth $\eta$
equal to zero below $0$ and one above $1$, with range $[0,1]$. In each
cap put $$f_0(s)=\eta\left(\frac{\log(s/a)}{\log(R/a)}\right)$$ for
geodesic distance $s$ from the pole (and zero at the pole), and one
outside the caps of radius $R$. As $a\downarrow0$, $\int f_0^2\to4\pi$
while the gradient energy per cap is at most
$2\pi\|\eta'\|_\infty^2/\log(R/a)$, since $\sin s\le s$. Fix $a$ with
$Q(f_0)>0$. Choose two disjoint small antipodal pairs of disks strictly
inside the zero caps and away from the poles.

For a smooth compactly supported radial bump $b$ on the Euclidean unit
disk, constant near the origin, place $g_\delta=b(s/\delta)$ in one such
disk. In normal coordinates, equivalently from the radial spherical
Hessian eigenvalues $\delta^{-2}b''(s/\delta)$ and
$\delta^{-1}b'(s/\delta)\cot s$, we obtain
$$Q(g_\delta)\longrightarrow-\tfrac12\int|Db|^2<0,
 \qquad
 \delta^2 C(g_\delta)\longrightarrow \tfrac13\int b\det D^2b
 =-\tfrac\pi3\int_0^1(b')^3\,dr .$$ The equality follows by radial
integration and integration by parts. A decreasing nonnegative bump has
positive cubic limit. For a negative cubic limit, take a nonnegative
smooth function $\psi$ supported in $(0,1)$ with integral one. Prescribe
$b'$ as a positive rescaled copy of $\psi$ of integral one on
$(1/8,1/4)$, then a negative rescaled copy of integral minus one on
$(1/2,3/4)$, and zero elsewhere. The resulting $b$ starts and ends at
zero, remains nonnegative, and $\int(b')^3=(8^2-4^2)\int\psi^3>0$.

Place the two profiles in the chosen antipodal disk pairs, doubling each
integral; call the even functions $G_+,G_-$. For small $\delta$, their
quadratic integrals $q_+,q_-$ are negative with finite nonzero limits,
and their cubic integrals tend to opposite infinities. Put
$a_\pm=\sqrt{Q(f_0)/(-q_\pm)}$. The disjointly supported function
$$f_\theta=f_0+a_+\cos\theta\,G_++a_-\sin\theta\,G_-,
 \quad 0\le\theta\le\pi/2$$ has $Q(f_\theta)=0$ for every $\theta$,
while $C(f_\theta)$ has opposite signs at the endpoints for sufficiently
small $\delta$. The intermediate value theorem supplies $C(f_\theta)=0$.
This $f_\theta$ meets every support and positivity condition above, and
$\varepsilon$ can be arbitrarily small. The theorem follows.

This refutes the Euclidean sausage conjecture, not merely its known
general-gauge analogue. The implication for actual parallel bodies
remains valid; no classification of other multiplicities or gauges is
asserted. -2.8ex -0.8ex -.2ex 1.45ex .2ex\*AI Usage OpenAI Dot developed
the smooth bump construction and proof. -2.8ex -0.8ex -.2ex 1.45ex
.2ex\*AI Reviewers Independent mathematical and source review checked
the signed radial cubic limits, exact inradius and 2011 and 2018
statements.
