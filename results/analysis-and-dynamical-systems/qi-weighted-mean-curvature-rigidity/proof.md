# The questions and counterexamples

Qi [@qi99 Open Problems 1 and 2, p. 8], repeated in [@qi02 p. 1795],
asks whether an absolutely or completely monotone positive $F$ on
$\mathbb R$ always satisfies
$$F^2F'''-3FF'F''+2(F')^3\le0\qquad(t\ge0)$$ with the reverse inequality
for $t\le0$. He also asks whether the generalized weighted mean
$$M_{p,f}(r,s;x,y)=\left(\frac{\int_x^y p(u)f(u)^s\,du}{\int_x^y p(u)f(u)^r\,du}\right)^{1/(s-r)}$$
is logarithmically concave in each positive parameter and
logarithmically convex in each negative parameter, for continuous
$p\ge0$, positive continuous $f$ with $f\ge1$ or $f<1$, and a
positive-mass interval. At $r=s$ the mean is defined by continuity.

If $K(t)=\log\int e^{tz}\,d\mu(z)$, then $K'''(t)$ is the third centered
moment under exponential tilt; $K''''(0)$ is the fourth cumulant of the
original normalized law. The first displayed inequality is $K'''(t)\le0$
for $K=\log F$.

Take $F(t)=e^{2t}(3+\cosh t)$, an absolutely monotone sum of positive
exponentials of rates 1, 2 and 3. The associated centered law at zero
has masses $1/8$ at each of $-1,1$ and mass $3/4$ at zero. Its third
cumulant is zero and its fourth cumulant is $1/16>0$. Hence
$K'''(t)=t/16+O(t^2)$, violating both requested signs near zero. The
completely monotone function $F(-t)$ also violates both.

For the second question, set $p=1$ and $f(u)=\exp(2+u^3)$ on $[-1,1]$.
With $U$ uniform on this interval, the centered variable $U^3$ has
fourth cumulant $1/13-3/49=10/637>0$ and third cumulant zero. Let
$K(t)=\log\int p f^t$. Since
$$\log M_{p,f}(r,s;x,y)=\int_0^1 K'((1-v)r+vs)\,dv$$ for the chosen
interval, the second $r$-derivative at $r=s=t$ equals $K'''(t)/3$. It
has the wrong sign on both sides of zero. Multiplying $f$ by $e^{-4}$
yields the same counterexample with $f<1$ without changing curvature.

# An exact interval characterization

::: theorem
**Theorem 1**. *Let $p\ge0$ be integrable on $[a,b]$ with positive total
mass, and let $z=\log f$ be bounded and measurable. For every
positive-mass subinterval, suppose the associated weighted mean is
separately log-concave on $(0,\infty)^2$ and separately log-convex on
$(-\infty,0)^2$. This holds if and only if there are constants $A,B$
such that $$z(u)=A+B\int_a^u p(v)\,dv
 \qquad p(u)\,du\text{-almost everywhere}.$$ For such functions both
signs hold jointly as well.*
:::

::: proof
*Proof.* Normalize intervals by the cumulative mass coordinate
$P(u)=\int_a^u p$ with total $L=P(b)$. Its quantile inverse pushes
Lebesgue measure on $(0,L)$ to $p(u)\,du$. Every mass-coordinate
interval corresponds to a physical interval up to sets of zero mass. We
may therefore treat Lebesgue measure on $(0,L)$ and an arbitrary bounded
function $z$ there.

The diagonal condition and continuity at zero force the third centered
moment of $z$ on every interval $(x,y)$ to vanish. Write $m,V$ for its
mean and variance and $a_0=z(x)-m$, $b_0=z(y)-m$. Differentiating
interval integrals at almost every endpoint gives
$$m_y=\frac{b_0}{y-x},\qquad V_y=\frac{b_0^2-V}{y-x},
 \qquad (\kappa_3)_y=\frac{b_0^3-3b_0V-\kappa_3}{y-x},$$ and the
negative analogues at $x$. Since $\kappa_3=0$, for almost every pair
$$a_0(a_0^2-3V)=b_0(b_0^2-3V)=0.$$ Fix almost every $x$. The first
identity extends to every $y>x$ by continuity in $y$ of the interval
integrals. Differentiating in $y$ now yields $$(a_0+b_0)(a_0b_0-V)=0$$
almost everywhere. For $V>0$ the two cubic identities imply
$a_0b_0\in\{0,3V,-3V\}$, never $V$, so $a_0+b_0=0$. For $V=0$ the
function equals its mean almost everywhere on the interval. At almost
every pair both endpoints are Lebesgue points; their one-sided interval
averages then converge to that mean, giving $a_0=b_0=0$. Hence
$$m(x,y)=\tfrac12(z(x)+z(y))\qquad\text{for a.e. }(x,y).$$ Fixing almost
every $x$ once more, the differential equation $m_y=(m-z(x))/(y-x)$ has
absolutely continuous solutions $m=z(x)+c_x(y-x)$. It follows that
$z(y)=z(x)+2c_x(y-x)$ almost everywhere for $y>x$. Overlapping rays
force the slope and intercept to agree; a sequence of good $x$ tending
to zero covers the whole interval. This proves the necessity.

For the converse, an affine function of the mass coordinate has a
uniform or constant distribution on every interval. For a nonconstant
uniform distribution of center $c$ and half-range $d>0$, its log
moment-generating function satisfies
$$K'''(t)=2d^3\coth(dt)\operatorname{csch}^2(dt)-2/t^3 .$$ This is
negative for $t>0$ because $\sinh^3 w>w^3\cosh w$ for $w>0$. Indeed
differentiate $3\log(\sinh w/w)-\log\cosh w$: its numerator over
$w\sinh w\cosh w$ is $w(2+\cosh 2w)-\tfrac32\sinh 2w$, whose derivative
is $2(1-\cosh 2w+w\sinh 2w)>0$ by $w>\tanh w$. Oddness gives the reverse
sign for $t<0$. The constant case has zero curvature. The integral
formula for $\log M$ now gives the requested signs, and even the joint
Hessian signs. ◻
:::

# One-sided smooth repair

If $z$ in mass coordinates is twice continuously differentiable, the
positive-parameter concavity on every interval holds precisely when $z$
is concave; the negative-parameter convexity holds precisely when $z$ is
convex.

For necessity, on a symmetric interval of length $\ell$ about $x$,
Taylor expansion and the uniform second and fourth moments give
$$\kappa_3=\frac{z'(x)^2z''(x)}{120}\ell^4+o(\ell^4).$$ Positive
curvature anywhere gives a point with $z''>0$ and $z'\ne0$,
contradicting the required nonpositive skewness at zero. Conversely for
continuous concave $z$, $Y=\max z-z(U)$ on a uniform interval has a
concave distribution function on its positive support, by the
one-dimensional inequality for lengths of convex sublevel intervals. It
thus has decreasing density, possibly with an atom at zero. Tilting by
$e^{-tY}$ for $t\ge0$ preserves this property. Such a law is a scale
mixture $Y=VR$, where $V$ is independent uniform on $[0,1]$ and $R\ge0$
(by the layer-cake representation of decreasing densities, including an
atom at scale zero). Its third centered moment is
$\tfrac14\mathbb E[R(R-\mathbb ER)^2]\ge0$. The tilted $z$ therefore has
nonpositive third cumulant. Reflection proves the negative-parameter
assertion.

# Related work

Qi's uniform-logarithm sufficient case underlies the original
extended-mean theorem. Exponential tilts, cumulants, and scale mixtures
of decreasing densities are classical. We add the negative answers and
exact all-interval necessity. We do not claim that other restrictions on
a single prescribed interval are characterized.
