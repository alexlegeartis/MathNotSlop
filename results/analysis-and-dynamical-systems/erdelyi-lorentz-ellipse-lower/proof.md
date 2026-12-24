-2.8ex -0.8ex -.2ex 1.45ex .2exStatement The Lorentz degree $d(p)$ is
the least $D$ such that $p(x)$, up to overall sign, has a representation
$\sum_{j=0}^D a_j(1-x)^j(1+x)^{D-j}$ with $a_j\ge0$. Set $d(p)=\infty$
if no such representation exists. Section 8 of [@erdelyi p. 197] asks
for a universal $cn/\epsilon^2$ lower bound when all roots of a real
degree-$n$ polynomial lie in $x^2+y^2/\epsilon^2<1$. The distinct
product-degree questions in the same paragraph were resolved by
Ait-Haddou [@ait].

::: theorem
**Theorem 1**. *For every real polynomial of degree $n$ with all roots
in this ellipse, $0<\epsilon<1$, one has $d(p)\ge n/(84\epsilon)$. For
every even $n\ge2\lceil2/\epsilon\rceil$ there exists such a polynomial
with $d(p)\le Cn/\epsilon$ for an absolute $C$. In particular the
proposed quadratic inverse-width bound is false.*
:::

-2.8ex -0.8ex -.2ex 1.45ex .2exUniversal lower bound Assume
$d(p)=D<\infty$ and choose sign so that $p>0$ on $[-1,1]$; the ellipse
excludes endpoint zeros. For $\epsilon\ge1/8$ the bound follows from
$D\ge n$. Otherwise put $\eta=\operatorname{arctanh}(4\epsilon)$ and
$a=1/\cosh\eta$. Since
$|1\pm\cos(\theta+i\eta)|=\cosh\eta\pm\cos\theta$, the Lorentz expansion
implies $$|p(\cos(\theta+i\eta))|\le(\cosh\eta)^D p(a\cos\theta).$$
Write $G(w)=\log|w+\sqrt{w^2-1}|$ with the branch of magnitude at least
one, and $G=0$ on $[-1,1]$. By factoring in $e^{i\theta}$ and Jensen's
formula, $$\frac1{2\pi}\int_0^{2\pi}\log|\cos(\theta+i\eta)-w|\,d\theta
 =\max(\eta,G(w))-\log2.$$ Similarly the average at $a\cos\theta$ is
$\log(a/2)+G(w/a)$. For roots $w=x+iy$ in the given ellipse, both $G(w)$
and $G(w\cosh\eta)$ are at most $\eta$: the confocal ellipse at level
$\eta$ has semiaxes $\cosh\eta,\sinh\eta$, and
$\epsilon\cosh\eta/\sinh\eta=1/4$. Integrating the previous inequality
gives $$(D-n)\log\cosh\eta\ge
 \sum_{p(w)=0}\big[\eta-G(w\cosh\eta)\big],$$ counting multiplicities;
every summand is nonnegative.

Call a root far from the endpoints if $1-x^2\ge40\epsilon^2$. Put
$t=\eta/2$. The bounds $$(\cosh\eta/\cosh t)^2\le1+22\epsilon^2,
 \qquad (\epsilon\cosh\eta/\sinh t)^2\le1/3$$ follow from
$\tanh\eta=4\epsilon$ and $\epsilon<1/8$. Thus $w\cosh\eta$ lies within
the confocal ellipse at level $t$, since its squared normalized
coordinates sum to at most $1+22\epsilon^2-(2/3)(1-x^2)<1$. If at least
$n/2$ roots are far,
$D\ge n\eta/(4\log\cosh\eta)\ge n/(2\eta)\ge3n/(32\epsilon)$.

Otherwise at least $n/2$ roots satisfy $\Delta=1-|x|<40\epsilon^2$. They
have $y^2\le\epsilon^2(1-x^2)\le2\epsilon^2\Delta$. Each contributes at
least $\Delta/(\Delta^2+y^2)\ge1/(42\epsilon^2)$ to
$p'(1)/p(1)-p'(-1)/p(-1)$ through the nearer endpoint. All other
contributions are positive. The nonnegative Lorentz coefficients imply
$p'(1)/p(1)\le D/2$ and $-p'(-1)/p(-1)\le D/2$ directly by evaluating
the expansion and its derivative at each endpoint. Thus
$D\ge n/(84\epsilon^2)$, more than required. -2.8ex -0.8ex -.2ex 1.45ex
.2exConstruction and upper bound Let $p_m=T_m^2+1$ where $T_m$ is the
Chebyshev polynomial. It has degree $2m$, is positive on $[-1,1]$, and
all its roots are $\cos(\theta_j\pm i\gamma)$, $\theta_j=(2j+1)\pi/(2m)$
for $0\le j<m$, $\gamma=\operatorname{arsinh}(1)/m$. For $m\ge3$,
$\sinh\gamma\le1/m$ and $\sin\theta_j\ge\sqrt2/m$. Writing a root as
$x+iy$ yields $$\frac{y^2}{1-x^2}=
 \frac{\sinh^2\gamma\sin^2\theta_j}{\sin^2\theta_j-\sinh^2\gamma\cos^2\theta_j}
 \le2/m^2<(2/m)^2.$$ Thus all roots lie in the open ellipse with
$\epsilon=2/m$.

We show its Lorentz degree is $O(m^2)$ by Bernstein degree elevation. If
$f(s)=p(2s-1)$ has ordinary degree at most $n$, the trigonometric
Bernstein and Markov inequalities imply $|s(1-s)f''(s)|\le 2n^2\|f\|$.
Indeed the left side equals $|(1-x^2)p''(x)|$, obtained from the second
derivative of $p(\cos\theta)$ plus $xp'(x)$. For $0<x<1$ Taylor's
theorem therefore bounds the remainder at $y$ by $2n^2\|f\|$ times the
Bernoulli relative entropy $y\log(y/x)+(1-y)\log((1-y)/(1-x))$, itself
at most $(y-x)^2/[x(1-x)]$. If $B_D$ is the Bernstein operator on
$[0,1]$, applying expectation with $y=\operatorname{Bin}(D,x)/D$ gives
$\|B_D-I\|\le 2n^2/D$ on the subspace of degree at most $n$ (the
endpoints are exact). For $D\ge16n^2$ it maps that subspace into itself
and the Neumann inverse gives $\|B_D^{-1}f-f\|\le\|f\|/7$. Apply this to
$f(s)=p_m(2s-1)$, for which $1\le f\le2$, $n=2m$. The inverse polynomial
is positive. Therefore $f=B_D(B_D^{-1}f)$ has nonnegative Bernstein
coefficients of degree $D$, giving $d(p_m)\le64m^2$.

For any even $n\ge2\lceil2/\epsilon\rceil$, partition $n/2$ into
integers $m_i$ between $M=\lceil2/\epsilon\rceil$ and $2M$ (if $M=3$ use
these same bounds). Multiply the $p_{m_i}$. All roots lie in the
required ellipse, and multiplying Lorentz representations shows
$d(\prod_i p_{m_i})\le\sum_i64m_i^2\le64Mn$. This is $O(n/\epsilon)$.
The universal bound of order $n/\epsilon$ is thus sharp in the stated
regime. -2.8ex -0.8ex -.2ex 1.45ex .2ex\*AI Usage OpenAI Dot developed
the Green-function lower bound and Bernstein degree-elevation
counterexample. -2.8ex -0.8ex -.2ex 1.45ex .2ex\*AI Reviewers
Independent mathematical and source review checked root locations,
derivative bounds, inversion and the separately resolved product
questions.
