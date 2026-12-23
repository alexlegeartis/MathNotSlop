# The question and a smooth counterexample

A strict mean $M$ satisfies $\min(x,y)<M(x,y)<\max(x,y)$ for $x\ne y$
and $M(x,x)=x$. A function $f$ is $M$-affine if
$f(M(x,y))=M(f(x),f(y))$. Matkowski (Matkowski 2003/2004, 245, §7) asks
whether Theorems 1–4 hold with less regularity. Theorem 1 supposes $M$
is strict and homogeneous on $(0,\infty)$, $h(x)=M(x,1)$ is twice
differentiable and $0<h'(1)<1$, and asserts that a point-continuous
$M$-affine $f$ that is neither constant nor linear forces a weighted
power mean. The proof’s step $|a|<1$ on p. 238 omits the logarithmic
slope $a=-1$.

Fix $0<\varepsilon<1/2$ and set $$g(t)=t/2+\varepsilon\tanh t,\qquad
 M(x,y)=y\exp(g(\log(x/y))),\qquad f(x)=1/x.$$ The mean is smooth,
homogeneous, strict and strictly increasing in both variables, since
$0<g'(t)<1$. Its $h'(1)$ is $1/2+\varepsilon$. Oddness of $g$ makes $f$
$M$-affine, although $f$ is neither constant nor linear.

In fact $M$ is not weighted quasi-arithmetic. For a contradiction,
suppose there is such a generator: in logarithmic coordinates write
$m(x,y)=y+g(x-y)$, and let $\beta$ be a continuous strictly monotone
generator for $m$ with a fixed weight $0<w<1$. Conjugating each
translation $x\mapsto x+s$ and the reflection $x\mapsto-x$ by $\beta$
gives maps preserving the weighted arithmetic mean on the generator’s
image interval. Such continuous maps are affine: use recursive division
at the fixed weight on any interval, and density. The map $T_s$ for
translation is increasing; the map $R$ for reflection is an involution.
Since $RT_sR=T_s^{-1}$, comparison of slopes gives
$\operatorname{slope}(T_s)=1$. Thus $\beta(x+s)-\beta(x)$ is independent
of $x$ and, by continuity and additivity in $s$, $\beta$ is affine. It
would follow that $g(t)=wt$, a contradiction.

The same example invalidates the literal Theorems 2–4. Theorem 2’s two
dilations are $M$-affine, hence both $M$-convex, with
$a=e^{-\sqrt{2}},b=e$ satisfying its irrationality condition. For
Theorem 3 take the continuous iteration group $x\mapsto t x$ on
$J=(0,\infty)$. For Theorem 4 use the same dilations and
$\alpha=\mathrm{id}$. The reciprocal is outside the group and the mean
is not quasi-arithmetic.

# A corrected local-regularity theorem

<div class="theorem">

**Theorem 1**. *Let $M$ be a continuous strict homogeneous mean on
$(0,\infty)$, and let $g(t)=\log M(e^t,1)$. Suppose $g$ is $C^1$ near
$0$ with $w=g'(0)\in(0,1)$. If $f$ is $M$-affine and continuous at one
point, then one of the following applies:*

- *$f$ is constant or a positive dilation;*

- *$f(x)=c/x$ with $c>0$, in which case $g$ is odd;*

- *$M$ is a weighted power mean, including the weighted geometric mean
  as exponent zero.*

*Consequently a point-continuous $f$ other than a constant, a dilation
or a reciprocal forces a weighted power mean. For a non-power mean the
listed constants and dilations always work, and the reciprocal works
exactly when $g$ is odd.*

</div>

Set $\phi(x)=\log f(e^x)$ and $m(x,y)=y+g(x-y)$ on $\mathbb R$. Then
$\phi(m(x,y))=m(\phi(x),\phi(y))$. Choose a neighborhood of zero where
$g'$ and $1-g'$ are positive. From a continuity point $x_0$, for any $y$
close to $x_0$, locally invert $x\mapsto m(x,y)$ at $x_0$. The identity
transfers continuity to $m(x_0,y)$. These target points contain a
neighborhood of $x_0$ of fixed radius, since $m$ commutes with
translations. Repetition gives continuity everywhere.

If $\phi$ takes equal values at two endpoints, recursively subdivide
their interval with $m$. Strictness and compact continuity give mesh
tending to zero, so the equation makes $\phi$ constant throughout that
interval. Such a constant interval extends through any finite endpoint:
fix an interior point $y$ close to the endpoint and vary $x$ around the
endpoint. Then $m(x,y)$ is still interior, and
$m(\phi(x),\phi(y))=\phi(y)$ forces $\phi(x)=\phi(y)$ by strictness.
Consequently a nonconstant $\phi$ is injective and monotone.

In the nonconstant case a finite derivative exists almost everywhere. At
a differentiability point $x_0$, choose $y$ close enough that both
differences $x_0-y$ and $\phi(x_0)-\phi(y)$ are in the $C^1$
neighborhood. The same local inverse gives $$\phi'(m(x_0,y))
 =\phi'(x_0)\frac{g'(\phi(x_0)-\phi(y))}{g'(x_0-y)}.$$ This defines a
continuous derivative on a neighborhood. A zero derivative at $x_0$
would now make $\phi$ constant on a neighborhood, impossible. Uniform
continuity on compact intervals and density of differentiability points
ensure these neighborhoods cover every compact interval: choose a common
small bound on $|x_0-y|$ for points $x_0$ near that interval. Thus
$\phi$ is a $C^1$ diffeomorphism onto an interval $J$.

If $\phi(x)=ax+b$, $a\ne0$, the identity becomes $g(at)=ag(t)$. For
$|a|\ne1$ iteration in the contracting direction and $g'(0)=w$ give
$g(t)=wt$ globally. The remaining slopes are $1$ (dilation) and $-1$
(reciprocal, precisely when $g$ is odd).

# The nonaffine logarithmic branch

Let $V_0(y)=\phi'(\phi^{-1}(y))$ on $J$. The conjugated translations
$$T_s(y)=\phi(\phi^{-1}(y)+s)$$ preserve $m$. Differentiating their
preservation identity at $s=0$ for small $t$ gives
$$V_0(y+g(t))=(1-g'(t))V_0(y)+g'(t)V_0(y+t).
 \tag{1}$$ This holds when the displayed arguments belong to $J$. It
survives convolution of $V_0$ against any smooth compact mollifier on
each interior subinterval.

If $\phi$ is nonaffine, $V_0$ is nonconstant, so some such mollification
$V$ has $V'(y)\ne0$ at some interior point. Taylor expansion of (1),
using $g(t)/t\to w$ and $g'(t)\to w$, yields
$$\frac{g(t)-t g'(t)}{t^2}V'(y)
   +\frac{(g(t)/t)^2-g'(t)}2 V''(y)+o(1)=0.$$ Thus the first quotient
has a limit, and the same expansion at every point for every
mollification gives $V''=\kappa V'$ with the common constant $\kappa$
equal to this limit times $2/[w(1-w)]$. Letting the mollifier radius
tend to zero proves $V_0''=\kappa V_0'$ in distributions. The continuous
function $V_0$ is therefore of the form $Ay+B$ with $A\ne0$ if
$\kappa=0$, or $Ae^{\kappa y}+B$ with $A\ne0$ otherwise.

The interval $J$ has at least one infinite endpoint: at any finite
endpoint the explicit $V_0$ must vanish, since $\phi'=V_0(\phi)$ could
not approach a finite limit for $\phi$ with derivative bounded away from
zero. The nonconstant $V_0$ is strictly monotone, so cannot vanish at
two distinct finite endpoints. Hence for every $t$ there are
$y,y+t\in J$. For $t\ne0$, the smooth local curve $T_s(y+t)-T_s(y)$ has
nonzero derivative $V_0(y+t)-V_0(y)$ at $s=0$. The exact preservation
identity $$g(T_s(y+t)-T_s(y))=T_s(y+g(t))-T_s(y)$$ and local inversion
now make $g$ smooth at $t$ and give (1) for arbitrary $t$. The
smoothness of the curve follows directly from its autonomous flow with
smooth vector field $V_0$.

For $\kappa=0$, (1) gives $g(t)=tg'(t)$, hence $g(t)=wt$. For
$\kappa\ne0$, it gives $$e^{\kappa g(t)}-1=g'(t)(e^{\kappa t}-1).$$ On
each sign of $t$, integration gives
$1-e^{-\kappa g(t)}=C(1-e^{-\kappa t})$; its limit at zero forces $C=w$.
Thus $$g(t)=-\kappa^{-1}\log(1-w+w e^{-\kappa t}),$$ the logarithmic
form of the weighted power mean of exponent $-\kappa$. This completes
the homogeneous classification.

#### Scope and prior work.

The literal negative answer concerns the four printed hypotheses and the
omitted reciprocal. The positive theorem assumes local $C^1$ and a
nondegenerate diagonal derivative. Aczél–Lundberg (Aczél and Lundberg
2004) treat a broader two-mean isomorphism equation, but assume the
means globally strictly increasing and the isomorphism monotonic in the
accessible abstract. No priority over their overlapping scope is
asserted. The symmetric special case cannot have a non-power odd $g$,
since symmetry gives $g(t)=t+g(-t)$.

# AI Usage

OpenAI Dot located the exception, developed the local vector-field
classification, checked the four printed statements, and prepared this
note.

# AI Reviewers

Independent OpenAI Dot reviews checked the reciprocal example,
pointwise-to-global regularity, mollification, flow and equation
integration, and the literal theorem scopes.

Part of SLOP: Small and Large Open Problems in Mathematics with AI at
scale.

<div id="refs" class="references csl-bib-body hanging-indent"
entry-spacing="0">

<div id="ref-aczel2004" class="csl-entry">

Aczél, János, and Anders Lundberg. 2004. “Isomorphic Pairs of
Homogeneous Functions and Their Morphisms.” *Aequationes Mathematicae*.
<https://doi.org/10.1007/s00010-004-2725-y>.

</div>

<div id="ref-matkowski2004" class="csl-entry">

Matkowski, Janusz. 2003/2004. “Convex Functions with Respect to a Mean
and a Characterization of Quasi-Arithmetic Means.” *Real Analysis
Exchange* 29 (1): 229–46.
<https://doi.org/10.14321/realanalexch.29.1.0229>.

</div>

</div>
