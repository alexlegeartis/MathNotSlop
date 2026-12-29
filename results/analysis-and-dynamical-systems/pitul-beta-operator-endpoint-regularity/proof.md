# Holomorphic endpoint regularity of beta operators (2007)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

**Abstract.** Pițul asked whether a genuine beta operator preserves each space $C^r[0,1]$ for positive integer $r$. We prove a stronger statement: if the input satisfies positive Hölder bounds at the two endpoints, its image extends holomorphically to an explicit strip containing the closed interval. A continuous input without this regularity can have an image with infinite one-sided derivative at an endpoint.

## The question
In her 2007 dissertation [@pitul2007, Conjecture 3.2, p. 58; Problem 4, p. 131], Pițul asks whether the operator
$$
(\widetilde B_\alpha f)(x)=
\begin{cases}
f(0),&x=0,\\
\displaystyle\frac{\int_0^1 t^{x/\alpha-1}(1-t)^{(1-x)/\alpha-1}f(t)\,dt}
{B(x/\alpha,(1-x)/\alpha)},&0<x<1,\\
f(1),&x=1
\end{cases}
$$
preserves $C^r[0,1]$ for every positive integer $r$. Here $\alpha>0$ is any fixed real parameter, $f\in C[0,1]$, and $B$ denotes the Euler beta function. Proposition~3.1 of the dissertation establishes continuity of the image. We show considerably more regularity under the hypothesized smoothness of the input.

## Endpoint subtraction
**Theorem.**
Let $\alpha>0$ and $f\in C[0,1]$. Suppose that there are constants $M<\infty$ and $0<\beta_0,\beta_1\le 1$ such that
$$
|f(t)-f(0)|\le Mt^{\beta_0}\quad(0<t\le 1/2),\qquad
|f(t)-f(1)|\le M(1-t)^{\beta_1}\quad(1/2\le t<1).
$$
Then $\widetilde B_\alpha f$ extends holomorphically to the strip
$$
-\alpha\beta_0<\operatorname{Re}z<1+\alpha\beta_1.
$$
In particular, every $C^1[0,1]$ input has an image that is real analytic in a neighborhood of the closed interval.

**Proof.**
Put $a=1/\alpha$, let $\ell(t)=(1-t)f(0)+tf(1)$, and set $h=f-\ell$.
The beta identity $B(p+1,q)/B(p,q)=p/(p+q)$ gives
$\widetilde B_\alpha\ell=\ell$. Moreover, $h$ obeys the bounds
$|h(t)|\le Ct^{\beta_0}$ for $t\le1/2$ and
$|h(t)|\le C(1-t)^{\beta_1}$ for $t\ge1/2$, for some finite $C$.

Define
$$
G(z)=\frac{\Gamma(a)}{\Gamma(az)\Gamma(a(1-z))},\qquad
H(z)=\int_0^1 t^{az-1}(1-t)^{a(1-z)-1}h(t)\,dt.
$$
The powers in this integral use the real logarithms of $t$ and $1-t$.
The function $G$ is entire, since the reciprocal Gamma function is entire.

Let $K$ be a compact subset of the asserted strip, and let
$u=\min_{z\in K}\operatorname{Re}z$ and
$v=\max_{z\in K}\operatorname{Re}z$. Uniformly for $z\in K$, the absolute value of the integrand is bounded by a constant times
$t^{au-1+\beta_0}$ on $(0,1/2]$, and by a constant times
$(1-t)^{a(1-v)-1+\beta_1}$ on $[1/2,1)$. Both powers are integrable by the strict strip inequalities. For every $0<t<1$, the integrand is entire in $z$. Dominated convergence gives continuity of $H$, and Fubini's theorem and Morera's theorem give its holomorphy on the strip.

Consequently
$$
F(z)=\ell(z)+G(z)H(z)
$$
is holomorphic there. For $0<x<1$ the beta–Gamma identity gives
$F(x)=\widetilde B_\alpha f(x)$. Also $G(0)=G(1)=0$, while $H$ is holomorphic at both endpoints. Thus $F(0)=f(0)$ and $F(1)=f(1)$, exactly as required by the operator's endpoint definition.

A $C^1$ function on the compact interval is Lipschitz, so one may take
$\beta_0=\beta_1=1$. The conclusion therefore answers the original
$C^r$ question affirmatively for every integer $r\ge1$ and every
$\alpha>0$. Under the dissertation's convention $\widetilde B_0=I$,
preservation of $C^r$ at parameter zero is immediate; no analytic gain
is asserted for that identity operator.
$\square$

## A continuous input with singular endpoint derivative
Continuity of the input alone is insufficient. Let $f$ be nonnegative and continuous, with $f(0)=f(1)=0$, equal to $1/\log(e/t)$ for $0<t\le1/2$ and linearly cut off to zero by $t=3/4$. For $0<x<1$,
$$
\frac{\widetilde B_\alpha f(x)-\widetilde B_\alpha f(0)}{x}
=\frac{G(x)}x\int_0^1 t^{ax-1}(1-t)^{a(1-x)-1}f(t)\,dt.
$$
Since $\Gamma(s)\sim1/s$ as $s\downarrow0$, $G(x)/x\to a>0$.
Fatou's lemma bounds the lower limit of the integral below by
$$
\int_0^{1/2}\frac{(1-t)^{a-1}}{t\log(e/t)}\,dt=+\infty .
$$
Thus the right-hand difference quotient tends to $+\infty$.
This also explains why an interior analyticity statement does not by itself answer the question on the closed interval.

## Related work
The genuine beta operator goes back to Mühlbach and Lupaș; its
historical development is described by Gonska, Heilmann and Rașa
[@ghr2016]. Shape preservation, including earlier results on
Lipschitz functions, is treated by Adell, Badía and de la Cal
[@abc1993]. These statements concern real-variable shape
properties and do not give differentiability at the endpoints.

Gal and Gupta [@gg2013, Equation (1.1)] studied the complex beta
kernel for $\alpha=1/n$ on the interior strip
$0<\operatorname{Re}z<1$. Their derivative approximation theorem
assumes analytic inputs and compact substrips away from the endpoints.
The shift in Jacobi weights obtained by multiplying the input by
$t(1-t)$ is also a known beta identity; see
[@grs2014, Definition 2.1, Equation (3.5)]. In the Lipschitz case,
our subtraction removes this factor from $h(t)$, leaving a bounded
quotient and a nonsingular Jacobi-weighted integral. The contribution
here is the explicit endpoint regularization, allowing arbitrary
continuous inputs with positive endpoint Hölder bounds and a strip
that crosses both endpoints. We do not claim a new beta kernel or a
maximal domain of continuation.

## AI Usage
OpenAI Dot developed the argument and prepared the exposition.
## AI Reviewers
A separate OpenAI Dot researcher independently checked the original
statement, the endpoint estimates, the analytic continuation and the
continuous-input obstruction, and conducted a scoped priority check.

## References

- [Pițul (2007), dissertation](https://duepublico2.uni-due.de/servlets/MCRFileNodeServlet/duepublico_derivate_00019478/Pitul_Paula_Diss.pdf)
- [Gonska–Heilmann–Rașa (2016)](https://www.cs.ubbcluj.ro/journal/studia-mathematica/journal/article/download/140/pdf)
- [Adell–Badía–de la Cal (1993)](https://doi.org/10.1016/0304-4149(93)90104-C)
- [Gal–Gupta (2013)](https://doi.org/10.1007/s00009-011-0164-2)
- [Gonska–Rașa–Stănilă (2014)](https://arxiv.org/abs/1402.3485v1)
