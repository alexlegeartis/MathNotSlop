# The original problem and exact solution

For $\nu>1$ write $$S_\nu(r)=2\sum_{n\ge1}\frac{n}{(n^2+r^2)^\nu}.$$
Srivastava and Tomovski (Srivastava and Tomovski 2004, 12, (4.4)–(4.5))
ask to prove or disprove
$$[S_2(r)]^\mu > \tfrac12\Gamma(\mu+1)^2 S_{\mu+1}(r)
 \qquad(r,\mu>0).$$ Their paper solves the special case $\mu=2$. We
obtain a complete parameter classification.

<div class="theorem">

**Theorem 1**. *Let $\mu_0\in(0,1)$ be the unique solution of
$$\Gamma(1+\mu_0)^2\zeta(1+2\mu_0)=(2\zeta(3))^{\mu_0}.$$ The inequality
holds for every $r>0$ if and only if $\mu\in[\mu_0,2]$. In fact the
sharp supremum of the right side divided by the left side is
$$\begin{cases}
 \Gamma(1+\mu)^2\zeta(1+2\mu)/(2\zeta(3))^\mu,&0<\mu<1,\\
 1/2,&\mu=1,\\
 \Gamma(1+\mu)^2/(2\mu),&\mu>1 .
 \end{cases}$$ For $\mu\ne1$ the supremum is not attained at positive
$r$.*

</div>

<div class="lemma">

**Lemma 1**. *The function $A(t)=2t\sum_{n\ge1}n e^{-n^2t}$ is strictly
log-concave for $t>0$.*

</div>

<div class="proof">

*Proof.* We give the explicit bounds underlying the accompanying integer
certificate. For $0<t\le1/2$, $A''(t)=2\sum_{n\ge1}f_t(n)$ with
$f_t(y)=y^3(ty^2-2)e^{-ty^2}=t^{-3/2}h(\sqrt t\,y)$,
$h(y)=(y^5-2y^3)e^{-y^2}$. The integral of $f_t$ on the positive
half-line is zero. Apply Euler–Maclaurin with derivatives up to order
15. The boundary value and the first derivative at zero vanish. For
$k=2,\ldots,8$ the coefficient of $y^{2k-1}$ in $f_t$ is
$-k(-t)^{k-2}/(k-2)!$; hence the doubled Bernoulli terms in the
summation formula are $-|B_{2k}| t^{k-2}/(k-2)!$. Their sum is at most
$-1/30$.

The absolute remainder is at most $$2\frac{2\zeta(16)}{(2\pi)^{16}} t^6
 \int_0^\infty |h^{(16)}(y)|\,dy .$$ Using physicists’ Hermite
polynomials, $h=(H_5/32+3H_3/8+3H_1/8)e^{-y^2}$; differentiation shifts
their degrees to $21,19,17$. Orthogonality and Cauchy–Schwarz give
$\int_0^\infty |H_j|e^{-y^2}\,dy\le \sqrt\pi\sqrt{2^j j!}/2<\sqrt{2^j j!}$.
For the three degrees their latter bounds are respectively
$11\cdot10^{12},3\cdot10^{11},10^{10}$ (each verified by squaring).
Since $\zeta(16)<2$ and $\pi>3.1$, the remainder is less than $t^6$ by
the rational inequality checked in the certificate. Thus $A''<0$ as
$t^6\le1/64<1/30$.

For $1/2\le t\le6/5$ we again prove $A''<0$. Divide by $2e^{-t}$:
$$\frac{A''}{2e^{-t}}=t-2+\sum_{n\ge2}n^3(n^2t-2)e^{-(n^2-1)t}.$$ The
tail $n\ge6$ is bounded above by
$(6/5)\sum_{n\ge6} n^5 e^{-(n^2-1)/2}<1/1000$: its first term is below
$1/4000$, and ratios are below $1/200$. For $n=3,4,5$ the individual
terms decrease on this interval; for $n=2$ they increase up to $5/6$ and
then decrease, as follows by differentiation.

Take intervals $[i/D,(i+1)/D]$ with $D=300$ and $150\le i<360$, aligned
with $5/6$. Put $M=40$, $S=10^9$ and
$$E(N,d)=\left\lceil\frac{S d^M M!}{\sum_{j=0}^M N^j d^{M-j}M!/j!}\right\rceil.$$
The truncated exponential gives $E(N,d)\ge S e^{-N/d}$. Write $u_n=i$
for $n\ge3$ and $u_2=i+1$ if $6(i+1)\le5D$, otherwise $i$. An upper
bound for $D S A''/(2e^{-t})$ is $$-(2D-i-1)S + DS/1000
 +\sum_{n=2}^5 n^3(n^2u_n-2D)E((n^2-1)u_n,D).$$ The exact integer
calculation in `verify.py` gives the minimum of its negative over the
210 intervals as $4604205204>0$.

Finally for $t\ge6/5$, logarithmic differentiation gives
$(\log A)''=-1/t^2+\operatorname{Var}_t(n^2)$ under weights proportional
to $n e^{-t(n^2-1)}$. Bound the variance by the second moment about $1$
and use that $t^2e^{-ct}$ decreases for $ct\ge2$:
$$t^2\operatorname{Var}_t(n^2)
 \le\frac{36}{25}\sum_{n\ge2}n(n^2-1)^2e^{-(6/5)(n^2-1)} .$$ The sum
over $2\le n\le5$, including its prefactor, is less than $73/100$ by the
same integer certificate; the remaining tail is at most
$(36/25)\sum_{n\ge6}n^5e^{-(n^2-1)/2}<0.0012$. Thus $(\log A)''<0$. For
the first two intervals $A>0$ and $A''<0$ also imply strict
log-concavity. All compact-interval checks are integer arithmetic, not
approximations to the kernel. ◻

</div>

<div class="proof">

*Proof of the theorem.* Put $x=r^2$,
$F(x)=S_2(\sqrt x)=\int_0^\infty A(t)e^{-xt}\,dt$. The function $F$
decreases strictly. Define the probability density
$H_x(s)=A(F(x)s)e^{-xF(x)s}$ on $s>0$. For $x_2>x_1$ set $F_i=F(x_i)$.
Then $$\frac{\log(H_{x_2}/H_{x_1})(s)}{s}
 =-\int_{F_2}^{F_1}(\log A)'(us)\,du-(x_2F_2-x_1F_1).$$ By the lemma
this expression is strictly increasing in $s$. Therefore the density
ratio crosses one at most once, from below to above. The two
normalizations force both signs, so the second law is strictly
stochastically larger than the first. The Laplace representation yields
$$\frac{S_{\mu+1}(\sqrt x)}{F(x)^\mu}
 =\frac1{\Gamma(\mu+1)}\int_0^\infty s^{\mu-1} H_x(s)\,ds .$$ The ratio
is strictly decreasing with $x$ when $0<\mu<1$, strictly increasing when
$\mu>1$, and equals one at $\mu=1$. The end values follow from
$S_\nu(0)=2\zeta(2\nu-1)$ and $r^{2\mu}S_{\mu+1}(r)\to1/\mu$, the latter
a Riemann sum for $2y/(1+y^2)^{\mu+1}$ (its eventual monotone tail
justifies convergence). This also gives $r^2 S_2(r)\to1$.

For $0<\mu<1$ the supremum ratio tends to infinity as $\mu\downarrow0$
and equals $1/2$ at $\mu=1$. Its logarithm is strictly convex by
log-convexity of $\Gamma$ and $\zeta$; hence there is a unique crossing
at $\mu_0$. For $\mu\ge1$ the log of $\Gamma(1+\mu)^2/(2\mu)$ is
strictly convex, with values $\log(1/2)$ and $0$ at $1,2$, respectively.
It is strictly above zero for $\mu>2$, and below zero on $[1,2)$. The
sharp supremum is attained only when $\mu=1$; at $\mu=\mu_0$ or $2$ the
ratio is strictly less than one for every positive $r$. This proves the
complete interval. ◻

</div>

# Related work and verification

The original paper establishes the special $\mu=2$ inequality. We derive
the full parameter interval and sharp ratio, using elementary
Euler–Maclaurin bounds and a stochastic-order argument rather than an
extrapolation from integer parameters. The exact integer certificate is
included; targeted later-literature and catalogue searches found no
previous complete interval for (4.5). No assertion of historical
firstness is made.

# AI Usage

OpenAI Dot found the original question, derived the strict log-concavity
and single-crossing proofs, and prepared the integer certificate.

# AI Reviewers

Independent OpenAI Dot review checked the original equation,
Euler–Maclaurin signs and remainder, all integer inequalities by
independent execution, and the sharp endpoint and stochastic ordering
argument. No formal verification is claimed.

<div id="refs" class="references csl-bib-body hanging-indent"
entry-spacing="0">

<div id="ref-st" class="csl-entry">

Srivastava, H. M., and Živorad Tomovski. 2004. “Some Problems and
Solutions Involving Mathieu’s Series and Its Generalizations.” *Journal
of Inequalities in Pure and Applied Mathematics* 5 (2): Article 45,
1–13. <https://emis.de/ft/20580>.

</div>

</div>
