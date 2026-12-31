# The exact parameter interval for the generalized Mathieu inequality (2004)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 24 December 2026; revised 31 December 2026.

## Abstract

We prove that the Mathieu inequality posed by Hari M. Srivastava and Živorad Tomovski in 2004 holds at every positive radius precisely for $\mu\in[\mu_0,2]$, where $\mu_0\in(0,1)$ is the unique root of a Gamma–zeta equation. We also determine the sharp supremum of the quotient of the two sides for every $\mu>0$, including its nonattainment for $\mu\ne1$. The argument uses strict logarithmic concavity of a Gaussian series kernel, obtained by combining Euler–Maclaurin summation, an exact finite integer certificate and a variance estimate. This concavity yields a single crossing of rescaled probability densities and hence strict monotonicity of the quotient in the radius. 

## The historical question

For $\nu>1$ and $r\ge0$ define

$$
S_\nu(r)=2\sum_{n\ge1}\frac{n}{(n^2+r^2)^\nu}.
$$

The classical Mathieu series is $S_2$. Srivastava and Tomovski [p. 12, (4.4)--(4.5)](https://emis.de/ft/20580#page=12) asked whether, for every $\mu,r>0$,

$$
\tag{1}
 S_2(r)^\mu>\tfrac12\Gamma(1+\mu)^2 S_{1+\mu}(r).
$$

Their integral formulation (4.4) is equivalent by their (4.6). They had already settled the case $\mu=2$. Rather than just a counterexample for other parameters, we give the full range of validity. The asymptotic estimate at large radius is known from Paris [Theorem 1](https://doi.org/10.12988/ams.2013.39492) and Gerhold, Hubalek and Tomovski [Eq. (4.2)](https://doi.org/10.7146/math.scand.a-121106); the radial comparison in the interior is the decisive additional ingredient. Srivastava, Mehrez and Tomovski [Theorem 3](https://doi.org/10.7153/jmi-2018-12-13) proved log-convexity in the series parameter and compared $S_{1+\mu}(r)^{1/(1+\mu)}/S_2(r)^{1/2}$ radially in their proof of (3.10). The power quotient in (1) has a different exponent. For broader background see Tomovski, Leškovski and Gerhold [2021 monograph](https://doi.org/10.1007/978-3-030-84817-0).

**Theorem 1**. There exists a unique $\mu_0\in(0,1)$ satisfying

$$
\Gamma(1+\mu_0)^2\zeta(1+2\mu_0)=(2\zeta(3))^{\mu_0}.
$$

For $\mu>0$, inequality (1) holds for all $r>0$ if and only if $\mu_0\le\mu\le2$. More precisely, put

$$
R_\mu(r)=\frac{\Gamma(1+\mu)^2 S_{1+\mu}(r)}{2S_2(r)^\mu}.
$$

It is strictly decreasing in $r>0$ for $0<\mu<1$, strictly increasing for $\mu>1$, and constant at $1/2$ for $\mu=1$. Its sharp supremum over $r>0$ is

$$
\tag{2}
 \sup_{r>0}R_\mu(r)=
 \begin{cases}
 \dfrac{\Gamma(1+\mu)^2\zeta(1+2\mu)}{(2\zeta(3))^\mu},&0<\mu<1,\\[4pt]
 \tfrac12,&\mu=1,\\[2pt]
 \dfrac{\Gamma(1+\mu)^2}{2\mu},&\mu>1.
 \end{cases}
$$

For $\mu\ne1$, the supremum is not attained at positive radius.

## Concavity of the Gaussian kernel

The normalization that makes (1) accessible to a single-crossing argument uses the following kernel.

**Lemma 1**. *The function $A(t)=2t\sum_{n\ge1}n e^{-n^2t}$ is strictly log-concave on $(0,\infty)$.*

*Proof.* The function is positive. All termwise differentiated series below converge locally uniformly, because $\sum n^j e^{-cn^2}$ converges for every fixed integer $j\ge0$ and $c>0$. In particular $A''(t)=2\sum_{n\ge1}f_t(n)$, where $f_t(y)=y^3(ty^2-2)e^{-ty^2}$. We divide the positive half-line into three ranges: small $t$ where summation can be compared with integration, a compact interval where a finite certificate suffices, and large $t$ where the first summand dominates.

*Small $t$: $0<t\le1/2$.* Put $b=\sqrt t$ and $h(y)=(y^5-2y^3)e^{-y^2}$. Then $f_t^{(k)}(y)=b^{k-3}h^{(k)}(by)$ for $k\ge0$. All derivatives are polynomials times Gaussians, integrable on the half-line and vanishing at $+\infty$. The integral of $h$ vanishes by the antiderivative $-y^4e^{-y^2}/2$, so $\int_0^\infty f_t(y)\,dy=0$. Also $f_t(0)=f_t'(0)=0$. The odd derivatives at zero are:

$$
\begin{array}{c|r@{\qquad}c|r}
 j& h^{(j)}(0)&j& h^{(j)}(0)\\\hline
 3&-12&5&360\\
 7&-10080&9&302400\\
 11&-9979200&13&363242880\\
 15&-14529715200&&
\end{array}
$$

We use Euler–Maclaurin summation of order $16$. For a $C^{16}$ function $f$ whose derivatives through order $16$ are integrable on the half-line, vanish at infinity through order $15$, and with $\sum_{n\ge1}|f(n)|<\infty$, it gives

$$
\tag{3}
\begin{gathered}
 \left|2\sum_{n\ge1}f(n)+f(0)-2\int_0^\infty f(y)\,dy
 +2\sum_{j=1}^8\frac{B_{2j}}{(2j)!}f^{(2j-1)}(0)\right|\\
 \le\frac{4\zeta(16)}{(2\pi)^{16}}\int_0^\infty|f^{(16)}(y)|\,dy.
\end{gathered}
$$

Indeed, apply the finite-interval formula on $[0,N]$ with $N$ integer [DLMF Eq. 2.10.1](https://dlmf.nist.gov/2.10.E1), integrating its constant $B_{16}$ remainder term by the fundamental theorem of calculus. Let $N\to\infty$ and use the cosine series of the periodic Bernoulli polynomial [DLMF Eq. 24.8.1](https://dlmf.nist.gov/24.8.E1), whose absolute value is bounded by $2\cdot16!\zeta(16)/(2\pi)^{16}$. Here $B_j$ are the classical Bernoulli numbers. The even-index numbers $B_2,B_4,\ldots,B_{16}$ are respectively

$$
1/6,\;-1/30,\;1/42,\;-1/30,\;5/66,\;-691/2730,\;7/6,\;-3617/510.
$$

Together with the derivatives above, they give the boundary bound

$$
-2\sum_{j=1}^8\frac{B_{2j} f_t^{(2j-1)}(0)}{(2j)!}\le-\frac1{30}:
$$

the $j=2$ term equals $-1/30$, and the remaining terms are nonpositive.

For the remainder, scaling gives $\int_0^\infty|f_t^{(16)}|=t^6\int_0^\infty|h^{(16)}|$. The physicists' Hermite polynomials $H_j$ are defined by $H_j(y)=(-1)^j e^{y^2}(d/dy)^j e^{-y^2}$. The identity

$$
h(y)=\left(\frac{H_5(y)}{32}+\frac{3H_3(y)}8+\frac{3H_1(y)}8\right)e^{-y^2}
$$

follows by expanding the three polynomials. Differentiating sixteen times replaces the indices by $21,19,17$ respectively, with the same coefficients. The classical squared-norm identity for this normalization [DLMF Eq. 18.5.5](https://dlmf.nist.gov/18.5.E5) and [Tables 18.3.1](https://dlmf.nist.gov/18.3.T1), [18.5.1](https://dlmf.nist.gov/18.5.T1) is

$$
\int_{\mathbb R} H_j(y)^2 e^{-y^2}\,dy=\sqrt\pi\,2^j j!.
$$

By Cauchy–Schwarz and $\int_0^\infty e^{-y^2}\,dy\le1$, we have

$$
\left(\int_0^\infty|H_j(y)|e^{-y^2}\,dy\right)^2\le2\cdot2^j j!.
$$

For $j=21,19,17$ the integrals are therefore bounded by $22\cdot10^{12}$, $6\cdot10^{11}$, $2\cdot10^{10}$, respectively (as is checked by squaring). Their weighted sum gives $\int_0^\infty |h^{(16)}|\le920\cdot10^9$. Further, $\zeta(16)\le\zeta(2)\le2$ by comparison with the telescoping series $\sum_{n\ge1}(1/n-1/(n+1))$ after the first term. Since $2\pi>31/5$ and $8\cdot920\cdot10^9/(31/5)^{16}<2$, (3) gives

$$
A''(t)\le-\frac1{30}+2t^6\le-\frac1{480}<0.
$$

*Compact interval: $1/2\le t\le6/5$.* We have

$$
\tag{4}
 \frac{A''(t)}{2e^{-t}}=t-2+\sum_{n\ge2}n^3(n^2t-2)e^{-(n^2-1)t}.
$$

All terms with $n\ge2$ in the sum are nonnegative. For $n\ge6$ they are at most $c_n=(6/5)n^5 e^{-(n^2-1)/2}$. We have $c_6<1/4000$ and $c_{n+1}/c_n\le1/200$ for $n\ge6$. For these inequalities, use $e>2.718$ (from its Taylor sum), $37324800^2<2.718^{35}$ and $e^{n+1/2}\ge e^{6+1/2}>440>200(7/6)^5$. Consequently

$$
\tag{5}
 \sum_{n\ge6}c_n<\frac{1}{1000}.
$$

Only the four terms $n=2,3,4,5$ of (4) remain. Set $D=400$, $M=16$ and $S=10^9$. For nonnegative integers $k$ put

$$
E(k)=1+\left\lfloor\frac{S D^M M!}
 {\displaystyle\sum_{j=0}^M k^j D^{M-j}M!/j!}\right\rfloor.
$$

The denominator is positive and all its terms are integers. The Taylor polynomial for $\exp(k/D)$ proves $E(k)\ge S e^{-k/D}$. On the cell $[i/D,(i+1)/D]$, use the right endpoint for the nonnegative polynomial factor in each summand and the left endpoint for its exponential factor. Thus it suffices to check

$$
\tag{6}
\begin{gathered}
 \sum_{n=2}^5n^3\bigl(n^2(i+1)-2D\bigr)E((n^2-1)i)
       +\frac{DS}{1000}\\
 <(2D-i-1)S,\qquad 200\le i<480,
\end{gathered}
$$

for integer $i$. These are only $280$ integer inequalities. Evaluating the displayed sums and integer quotients, the minimum of the right side minus the left is $3187536763$, at $i=200$. All the individual inequalities are also verified in Lean by kernel computation. The cells cover the entire compact interval, including its endpoints. Equations (4)--(6) therefore give $A''(t)<0$ there.

*Large $t$: $t\ge6/5$.* Under probability weights proportional to $n e^{-t(n^2-1)}$ on positive integers, denote the variance of $n^2$ by $\operatorname{Var}_t(n^2)$. Logarithmic differentiation gives $(\log A)''(t)=-1/t^2+\operatorname{Var}_t(n^2)$. Bound the variance by the second moment about $1$ and bound its normalizing denominator below by the $n=1$ term. Since $t^2e^{-ct}$ decreases for $ct\ge2$, we have

$$
t^2\operatorname{Var}_t(n^2)\le
 \frac{36}{25}\sum_{n\ge2}n(n^2-1)^2e^{-(6/5)(n^2-1)}.
$$

The same integer Taylor bound verifies

$$
\tag{7}
 100\sum_{n=2}^5 36n(n^2-1)^2 E(480(n^2-1))<73\cdot25\cdot S.
$$

The right side exceeds the left by $6540668800$. This bounds the first four terms of the estimate by $73/100$. The tail is at most $(6/5)\sum_{n\ge6}c_n<0.0012$ by (5). Thus $t^2\operatorname{Var}_t(n^2)<1$ and $(\log A)''(t)<0$. Together with $A''<0$ and $A>0$ on the first two ranges, this proves strict log-concavity throughout $(0,\infty)$. □

## Single crossing and sharp parameters

*Proof of Theorem 1.* Write $x=r^2$ and $F(x)=S_2(\sqrt x)$, a positive, strictly decreasing function on $x\ge0$. Define

$$
p_x(s)=A(F(x)s)e^{-xF(x)s},\qquad s>0.
$$

For all $\mu>0$, the Gamma integral of every summand, with summable integrals, gives

$$
\tag{8}
 \int_0^\infty s^{\mu-1}p_x(s)\,ds=
 \frac{\Gamma(1+\mu)S_{1+\mu}(\sqrt x)}{F(x)^\mu}.
$$

In particular each $p_x$ is a probability density, by $\mu=1$. For $0\le x<y$ consider the logarithmic density ratio

$$
G(s)=\frac{\log(p_y(s)/p_x(s))}{s}
 =xF(x)-yF(y) -(F(x)-F(y))
 \frac{\log A(F(x)s)-\log A(F(y)s)}{(F(x)-F(y))s}.
$$

Both endpoints of the secant of $\log A$ increase strictly with $s$. Strict concavity (Lemma 1) makes this secant slope strictly decrease: for $a<b$, $a' < b'$ with $a<a'$ and $b<b'$, first move the right endpoint from $b$ to $b'$, then the left endpoint from $a$ to $a'$. Each strictly decreases the slope. Hence $G$ is strictly increasing. Since $p_x,p_y$ are positive continuous densities of equal mass, $p_y-p_x$ has both signs (it is not identically zero because $G$ is strictly increasing). There is therefore a unique $z>0$ where $G(z)=0$; the density difference is strictly negative before $z$ and positive after $z$. For a continuous strictly increasing weight $w$ with finite absolute moments, subtract $w(z)$ from the weight in the integral of the difference. On both intervals $(w(s)-w(z))(p_y(s)-p_x(s))>0$. Thus the $w$-moment strictly increases; for a strictly decreasing $w$ it strictly decreases. Using $w(s)=s^{\mu-1}$ in (8) yields strict decrease of $R_\mu$ in $r$ for $0<\mu<1$, strict increase for $\mu>1$, and the constant $1/2$ at $\mu=1$.

*The two sharp endpoints.* The series is continuous at $r=0$ by dominated convergence, with $S_\nu(0)=2\zeta(2\nu-1)$. At infinity we provide a direct proof of the known asymptotic limit. The cells $[n^2-n,n^2+n]$ for $n\ge1$ adjoin and cover $[0,\infty)$. The decrements of $u\mapsto(r^2+u)^{-\mu}$ across the cells telescope to $(r^2)^{-\mu}$. For $r>1$ the mean value theorem bounds each decrement between

$$
2\mu n(r^2+n^2)^{-1-\mu}(1+1/r)^{-1-\mu}
 \quad\text{and}\quad
 2\mu n(r^2+n^2)^{-1-\mu}(1-1/r)^{-1-\mu},
$$

because $n/(r^2+n^2)\le1/r$. Summation and rearrangement give

$$
\frac{(1-1/r)^{1+\mu}}\mu\le r^{2\mu}S_{1+\mu}(r)
 \le\frac{(1+1/r)^{1+\mu}}\mu.
$$

Hence $r^{2\mu}S_{1+\mu}(r)\to1/\mu$, including $r^2S_2(r)\to1$. The monotonicity and the two limits give exactly (2), with nonattainment for $\mu\ne1$.

*The parameter interval.* For $0<\mu\le1$ let $L(\mu)$ be the logarithm of the first expression in (2). This is a continuous convex function by log-convexity of $\Gamma$ and $\zeta$ (each follows from Hölder's inequality on its positive integral or series). We have $L(1)=-\log2$ and $L(\mu)\to+\infty$ as $\mu\downarrow0$, since $\zeta(1+2\mu)\to\infty$ by finite harmonic partial sums. Thus there is a zero $\mu_0\in(0,1)$. By convexity $L<0$ between $\mu_0$ and $1$. If there were an earlier nonpositive value, writing $\mu_0$ as a convex combination of that parameter and $1$ would yield $L(\mu_0)<0$. Hence $L>0$ to its left, proving uniqueness and the exact signs.

For $\mu\ge1$ the logarithm of the last expression in (2) is likewise convex: it is $2\log\Gamma(1+\mu)-\log(2\mu)$. Its values at $1,2$ are $-\log2,0$. It is strictly negative on $(1,2)$ by convexity and strictly positive on $(2,\infty)$ by applying convexity to $2$ between $1$ and a putative later nonpositive value. Consequently the supremum in (2) is at most $1$ precisely when $\mu\in[\mu_0,2]$. At both endpoint parameters the supremum is $1$ but is not attained at positive radius. This proves (1) exactly on the stated closed interval. □

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/91deaa6029e9cbabd64503edf9102115a75aa02f/results/analysis/srivastava-tomovski-mathieu-inequality/lean) verifies the theorem, strict log-concavity and integer certificates (6) and (7). Its two explicit classical inputs are Euler–Maclaurin (3) and the physicists' Hermite squared norm, with their hypotheses and applications checked. Earlier formalizations of these ingredients are credited in the [code documentation](lean/README.md).

## AI Usage

OpenAI Dot developed the proof and integer certificate, then formalized the mathematics. This revision presents the matched formal proof with simplified estimates.

## AI Reviewers

Separate AI reviewers checked the question, proof and classical inputs and independently replayed all twenty modules. No human expert review is claimed.

## Revision history

Compared with the [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis/srivastava-tomovski-mathieu-inequality/note.pdf), this revision uses a 280-cell Taylor certificate, a secant comparison, telescoping mean-value cells and ordinary convexity for the parameter signs, matching Lean. The conclusions and sharp constants are unchanged.

## References

- Stefan Gerhold, Friedrich Hubalek, and Živorad Tomovski. Asymptotics of some generalized Mathieu series. *Mathematica Scandinavica* 126(3):424–450, 2020. [DOI](https://doi.org/10.7146/math.scand.a-121106).
- National Institute of Standards and Technology. [NIST Digital Library of Mathematical Functions](https://dlmf.nist.gov/). Release 1.2.9, 2026.
- R. B. Paris. The asymptotic expansion of a generalised Mathieu series. *Applied Mathematical Sciences* 7(125):6209–6216, 2013. [DOI](https://doi.org/10.12988/ams.2013.39492).
- H. M. Srivastava, Khaled Mehrez, and Živorad Tomovski. New inequalities for some generalized Mathieu type series and the Riemann zeta function. *Journal of Mathematical Inequalities* 12(1):163–174, 2018. [DOI](https://doi.org/10.7153/jmi-2018-12-13).
- H. M. Srivastava and Živorad Tomovski. [Some problems and solutions involving Mathieu's series and its generalizations](https://emis.de/ft/20580). *Journal of Inequalities in Pure and Applied Mathematics* 5(2):Article 45, 1–13, 2004.
- Živorad Tomovski, Delčo Leškovski, and Stefan Gerhold. *Generalized Mathieu Series*. Springer, 2021. [DOI](https://doi.org/10.1007/978-3-030-84817-0).
