## Question and result

For $0<\epsilon<\pi$, set $J=[-\pi+\epsilon,\pi-\epsilon]$. Ash and Ganzburg (Ash and Ganzburg 1999), p. 216, ask for the best constants or at least good estimates for the pairs $(\ell^\infty,L^p[J])$ and $(\ell^q,L^p[J])$. We use their unnormalized Lebesgue integral convention and real coefficient vector $c(T)=(a_0,a_1,\ldots,a_n,b_1,\ldots,b_n)$ for $T(x)=a_0+\sum_{k=1}^n(a_k\cos kx+b_k\sin kx)$. Write $s=\sin(\epsilon/2)$, $r=(1-s)/(1+s)$, $\rho=1/r$, and $$c_p=\left(\frac1{2\pi}\int_{-\pi}^\pi |2\cos\phi|^p\,d\phi\right)^{1/p},
 \qquad A_p=\frac{[2\pi(1-r)\sqrt r]^{-1/p}}{c_p},$$ with $c_\infty=2$, $A_\infty=1/2$. Define $$B_q=\sqrt{\frac s\pi}\left(\frac{\sqrt\pi}{2\sqrt{qs}}\right)^{1/q}
 \quad(q<\infty),\qquad B_\infty=\sqrt{s/\pi}.$$

::: theorem
**Theorem 1**. *For fixed $\epsilon,p,q$, as $n\to\infty$, $$K_{n,p,q}:=\sup_{T\ne0}\frac{\|c(T)\|_q}{\|T\|_{L^p(J)}}
 \sim 2 A_p B_q\rho^n n^{-1/2+1/(2q)}.$$ The reciprocal gives the sharp asymptotic minimum of the function norm with unit coefficient norm.*
:::

## Endpoint evaluation

Put $m=s^2$, $h=1-s^2$, $a=m-h=-\cos\epsilon$, and $C_n(x)=\mathcal T_n((m-\cos x)/h)$ with $\mathcal T_n$ the Chebyshev polynomial of degree $n$. Its norm on $J$ is one and it has $2n+1$ alternating extrema $x_j$ in $J$ including both endpoints. The trigonometric cardinal functions $$L_j(x)=\prod_{i\ne j}\frac{\sin((x-x_i)/2)}{\sin((x_j-x_i)/2)}$$ have degree $n$ and interpolate. On the complementary arc $x\in(\pi-\epsilon,\pi+\epsilon)$, each $L_j$ has sign $(-1)^j$ and $C_n=\sum_j|L_j|$. Hence $|T(x)|\le\|T\|_{L^\infty(J)}C_n(x)$ there, and $E_{n,\infty}:=\sup |T(\pi)|/\|T\|_\infty=C_n(\pi)=(\rho^n+\rho^{-n})/2$.

For finite $p$ it suffices to maximize evaluation among even real polynomials $P(\cos x)$, since taking the even part preserves evaluation and does not increase norm. Substitute $t=m+h\cos\theta$. Then $$\|P(\cos x)\|_{L^p(J)}^p=\int_{-\pi}^\pi |P(m+h\cos\theta)|^p W(\theta)d\theta,
\quad W(\theta)=\sqrt r\frac{|1+e^{i\theta}|}{|1+re^{i\theta}|}.$$ The polynomials $R_n(z)=z^nP(m+(h/2)(z+z^{-1}))$ are reciprocal. Put $D(z)=r^{1/(2p)}((1+z)/(1+rz))^{1/p}$, analytic and nonvanishing inside the disk with branch positive on the real diameter. Then $H_n=DR_n$ has boundary $H^p$ norm equal to the restricted norm, and $T(\pi)=(-r)^{-n}R_n(-r)$.

::: lemma
**Lemma 1**. *For a normalized sequence $\|H_n\|_p\le1$ with $R_n\to B$ locally analytically, $c_p\|DB\|_p\le1$. Such locally convergent subsequences exist.*
:::

Hardy evaluation bounds give the normal family, and Fatou on circles gives $DB\in H^p$. To prove the strengthened bound, write $A_n(\theta)=P_n(m+h\cos\theta)$, a real even trigonometric polynomial, and use the two-torus measures $$\eta_n=W(\theta)d\theta\,\delta_{n\theta\bmod 2\pi}(d\phi),\qquad
\nu_n=A_n(\theta)\eta_n.$$ Equidistribution by Fourier approximation yields $\eta_n\rightharpoonup\eta=W(\theta)d\theta\,d\phi/(2\pi)$. The signed measures $\nu_n$ have bounded variation. Passing to a subsequence, $\nu_n\rightharpoonup\nu$. For $p>1$, Hölder implies $d\nu=Vd\eta$ with $\|V\|_{L^p(\eta)}\le1$; for $p=1$ retain $\|\nu\|_{TV}\le1$.

Test against $\chi(\theta)e^{ik\phi}$, with $\chi$ smooth and supported away from $\pi$. For $|k|\ge2$, all resulting Fourier frequencies of $A_n$ are separated from zero by at least $n$, so the integrals tend to zero: $\chi W$ has rapidly decaying coefficients and $A_n$ has polynomially bounded coefficients. The latter follows from $|H_n(z)|\le C(1-|z|)^{-1/p}$ and $|D(z)|\ge c(1-|z|)^{1/p}$, which by Cauchy yield the bound $O((j+1)^{2/p})$ on the $j$th coefficient of $R_n$, uniformly in $n$. For $k=1$, $A_n e^{in\theta}=R_n(e^{i\theta})$ converges in distributions against $\chi W$ to $B$ by the same coefficient bound and local analytic convergence. On the support of $\chi$ this boundary distribution is the usual local $L^p$ function (since $DB\in H^p$ and $D$ is nonzero there). For $k=-1$ obtain the conjugate. Fourier uniqueness then gives, locally away from $\pi$, $$d\nu=d\xi(\theta)\frac{d\phi}{2\pi}
 +2\operatorname{Re}(e^{-i\phi}B(e^{i\theta}))\,d\eta,$$ where $\xi$ is the zeroth marginal. Write its absolutely continuous part as $a(\theta)W(\theta)d\theta$; its singular part when $p=1$ cannot cancel the displayed density. The average in $\phi$ of $|a+2\operatorname{Re}(e^{-i\phi}B)|^p$ is an even convex function of real $a$, hence at least $c_p^p|B|^p$. Exhausting the circle away from $\pi$ proves the lemma, for $p=1$ using total variation.

Sharp disk evaluation gives $|H(-r)|\le[2\pi(1-r^2)]^{-1/p}\|H\|_p$; equality uses $H(z)$ proportional to $(1+rz)^{-2/p}$, by disk automorphism and the mean inequality at zero. Since $D(-r)=r^{1/(2p)}(1+r)^{-1/p}$, the lemma gives $\limsup\rho^{-n}E_{n,p}\le A_p$. For the converse choose a fixed real polynomial $B$, and $A_n(\theta)=2\operatorname{Re}(e^{-in\theta}B(e^{i\theta}))$ for $n>\deg B$. It corresponds to an even polynomial of degree $n$ and has norm converging by equidistribution to $c_p\|DB\|_p$ and reciprocal limit $B$. The extremizer $B_*\propto[(1+rz)(1+z)]^{-1/p}$ can be approximated by real polynomials in this weighted norm and at $-r$: first radially dilate by $R<1$ and use dominated convergence with $|1+z|/|1+Rz|\le R^{-1/2}$ on the circle, then approximate the dilation uniformly by Taylor polynomials. Thus $E_{n,p}\sim A_p\rho^n$ for every $p$.

## Uniform rank-one profile

For arbitrary normalized real $T$, decompose $T(x)=P(\cos x)+\sin x\,Q(\cos x)$, with degrees $n,n-1$. Both parts have restricted norm at most one. In the above change of variables the odd weight is comparable to $|1-z|^p|1+z|$ on the circle. Hence the reciprocal polynomials multiplied respectively by $D$ and $(1-z)(1+z)^{1/p}$ have bounded Hardy norms. For $p=\infty$ the factors are respectively $1$ and $1-z$. On compact interior subdisks the reciprocal polynomials and their derivatives are uniformly bounded.

Write $x=\pi+y$, $v(y)=(m+\cos y)/h$, $\rho(y)=v(y)+\sqrt{v(y)^2-1}$ for small $|y|$. The small real Joukowski root is $-1/\rho(y)$ and $$\log\rho(y)=\log\rho-y^2/(4s)+O(y^4).$$ It varies by $O(y^2)$. The even reciprocal polynomial thus varies by $O(y^2)$, and the odd term carries $\sin(\pi+y)=O(y)$. With $F=T-T(\pi)C_n/C_n(\pi)$ the Hardy bounds and $C_n(\pi+y)=(\rho(y)^n+\rho(y)^{-n})/2$ give $$|F(\pi+y)|\le C\rho^n e^{-cn y^2}(|y|+\tau^{-n})$$ for some $\tau>1$ and a fixed small neighborhood. Outside it the growth is exponentially smaller. Indeed Markov's inequality on $[a,1]$ bounds the sup norms of $P,Q$ by polynomial factors in $n$ when the weighted norms are at most one: a polynomial remains at least half its maximum on an interval of length $c/n^2$; the even weight is bounded below, and the odd weight is bounded below by $c(1-t)^{(p-1)/2}$. Thus $\|T\|_\infty(J)$ is polynomially bounded, and the interpolation envelope applies outside $J$ where $\rho(y)$ has its unique maximum at zero. This gives $\|F\|_1=O(\rho^n/n)$ and $\|F\|_2=O(\rho^n n^{-3/4})$ on the full circle. Coefficients are bounded by the $L^1$ norm individually and by Parseval in $\ell^2$. For $q\le2$ use the dimension $2n+1$; for $q\ge2$ interpolate $\ell^2,\ell^\infty$. In both cases $$\|c(F)\|_q=o(\rho^n n^{-1/2+1/(2q)})$$ uniformly over all normalized polynomials.

Compare $C_n$ to the periodic Gaussian $$G_n(x)=\tfrac12\rho^n\sum_{j\in\mathbb Z}e^{-n(x-\pi-2\pi j)^2/(4s)}.$$ Taylor expansion of $\log\rho(y)$ gives local error $O(\rho^n n y^4 e^{-cn y^2})$ and exponentially small errors away from the peak. Therefore the full-circle $L^1,L^2$ errors are $O(\rho^n n^{-3/2})$ and $O(\rho^n n^{-5/4})$. The Gaussian coefficients for $k\ge1$ are $a_k=(-1)^k\rho^n\sqrt{s/(\pi n)}e^{-s k^2/n}$, with $a_0$ half the prefactor and all sine coefficients zero. Riemann summation of their $q$th powers up to $n$, or maximization for $q=\infty$, yields $\|c(C_n)\|_q\sim B_q\rho^n n^{-1/2+1/(2q)}$ (the coefficient errors are negligible by the same norm estimates). The rank-one formula implies $$K_{n,p,q}=\frac{E_{n,p}}{C_n(\pi)}\|c(C_n)\|_q
 +o(\rho^n n^{-1/2+1/(2q)}).$$ For the lower bound choose an endpoint-maximizing normalized $T$, which exists by finite-dimensional compactness. The main theorem follows.

## Eventual exact sup-norm extremizer

For fixed $\epsilon$, let $\mu_n$ be the probability density proportional to $C_n(\pi+y)$ on $|y|<\epsilon$, with mass $M_n=\int C_n(\pi+y)dy\sim\rho^n\sqrt{\pi s/n}$. The law of $\sqrt n y$ converges in total variation to $N(0,2s)$, with convergence of second moments, by the Gaussian bounds. Thus $\mathbb E(1-\cos y)\sim s/n$. Uniformly over $2\le k\le n$, $\mathbb E(1-|\cos ky|)\ge 2s/n$ eventually: when $k\le\delta\sqrt n$ use the Taylor lower bound on a large fixed scaled window and truncated second moments; when $k\ge\delta\sqrt n$ use $1-|\cos u|\ge\sin^2u/2$ and the uniform total-variation Gaussian comparison. Likewise $\mathbb E(1-|\sin ky|)$ is bounded away from zero uniformly using $\cos^2u/2$. The interpolation envelope gives all $|a_k|\le (M_n/\pi)\mathbb E|\cos ky|+O(1)$ and sine analogues. The constant coefficient has only half that prefactor; $|a_1(C_n)|\ge (M_n/\pi)\mathbb E\cos y-O(1)$. Thus only $a_1$ can maximize, eventually.

For its exact optimum, the nodal product is proportional to $V(x)=\sin(x/2)(a-\cos x)\mathcal U_{n-1}((m-\cos x)/h)$, where $\mathcal U$ is the second-kind Chebyshev polynomial. Then $L_j=V/[2V'(x_j)\sin((x-x_j)/2)]$. On $J$, $|V'|\le Cn^3$ by Markov, and at the nodes $|V'(x_j)|\ge c n^{-3}$: at $0,\pm(\pi-\epsilon)$ use $|\mathcal U_{n-1}(\pm1)|=n$, and at interior roots $\cos(k\pi/n)$ use $|\mathcal U'|=n/\sin^2(k\pi/n)$ and the endpoint distances of orders at least $n^{-2}$ in the cosine variable. Consequently $|L_j|\le Cn^6$ on $J$. On the central window $|y|\le c/\sqrt n$ one has $|V(\pi+y)|\ge c'\rho^n$ by the second-kind formula, giving $|L_j|\ge c''\rho^n/n^3$ uniformly. Since $L_j$ has fixed sign $(-1)^j$ on the complementary arc, the integral $\int L_j(x)\cos x\,dx$ has sign $(-1)^{j+1}$: the central window contributes at least $c\rho^n n^{-7/2}$ in magnitude while all potentially opposite contributions on $J$ are polynomial and on the far complement exponentially smaller. Interpolation now shows the $a_1$ optimum requires all alternating node values, giving the unique normalized real maximizers $\pm C_n$. No exact optimizer is claimed at all small degrees.

## Related work and scope

The 1997 antecedent (Ash, Wang, and Weinberg 1997) posed the coefficient norm problem near zero. Classical Chebyshev interpolation, Hardy-space evaluation and exterior extremal theory (Widom 1969) underlie the proof. In particular the case $p=q=2$ of the exponential conditioning is known from Slepian's prolate analysis (Slepian 1978); we do not claim that special case is new. The additional argument treats all real coefficient norms with sharp constants, including $p=1,\infty$, and the eventual exact sup-norm optimizer. We answer the second historical problem's request for estimates, but not its neighboring exact finite-degree question in full.

## AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the two-scale Hardy endpoint argument, the uniform Gaussian coefficient profile and eventual exact interpolation optimizer; source and prior-literature checks were performed.

## AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot reviewer independently checked the normalization, singular-measure endpoint, Hardy evaluation, Gaussian coefficient limits and exact optimizer. No proof-assistant or human verification is claimed.

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-ag .csl-entry}
Ash, J. Marshall, and Michael Ganzburg. 1999. "An Extremal Problem for Trigonometric Polynomials." *Proceedings of the American Mathematical Society* 127: 211--16. <https://doi.org/10.1090/S0002-9939-99-04481-0>.
:::

::: {#ref-aww .csl-entry}
Ash, J. Marshall, G. Wang, and D. Weinberg. 1997. "A Cantor--Lebesgue Theorem with Variable Coefficients." *Proceedings of the American Mathematical Society* 125: 219--28. <https://doi.org/10.1090/S0002-9939-97-03568-5>.
:::

::: {#ref-kravatskiy2026slop .csl-entry}
Kravatskiy, Alexey, and Ivan Oseledets. 2026. "SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale." <https://mathnotslop.github.io/overview/>.
:::

::: {#ref-slepian .csl-entry}
Slepian, David. 1978. "Prolate Spheroidal Wave Functions, Fourier Analysis, and Uncertainty---v: The Discrete Case." *Bell System Technical Journal* 57: 1371--1429. <https://doi.org/10.1002/j.1538-7305.1978.tb02104.x>.
:::

::: {#ref-widom .csl-entry}
Widom, Harold. 1969. "Extremal Polynomials Associated with a System of Curves in the Complex Plane." *Advances in Mathematics* 3: 127--232. <https://doi.org/10.1016/0001-8708(69)90005-X>.
:::
:::
