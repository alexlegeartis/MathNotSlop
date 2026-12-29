# Increasing Mortality Hazard Does Not Order Cumulative Optimal Tontine Payouts (2015)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## Problem and scope

[M.A. Milevsky and T.S. Salisbury, *Optimal retirement income tontines*, Insurance: Mathematics and Economics 64 (2015), 91–105, DOI 10.1016/j.insmatheco.2015.05.002](https://doi.org/10.1016/j.insmatheco.2015.05.002) explicitly conjecture, in [Section 3.2, Equation (10), p. 13 of the author manuscript arXiv:1610.10078v1](https://arxiv.org/pdf/1610.10078v1#page=13), that higher risk aversion leads to a smaller cumulative discounted optimal tontine payout at every positive time, specifically when the mortality distribution has increasing hazard. We give a mathematical counterexample to this stipulated increasing-hazard implication. No claim concerns human mortality calibration or financial advice.

Let $n\ge2$ be the number of initial participants, $\gamma>0$ the constant relative risk-aversion parameter, $p(t)$ their common survival probability to time $t$, and $r>0$ the constant discount rate. Participant lifetimes are independent and identically distributed. The source's Equation (7) defines

$$
\begin{aligned}
\theta_{n,\gamma}(p)&=\sum_{j=1}^n\binom{n-1}{j-1}p^{j-1}(1-p)^{n-j}(j/n)^{\gamma-1},\\
\beta_{n,\gamma}(p)&=p\theta_{n,\gamma}(p),\\
f_\gamma(p)&=\beta_{n,\gamma}(p)^{1/\gamma}.
\end{aligned}
$$

Here $j-1$ is the binomial number of other surviving participants conditional on a given participant being alive. The optimal payout rate per invested dollar, by Corollary 3 and Equation (8), is

$$
d_{n,\gamma}(t)=\frac{f_\gamma(p(t))}{\int_0^\infty e^{-rs}f_\gamma(p(s))\,ds}.
$$

The quantity in the conjecture is

$$
\Delta_{n,\gamma}(t)=\int_0^t e^{-rs}d_{n,\gamma}(s)\,ds
=\frac{\int_0^t e^{-rs}f_\gamma(p(s))\,ds}{\int_0^\infty e^{-rs}f_\gamma(p(s))\,ds}. \tag{1}
$$

The conjecture asserts $\gamma_1>\gamma_2\Rightarrow\Delta_{n,\gamma_1}(t)<\Delta_{n,\gamma_2}(t)$ for $t>0$ in particular with increasing hazard. The source already gives an unrestricted-hazard counterexample through a low-hazard lull (p. 31), explicitly noting that its hazard is not monotone. The remaining question here is the increasing-hazard implication.

## Theorem

For every rate $r>0$, there exist a common survival distribution with continuous strictly increasing positive hazard, a fixed finite pool of $n=2^{16}$ participants, and finite $\gamma_1>\gamma_2>1$ and $t>0$ such that

$$
\Delta_{n,\gamma_1}(t)>\Delta_{n,\gamma_2}(t).
$$

## Increasing hazards and limiting payouts

Fix $n=2^{16}$, $c=6/5$, $b=9/10$, and initially use dimensionless time $y$ and discount $\rho=1/1000$. For $g>1$, put

$$
p_g(y)=\exp\left(-gy-\frac{y^2}{2}-\frac{g^2}{2}(y-b)_+^2\right),\quad y\ge0,
$$

where $v_+=\max(v,0)$. This is a legitimate survival law: $p_g(0)=1$, it is positive and strictly decreasing to zero. Its hazard

$$
\mu_g(y)=-\frac{d}{dy}\log p_g(y)=g+y+g^2(y-b)_+
$$

is positive, continuous and strictly increasing. Both risk-aversion parameters at any finite $g$ use this same survival law.

For $a=1$ or $a=c$, set $\gamma=ag$ and

$$
F(y)=\max_{1\le j\le n}(j/n)e^{-jy}.
$$

As $g\to\infty$, we have

$$
f_{ag}(p_g(y))\longrightarrow
\begin{cases}F(y/a),&0\le y\le b,\\0,&y>b.\end{cases}\tag{2}
$$

Indeed the binomial sum for $\beta_{n,ag}$ is

$$
\sum_{j=1}^n\binom{n-1}{j-1}p_g(y)^j(1-p_g(y))^{n-j}(j/n)^{ag-1}.
$$

When $0<y\le b$, $p_g(y)\to0$ and $-\log p_g(y)/g=y+y^2/(2g)\to y$. Taking the $(ag)$-th root of each term yields the limit $(j/n)e^{-jy/a}$. The root of their sum is between the largest root and $n^{1/(ag)}$ times that root; since $n$ is fixed, this gives the claimed maximum. At $y=0$ the formula holds because $\beta_{n,ag}(1)=1=F(0)$.

Since $\gamma\ge1$, the binomial expectation $\theta_{n,\gamma}(p)\le1$. Thus for all $y\ge0$,

$$
0\le f_{ag}(p_g(y))
\le\exp\left(-\frac ya-\frac{y^2}{2ag}-\frac g{2a}(y-b)_+^2\right)
\le e^{-y/a}.
$$

For $y>b$ the middle bound tends to zero. The last bound is integrable over $[0,\infty)$ and independent of $g$. At every finite parameter, the normalizing constant $Z_\gamma=\int_0^\infty e^{-\rho y}f_\gamma(p_g(y))\,dy$ is finite and positive. The optimal CRRA utility is finite as well, since for $d=f_\gamma/Z_\gamma$ its undiscounted integrand equals $\beta_{n,\gamma}(p_g)d^{1-\gamma}/(1-\gamma)=Z_\gamma^{\gamma-1}f_\gamma(p_g)/(1-\gamma)$. Put

$$
N_a=\int_0^b e^{-\rho y}F(y/a)\,dy>0,\qquad
H_a(t)=\frac{\int_0^{\min(t,b)} e^{-\rho y}F(y/a)\,dy}{N_a}.
$$

By dominated convergence in (1), including the exact infinite-time denominator, the cumulative payout with survival law $p_g$ and rate $\rho$ satisfies

$$
\Delta_{n,ag}^{(g)}(t)\to H_a(t)\qquad\text{for every fixed }t\ge0. \tag{3}
$$

## Exact reversal near the cutoff

Write $I(v)=\int_0^vF(y)\,dy$ and $u=b/c=3/4$. For $y\ge\log2$,

$$
F(y)=e^{-y}/n,
$$

because $j\le2^{j-1}$ for every positive integer $j$, whence $j e^{-(j-1)y}\le1$. Also $u>\log2$ as $e^{3/4}>1+3/4+(3/4)^2/2>2$. In particular,

$$
F(b/c)/F(b)=e^{b-u}=e^{3/20}. \tag{4}
$$

For $k=1,\ldots,16$, choose $j=2^k\le n$ in the definition of $F$ on the interval $[2^{-k-1},2^{-k}]\subset[0,u]$. There $jy\le1$, so $nF(y)\ge2^k/e$. The intervals have disjoint interiors. Hence

$$
nI(u)\ge\sum_{k=1}^{16}(2^k/e)2^{-k-1}=8/e>8/3.
$$

On $[u,b]$, the single-survivor formula and $e^{-u}<1/2$ give

$$
n\bigl(I(b)-I(u)\bigr)=\int_u^b e^{-y}\,dy<(b-u)/2=3/40.
$$

It follows that

$$
I(b)/I(u) < 1+9/320=329/320. \tag{5}
$$

On the other hand,

$$
\frac{N_c}{N_1}\ge e^{-\rho b}\frac{\int_0^b F(y/c)\,dy}{\int_0^b F(y)\,dy}
=e^{-\rho b}c\frac{I(u)}{I(b)}.
$$

Since $\rho b+b-u=1509/10000<151/1000$, Taylor's theorem at $x=151/1000$ with positive fourth-order remainder gives

$$
e^{-x}\ge1-x+\frac{x^2}{2}-\frac{x^3}{6}
=\frac{5158960049}{6000000000}>\frac{859}{1000}.
$$

Consequently $ce^{-\rho b-(b-u)}>5154/5000>329/320$. Together with (5), this proves

$$
N_c/N_1>e^{b-u}=F(b/c)/F(b).
$$

By (4), at the right endpoint $y=b$,

$$
\frac{e^{-\rho b}F(b/c)}{N_c}<\frac{e^{-\rho b}F(b)}{N_1}.
$$

The two limiting normalized densities are continuous on $[0,b]$. The strict inequality holds on some interval $[t_*,b]$ with $0<t_*<b$. Since both have total mass one, subtracting the remaining masses yields $H_c(t_*)>H_1(t_*)$. Fix that time. By (3), for every sufficiently large finite $g$,

$$
\Delta_{n,cg}^{(g)}(t_*)>\Delta_{n,g}^{(g)}(t_*).
$$

Here both parameters $cg>g>1$ are finite, the pool size is fixed, and the common mortality hazard is positive, continuous and strictly increasing throughout.

For a prescribed discount $r>0$, use time change $y=(r/\rho)t$ and survival $\widetilde p_g(t)=p_g((r/\rho)t)$. Its hazard is $(r/\rho)\mu_g((r/\rho)t)$, still continuous and strictly increasing. The Jacobian in (1) cancels and the discount becomes $e^{-\rho y}$. The strict comparison persists at $(\rho/r)t_*>0$. This proves the theorem.

## Related work and precise scope

The original source's Lemma 11, Theorem 5, and discussion on p. 31 establish earlier partial comparisons and an unrestricted-hazard negative example, also observing nonmonotonicity of the payout ratio at large risk aversion. That earlier example uses a nonmonotone low-hazard lull. The present construction instead has strictly increasing hazard. Theorem 5 treats risk parameters across 1, a fixed second parameter as the larger tends to infinity, and the initial time interval; Theorem 12 treats a capped payout and a large-pool limit at fixed risk parameters. Our construction takes both risk coefficients large at fixed finite pool size, so does not contradict these results.

The earlier [2014 Society of Actuaries manuscript](https://www.soa.org/globalassets/assets/files/resources/essays-monographs/2014-living-to-100/mono-li14-1a-milevsky.pdf) studies optimal retirement tontines. [Milevsky and Salisbury (2016), DOI 10.1017/asb.2016.19](https://doi.org/10.1017/asb.2016.19) concerns heterogeneous cohorts. We claim only a counterexample to the stipulated universal increasing-hazard comparison, not any assertion about actual retirement products or human mortality distributions.

## AI Usage

OpenAI Dot developed the increasing-hazard construction and mathematical proof.

## AI Reviewers

Two separate OpenAI researchers independently checked the original problem, proof, and scoped prior work. The second review was blind to the first and used the same frozen proof. No human peer review or formal proof-assistant verification is claimed.
