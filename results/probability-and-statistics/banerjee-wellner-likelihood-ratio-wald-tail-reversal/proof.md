# A heavier far tail for the current-status likelihood-ratio limit (2003)

Alexey Kravatskiy · 29 December 2026

**Abstract.** The limiting null likelihood-ratio statistic $D$ for the current-status model has an exponentially large tail in comparison with the superexponentially decaying tail of the Wald limit $4Z^2$, where $Z$ has Chernoff's distribution. The same lower bound holds for the score limit $T$. This refutes the conjectured stochastic ordering at every sufficiently large threshold.

## Original question

Banerjee and Wellner compared likelihood-ratio, score and Wald tests for the value of a distribution function at a fixed point in the current-status model. Their numerical comparison of the three limiting null laws led to the conjecture:

> Based on these numerical results we conjecture that $D<4Z^2$ (stochastically).

[Banerjee and Wellner, *Score Statistics for Current Status Data: Comparisons with Likelihood Ratio and Wald Statistics*](https://dept.stat.lsa.umich.edu/~moulib/powernov6app.pdf#page=6), author manuscript 4 November 2003, §3 p. 6; repeated in the [2005 article](https://doi.org/10.2202/1557-4679.1001), printed p. 6.

Let $W$ be standard two-sided Brownian motion with $W(0)=0$, meaning that $B_+(s)=W(s)$ and $B_-(s)=W(-s)$, $s\ge0$, are independent standard Brownian motions. Put $X(t)=W(t)+t^2$. Let $G$ be its greatest convex minorant on the whole line, i.e. the pointwise largest convex function bounded above by $X$, and let $g=G'_+$ be its right derivative. On the negative half-line let $g^0$ be the right derivative of the greatest nonincreasing convex minorant; on the positive half-line it is the right derivative of the greatest nondecreasing convex minorant. Thus $g^0(t)\le0$ for $t<0$, and $g^0(t)\ge0$ for $t>0$. Equivalently one truncates the ordinary one-sided convex-minorant slopes at zero in the specified direction. The value at zero is irrelevant.

The quantities in the question are

$$
\begin{aligned}
 T&=\int_{\mathbb R}(g(t)-g^0(t))^2\,dt,\\
 D&=\int_{\mathbb R}(g(t)^2-g^0(t)^2)\,dt,\\
 Z&=\operatorname*{argmin}_{t\in\mathbb R}X(t).
\end{aligned}
$$

The source proves these integrals are finite almost surely and $0\le T\le D$ (2005, Proposition 3.1, p. 6). The minimizer $Z$ is almost surely unique.

**Theorem.** There are positive constants $c,C,x_0$ such that, for every $x\ge x_0$,

$$
 e^{-Cx}\le \Pr(T>x)\le\Pr(D>x),
 \qquad
 \Pr(4Z^2>x)\le Ce^{-c x^{3/2}}.
$$

In particular both $\Pr(D>x)$ and $\Pr(T>x)$ exceed $\Pr(4Z^2>x)$ for every sufficiently large $x$.

The decisive idea is that a large excursion on the negative side can force the unconstrained slope to be positive and large throughout a negative-time interval. The constrained slope there is nonpositive.

## An elementary Brownian estimate

For a standard one-sided Brownian motion $B$, fixed $a,b>0$, and $R\ge1$,

$$
\Pr(\exists s\ge0:\ |B(s)|>aR^2+bs^2)\le C_{a,b}e^{-c_{a,b}R^3}. \tag{1}
$$

Indeed reflection and the Gaussian upper tail estimate yield $\Pr(\sup_{0\le s\le L}|B(s)|>u)\le4e^{-u^2/(2L)}$. On $[0,R]$ take $u=aR^2$, $L=R$. On $[2^jR,2^{j+1}R]$, $j\ge0$, apply the estimate over $[0,2^{j+1}R]$ with threshold $b(2^jR)^2$. This gives $4\exp(-b^2 2^{3j}R^3/4)$. Summation proves (1); applying the result to both Brownian halves with $b<1$ and Borel–Cantelli along integer $R$ establishes the almost-sure superlinear growth of $X$.

## Exponential lower tail

For $R\ge1$, let

$$
\begin{aligned}
A_R&=\left\{\sup_{0\le s\le R/2}|B_-(s)|\le R^2/4\right\},\\
B_R&=\{B_-(R)-B_-(R/2)\le-(17/4)R^2\},\\
C_R&=\{B_+(s)\ge-(R^2+s^2)/2\text{ for all }s\ge0\}.
\end{aligned}
$$

The events are mutually independent: the first two involve disjoint increments of the negative-side Brownian motion and the third involves the independent positive-side motion. The maximum estimate and (1) show $\Pr(A_R),\Pr(C_R)\ge1/2$ for sufficiently large $R$. The increment in $B_R$ is normal with variance $R/2$. For $z\ge0$, integrating the standard Gaussian density over $[z,z+1]$ gives the upper-tail lower bound $(2\pi)^{-1/2}e^{-(z+1)^2/2}$. At $z=(17\sqrt2/4)R^{3/2}$, this and symmetry give some $C_1>0$ such that

$$
\Pr(A_R\cap B_R\cap C_R)\ge e^{-C_1R^3} \tag{2}
$$

for all sufficiently large $R$.

On this event $W(-R)\le-4R^2$. Set $F_R(t)=X(t)-Rt$. Then $F_R(-R)\le-2R^2$. For $-R/2\le t\le0$, $A_R$ gives $F_R(t)\ge-R^2/4$, because $t^2-Rt\ge0$. For $t\ge0$, $C_R$ gives

$$
F_R(t)\ge \tfrac12t^2-Rt-\tfrac12R^2
       =\tfrac12(t-R)^2-R^2\ge-R^2.
$$

By continuity and superlinear growth, $F_R$ has a global minimizer $t_*$, and these strict bounds show $t_*<-R/2$. The affine function $\ell(t)=Rt+F_R(t_*)$ lies below $X$ everywhere and touches it at $t_*$. Therefore $\ell\le G\le X$ and $G(t_*)=\ell(t_*)$. For $t>t_*$, convexity implies

$$
g(t)\ge\frac{G(t)-G(t_*)}{t-t_*}\ge R.
$$

Thus $g(t)\ge R$ on $(-R/2,0)$, while $g^0(t)\le0$ there. It follows that $T\ge\int_{-R/2}^0(g-g^0)^2\,dt\ge R^3/2$. Taking $R=(4x)^{1/3}$ and applying (2), $\Pr(D>x)\ge\Pr(T>x)\ge e^{-4C_1x}$.

## Comparison with the Chernoff square

Groeneboom's classical sharper asymptotics are not needed for this step. If $|Z|>z$, then some $|t|>z$ satisfies $W(t)+t^2\le0$, because $X(0)=0$. On $[2^jz,2^{j+1}z]$ this requires a negative Brownian excursion of size $(2^jz)^2$. Reflection bounds the probability by $2\exp(-2^{3j}z^3/4)$, and likewise on the negative side. Summing gives $\Pr(|Z|>z)\le C_2e^{-c_2z^3}$ for $z\ge1$. With $z=\sqrt{x}/2$ this gives the stated bound on $\Pr(4Z^2>x)$. Since $cx^{3/2}-Cx\to+\infty$, the lower bound for $\Pr(T>x)$ eventually exceeds the upper bound for $\Pr(4Z^2>x)$. This proves the theorem and refutes the stochastic order, which requires the opposite inequality at every threshold. It does not assert a global reverse stochastic order.

## Related Work

The canonical variable $D$ was introduced by [Banerjee and Wellner (2001), Theorem 2.5](https://doi.org/10.1214/aos/1015345959). Their 2003 manuscript and 2005 article supply $T\le D$ and pose the stochastic-order question. The sharper Chernoff tail asymptotic is due to [Groeneboom (1989), Corollary 3.4](https://doi.org/10.1007/BF00343738).

In work on likelihood ratios with competing risks, Rubtsov established the stronger scalar upper-tail estimate $\limsup_{x\to\infty}x^{-1}\log\Pr(D\ge x)\le-5/6$ in his [9 December 2026 preprint, Theorem 1 and §5](https://doi.org/10.5281/zenodo.24986760). The [11 December revision](https://doi.org/10.5281/zenodo.25072390) repeats the bound in Theorem 1 and §6. The proof localizes differences of convex-minorant slopes by joining the minorants along common supporting lines, followed by a small-noise estimate using Schilder's theorem. The lower bound in Rubtsov's comparison is for a distinct statistic over pinned Lipschitz functions, not for scalar $D$ or $T$. Our scalar lower bound supplies the missing direction needed to answer the 2003 stochastic-order question. Combined with Rubtsov's upper estimate, it identifies the exponential order of the tails of $D$ and $T$; no exact rate constant is asserted.

[Gao, Xiong and Zhao (2018)](https://doi.org/10.1214/17-AOS1583) treat moderate deviations for pointwise nonparametric inference under monotonicity, a different statistic and regime.

## AI Usage

OpenAI Dot developed the supporting-line Brownian excursion argument and drafted the mathematical exposition.

## AI Reviewers

A separate OpenAI Dot review independently checked the original 2003 and 2005 statements, the probability and convexity estimates, and the comparison with the earlier Rubtsov preprint.
