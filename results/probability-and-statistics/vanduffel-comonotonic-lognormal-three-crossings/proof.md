# Three crossings of comonotonic bounds for lognormal sums (2005)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## Abstract

For a sum of dependent lognormal random variables arising from a savings plan, we exhibit two examples in which the distribution functions of its comonotonic upper and conditional lower bounds cross exactly three times. The first example has three terms and uses conditioning on the total logarithmic return. The second has only two terms but uses a different, positive linear conditioning variable. Thus both proposed extensions of the single-crossing property in Vanduffel's 2005 thesis fail.

## Original question

Consider a savings plan consisting of investments of one unit at each of successive dates, with independent normally distributed logarithmic returns. Vanduffel ([2005 thesis, Section 2.6, p. 26](https://pure.uva.nl/ws/files/3812508/30594_Phdthesis_StevenVanduffel.pdf#page=47)) studies the two-term value

$$
S_2=e^{Y_1+Y_2}+e^{Y_2},\qquad Y_1,Y_2\ \text{i.i.d. }N(\mu,\sigma^2).
$$

The lower bound is $S_2^l=\mathbb E[S_2\mid\Lambda]$, where $\Lambda=aY_1+Y_2$ for a suitable $a$, and the upper bound $S_2^c$ replaces the two summands by comonotonic random variables with the same respective marginal distributions. For $a=1$, the thesis establishes that the distribution functions of $S_2^l$ and $S_2^c$ cross exactly once. It asks whether this remains true

> if the sum of lognormals involves more than 2 terms and/or if we consider other suitable choices for $\Lambda$.

The exact question follows Eqs. (2.45)–(2.46) in the thesis, defended on 27 January 2005. It concerns crossings of the two bounds, not of either bound with the actual distribution of $S_2$.

[Kaas, Dhaene and Goovaerts (2000), Section 4.3, p. 159](https://doi.org/10.1016/S0167-6687(00)00060-3) had already given the two-term conditional and comonotonic formulas for $\mu=0$, $\sigma=1$, $a=1$. They also noted that convex order alone does not force a single crossing (Section 7). Our examples concern the specific lognormal structure and the exact two alternatives posed in the thesis.

## Common quantile representation

Let $Y_1,\ldots,Y_n$ be independent $N(\mu,\sigma^2)$ random variables, and let $Z_i$ be the sum of the $i$ latest returns, $1\le i\le n$. Then $\mathbb E[Z_i]=i\mu$, $\operatorname{Cov}(Z_i,Z_j)=\sigma^2\min(i,j)$, and $S_n=\sum_{i=1}^n e^{Z_i}$. Let $\Lambda$ be a nonconstant linear combination of returns, and write

$$
W=\frac{\Lambda-\mathbb E[\Lambda]}{\sqrt{\operatorname{Var}(\Lambda)}},
\qquad b_i=\frac{\operatorname{Cov}(Z_i,W)}{\sigma}.
$$

Suppose all $b_i>0$. By Gaussian regression, $Z_i=i\mu+b_i\sigma W+R_i$, with $R_i$ centered Gaussian of variance $\sigma^2(i-b_i^2)$ and independent of $W$. Therefore the actual conditional lower bound $S_n^l=\mathbb E[S_n\mid\Lambda]$ equals $L(W)$, where

$$
L(z)=\sum_{i=1}^n\exp\left(i\mu+\tfrac12(i-b_i^2)\sigma^2+b_i\sigma z\right).
$$

The comonotonic upper bound has law $C(W)$, where

$$
C(z)=\sum_{i=1}^n\exp(i\mu+\sqrt i\,\sigma z).
$$

These standard formulas and the convex-order inequalities $S_n^l\le_{\mathrm{cx}}S_n\le_{\mathrm{cx}}S_n^c$ are discussed by [Kaas et al. (2000)](https://doi.org/10.1016/S0167-6687(00)00060-3), [Dhaene et al. (2002), theory](https://doi.org/10.1016/S0167-6687(02)00134-8) and [applications](https://doi.org/10.1016/S0167-6687(02)00135-X), and [Vanduffel (2005)](https://pure.uva.nl/ws/files/3812508/30594_Phdthesis_StevenVanduffel.pdf). In particular the conditional expectations of the summands are strictly increasing functions of the same $W$, so they are comonotonic.

Both $C$ and $L$ are continuous strictly increasing bijections from $\mathbb R$ onto $(0,\infty)$. If $F_c$ and $F_l$ denote the corresponding distribution functions and $\Phi$ the standard normal distribution function, then

$$
F_c(L(z))=\Phi(C^{-1}(L(z))),\qquad F_l(L(z))=\Phi(z).
$$

Thus $\operatorname{sign}(F_c(L(z))-F_l(L(z)))=\operatorname{sign}(L(z)-C(z))$. The positive intersections of the distribution functions are in bijection with the real zeros of $C-L$, and sign changes correspond to crossings. Trivial equality at nonpositive arguments is not counted.

If $b_i<\sqrt i$, the difference between the exponents in the $i$th summands of $C$ and $L$, divided by $\sigma^2$, is

$$
(\sqrt i-b_i)\left(\frac z\sigma-\frac{\sqrt i+b_i}{2}\right).
$$

For $b_i=\sqrt i$, the two summands coincide. This pairwise localization of the possible crossings is already contained in [Vanduffel et al. (2003), Eqs. (23), (26) of the 2002 manuscript](https://jandhaene.org/wp-content/uploads/2025/10/2003-vanduffel-dhaene-goovaerts-kaas.pdf#page=8). We use it together with explicit sign changes.

**Lemma.** A nonzero real exponential polynomial with $m$ distinct real exponents and nonzero coefficients has at most $m-1$ distinct real zeros.

*Proof.* For $m=1$ the result holds. Divide a polynomial $\sum_{j=1}^m c_j e^{\lambda_j z}$, with $\lambda_1<\cdots<\lambda_m$, by $e^{\lambda_1 z}$. Its derivative is a polynomial with $m-1$ distinct exponents and nonzero coefficients, so by induction it has at most $m-2$ distinct zeros. Rolle's theorem would give at least $m-1$ derivative zeros if the original polynomial had $m$ distinct zeros. $\square$

## Three terms with total-return conditioning

**Theorem.** For three independent $N(-50,100)$ returns, take $\Lambda=Z_3=Y_1+Y_2+Y_3$. The distribution functions of $S_3^l$ and $S_3^c$ have exactly three crossings in $(0,\infty)$.

*Proof.* Here $b_i=i/\sqrt3$. The terms with $i=3$ in $C$ and $L$ coincide. Write $z=10u$ and divide $C(10u)-L(10u)$ by the positive factor $\exp(100(u-\tfrac12))$. The result is

$$
\begin{aligned}
D_3(u)={}&1-\exp\left(100\left[(1/\sqrt3-1)u+\tfrac13\right]\right)\\
&+\exp\left(100\left[(\sqrt2-1)u-\tfrac12\right]\right)\\
&-\exp\left(100\left[(2/\sqrt3-1)u-\tfrac16\right]\right).
\end{aligned}
$$

We will use

$$
\frac{1732}{1000}<\sqrt3<\frac{1733}{1000},
\qquad \sqrt2<\frac{1415}{1000},
$$

all verified by squaring.

At $u=0$, both uncancelled summands of $C$ are strictly smaller than their counterparts in $L$, so $D_3(0)<0$.

At $u=9/10$, the first and last negative exponential terms have exponents divided by $100$ strictly below $-0.046$ and $-0.027$, respectively, by the lower bound on $\sqrt3$. Thus each exponential is less than $1/2$; even dropping the positive middle exponential leaves $D_3(9/10)>0$.

At $u=6/5$, the positive middle exponential has exponent divided by $100$ strictly below $-0.002$ using the upper bound on $\sqrt2$, and the last negative exponential has exponent divided by $100$ strictly above $0.018$ using the upper bound on $\sqrt3$. The former is less than $1$, and the latter is greater than $e^{1.8}>2$. Dropping the other negative term gives $D_3(6/5)<0$.

At $u=3/2$, both uncancelled terms of $C$ exceed their counterparts in $L$, since $1+1/\sqrt3<3$ and $\sqrt2+2/\sqrt3<3$. Thus $D_3(3/2)>0$.

These alternating signs give at least three distinct sign-changing zeros. Before division, the uncancelled difference is a four-term exponential polynomial with distinct slopes proportional to $1/\sqrt3,1,2/\sqrt3,\sqrt2$. The lemma gives at most three real zeros. Hence there are exactly three, all crossings of the distribution functions by the quantile representation. $\square$

## Two terms with another positive linear conditioning variable

**Theorem.** For two independent $N(-48,100)$ returns, take $\Lambda=\tfrac{12}{5}Y_1+Y_2$. The distribution functions of $S_2^l$ and $S_2^c$ have exactly three crossings in $(0,\infty)$.

*Proof.* Since $Z_1=Y_2$ and $Z_2=Y_1+Y_2$, we have $\sqrt{\operatorname{Var}(\Lambda)}=13\sigma/5$ and

$$
b_1=5/13,\qquad b_2=17/13.
$$

Both are positive, with $b_1<1$ and $b_2<\sqrt2$. Also

$$
\tfrac12(1-b_1^2)=72/169,\qquad
\tfrac12(2-b_2^2)=49/338.
$$

Writing $z=10u$ and dividing $C(10u)-L(10u)$ by $\exp(-48+100u)$ gives

$$
\begin{aligned}
D_2(u)={}&1-\exp\left(100\left[\tfrac{72}{169}-\tfrac8{13}u\right]\right)\\
&+\exp\left(100\left[-\tfrac{12}{25}+(\sqrt2-1)u\right]\right)\\
&-\exp\left(100\left[-\tfrac{12}{25}+\tfrac{49}{338}+\tfrac4{13}u\right]\right).
\end{aligned}
$$

At $u=0$, both summands of $C$ are smaller than the corresponding summands of $L$, hence $D_2(0)<0$.

At $u=1$, the first negative exponent divided by $100$ is $-32/169<-0.18$, and the last is $-231/8450<-0.027$. Each exponential is less than $1/2$, so dropping the middle positive exponential shows that $D_2(1)>0$.

At $u=23/20$, the middle exponent divided by $100$ is strictly less than $-11/4000<-0.002$ by $\sqrt2<1415/1000$. The last is $159/8450>0.018$. As above, the middle exponential is less than $1$, and the last is greater than $2$. Thus $D_2(23/20)<0$.

At $u=3/2$, both summands have positive differences by the pairwise thresholds, since $1+5/13<3$ and $\sqrt2+17/13<3$. Consequently $D_2(3/2)>0$.

The alternating signs give at least three distinct sign-changing zeros. The four slopes of the exponential polynomial are distinct, proportional to $5/13,1,17/13,\sqrt2$. The lemma again gives at most three distinct zeros, so the associated distribution functions have exactly three crossings. $\square$

## Scope and relation to earlier work

The first example uses total logarithmic return conditioning, which extends the original $a=1$ choice to three terms. The second uses a positive linear conditioning variable in exactly the family considered in the source. Both have large but finite volatility, allowed by the unrestricted question; their mean one-period gross returns are $1$ and $e^2$, respectively. Both proposed extensions of the single-crossing property therefore fail. The results do not assert that a variance-maximizing choice of conditioning has multiple crossings, or that three is the largest possible number for general sums.

[Vanduffel et al. (2003)](https://doi.org/10.1016/j.insmatheco.2003.08.008) obtained the localization of possible crossings but not uniqueness. The [2008 paper of Vanduffel et al., Section 4, p. 12 of the author manuscript](https://jandhaene.org/wp-content/uploads/2025/10/2008-vanduffel-shang-henrard-dhaene-valdez.pdf#page=12) explicitly recalls the unresolved discrete uniqueness question and also raises the continuous version. Its numerical example of multiple crossings concerns a conditional lower bound compared with the true distribution of a continuous perpetuity, not the two comonotonic bounds compared here. The present result addresses the discrete question only.

## AI Usage

OpenAI Dot developed the two counterexamples, verified the sign inequalities, and prepared the exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original question, the mathematical proof, including exact rational sign bounds, and relevant prior work.

## References

[Full bibliography](refs.bib).
