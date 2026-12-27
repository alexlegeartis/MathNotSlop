::: slopquestion
Do arbitrary nonconstant polynomial transformations of nonstationary FARIMA$(0,d,0)$ processes, $1/2<d<1$, remain LM$(d)$ in the asymptotic sense of Section 3, under suitable moment conditions?
:::

Let $Y_t=\sum_{i\ge0}a_i\epsilon_{t-i}$ with $a_i=(d-1)_i/i!$ and iid centered innovations of variance one. The Type-I level is $X_t=X_0+\sum_{j=1}^tY_j$. For a polynomial $P$ of degree $m\ge1$ assume $\mathbb E|\epsilon|^{2m}<\infty$ and initially take $X_0$ deterministic. Put $D_t=P(X_t)-P(X_{t-1})$. We prove $$\sup_{h\ge0}|\operatorname{Corr}(D_n,D_{n+h})
    -\operatorname{Corr}(Y_n,Y_{n+h})|=O(n^{1-2d}).$$ In particular the fixed-lag limit is exactly the one used in the authors' square case. Higher polynomial increments need not have stationary variance.

# Cumulant cancellation

For $\ell^2$ coefficients $c$, let $L(c)=\sum_j c_j\epsilon_j$. The finite-order moment-partition identity gives $\mathbb E|L(c)|^{2m}\le C\|c\|_2^{2m}$: singleton cumulant blocks vanish and each size $b\ge2$ block is bounded by $|\kappa_b(\epsilon)|\|c\|_2^b$. Apply the same estimate to tails to justify countable sums in $L^{2m}$. Independence and multilinearity give $$\kappa(L(c_1),\ldots,L(c_b))
 =\kappa_b(\epsilon)\sum_j\prod_i c_i(j).$$ The sum is absolutely convergent by Cauchy--Schwarz on two factors and supremum bounds on the rest.

Write $S_t=L(c_t)$, $Y_t=S_t-S_{t-1}=L(a_t)$, and suppose $\|c_t\|_\infty,\|a_t\|_1\le C$ and $s_t=\|c_t\|_2\to\infty$. Set $U_t=S_t/s_t$, $s_*=\min(s_n,s_l)\ge1$. In a block with $p$ level factors and $q$ increments at times $n,l$, its cumulant is $O(s_*^{-(p-2)})$ if $q=0,p\ge2$, by Cauchy--Schwarz, and $O(s_*^{-p})$ if $q\ge1,p+q\ge2$, using one $\ell^1$ increment. All singleton means vanish. Write $\rho=\mathbb E U_nU_l$, $\gamma=\mathbb E Y_nY_l$. For $r=m-1$ let $M_r(\rho)=\mathbb E Z^rW^r$ for a standard Gaussian pair of correlation $\rho$. Pairing gives a bounded Lipschitz polynomial on $[-1,1]$ with $M_r(1)=(2r-1)!!$ (take $M_0=1$).

We claim $$\mathbb E[U_n^rY_n U_l^rY_l]=\gamma M_r(\rho)+O(s_*^{-2}).$$ The main contribution pairs the two increments and pairs all remaining levels. If increments share a block with at least two levels, it costs $s_*^{-2}$. If they share a block with one, the remaining level count is odd and another odd block of size at least three costs a further factor $s_*^{-1}$. If they occupy separate blocks each contains a level. Finally if the increment pair is pure but level-only blocks are not all pairs, their even total implies either a block of size at least four or two odd blocks of size at least three. Every other contribution is thus $O(s_*^{-2})$. Likewise a product with an odd number of levels has expectation $O(s_*^{-1})$, and the expectation of $U_t^rY_t$ is $O(s_t^{-1})$. These estimates use moments only through degree $2m$ and are uniform in the lag.

# Polynomial increments

Absorb deterministic $X_0$ in $P$. The case $m=1$ is exact. For $m\ge2$ and leading coefficient $p_m\ne0$, binomial expansion gives $$\begin{split}
 \frac{D_t}{mp_ms_t^r}
 &=U_t^rY_t+s_t^{-1}U_t^{r-1}
 \left(\frac{(m-1)p_{m-1}}{mp_m}Y_t-\frac r2Y_t^2\right)+R_t,\\
 \|R_t\|_2&=O(s_t^{-2}).
\end{split}$$ Every omitted term has total degree at most $m$, normalized coefficient $O(s_t^{-2})$, and bounded $L^2$ norm by the mixed moment bounds. A cross product of leading and first correction terms has odd level count before the explicit factor $s_t^{-1}$ and hence expectation $O(s_*^{-2})$; all remainder products have the same bound by Cauchy--Schwarz. The product of means is also $O(s_*^{-2})$. Consequently, with increment variances bounded below, division by standard deviations yields $$\operatorname{Corr}(D_n,D_l)
 =\operatorname{Corr}(Y_n,Y_l)\frac{M_r(\rho)}{M_r(1)}
 +O(s_*^{-2}).$$

# FARIMA specialization

Write $a=d-1\in(-1/2,0)$ and $H=d-1/2$. The coefficients $a_i=(a)_i/i!$ are absolutely summable, so level coefficients are uniformly bounded. Gauss's hypergeometric summation gives the classical autocovariance $$\gamma_h=\frac{\Gamma(1-2a)}{\Gamma(1-a)\Gamma(a)}
 \frac{\Gamma(h+a)}{\Gamma(h+1-a)} .$$ Indeed $\sum_j a_ja_{j+h}$ is $(a)_h/h!$ times the Gauss hypergeometric series with numerator parameters $a,a+h$ and denominator parameter $h+1$ at one; its excess $1-2a$ is positive. Thus $\gamma_0>0$, $\gamma_h\sim-c h^{2H-2}$ for $h\ge1$, with $c>0$. Absolute summability and $\sum a_i=0$ imply $\sum_{h\in\mathbb Z}\gamma_h=0$. Hence $$V_t=s_t^2=-2t\sum_{h\ge t}\gamma_h-2\sum_{1\le h<t}h\gamma_h
 \sim \frac{c}{H(1-2H)}t^{2H}.$$ Stationary increments give $$1-\rho_{n,n+h}=\frac{V_h-(s_{n+h}-s_n)^2}{2s_ns_{n+h}}
 \le\frac{V_h}{2s_ns_{n+h}}.$$ Because $|\gamma_h|V_h=O((1+h)^{4H-2})=O(1)$ and $M_r$ is Lipschitz, the error from replacing its ratio by one is uniformly $O(n^{-2H})$. The previous remainder has the same order. This proves the claimed limit and uniform rate. It yields the variance equivalent $$\operatorname{Var}D_t\sim m^2p_m^2\gamma_0(2m-3)!!\,V_t^{m-1}.$$ Here $(-1)!!=1$ for degree one. For random $X_0$ of finite $2m$ moment, even dependent, expansion of the terms containing $X_0$ gives a normalized $L^2$ change $O(s_t^{-1})$ by Hölder, since such terms contain at least one increment and at most $m-2$ factors of $S_t$. Thus the same uniform convergence holds with $O(n^{-H})$ error. This answers exactly the asymptotic memory question; the earlier square results [@sang; @dg] are special cases.

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent derived the general parity-based cumulant estimate and uniform-lag specialization. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

OpenAI Dot checked the cumulant partition suppression, normalization and moment requirements, fractional covariance formula and growth estimates.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
