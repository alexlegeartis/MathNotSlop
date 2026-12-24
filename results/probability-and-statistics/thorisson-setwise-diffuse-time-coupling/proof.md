# Proof

# Characterization

Let $\mu,\nu$ be probability laws on $E^{\mathbb N}$ with its product sigma-field, $S$ the left shift, and $\mu_j=S_*^j\mu$. A sequence of probability mass functions $w_N$ on $\mathbb N_0$ is diffuse if $\max_j w_N(j)\to0$.

::: theorem
**Theorem 1**. *The following are equivalent:*

1.  *$\mu_j(A)\to\nu(A)$ for every measurable $A$.*

2.  *For every diffuse sequence $w_N$, $\|\sum_j w_N(j)\mu_j-\nu\|_{\rm TV}\to0$.*

3.  *For every diffuse sequence $w_N$, there exist couplings of $X_N\sim\mu$, $R_N\sim w_N$ independent of $X_N$, and $Y_N\sim\nu$ with a measurable success event of probability tending to one on which $S^{R_N}X_N=Y_N$.*

*It suffices in the second and third conditions to use uniform laws on the first $N$ terms of each strictly increasing subsequence. The limit $\nu$ is stationary.*
:::

This answers Problem 3.2 of Thorisson [@thor §3]: ordinary contiguous Cesàro averaging was already known, whereas all diffuse sampling characterizes setwise convergence.

# Proof

Stationarity follows by testing $S^{-1}A$ in condition 1. Decompose $\mu_j=f_j\nu+\rho_j$ with $\rho_j\perp\nu$. Their singular supports have a countable null union $B$; hence $\rho_j(E^{\mathbb N})\le\mu_j(B)\to0$. Given $\delta>0$, fix $K$ with $\mu_K=f\nu+\rho$, $\rho(E^{\mathbb N})\le\delta$. A diffuse row places vanishing mass on $j<K$, so remove and renormalize this prefix. Let $T$ be the positive, mass-preserving transfer operator on $L^1(\nu)$ defined by $S_*(h\nu)=(Th)\nu$; $T1=1$.

With $\mathcal F_n$ the $\nu$-completion of $S^{-n}\mathcal F$, the conditional expectation identity $(T^nh)\circ S^n=\mathbb E_\nu[h\mid\mathcal F_n]$ follows by testing inverse images of measurable sets. The fields decrease. Write $\bar f=\mathbb E[f\mid\cap_n\mathcal F_n]$. Reverse martingale convergence gives $\|T^nf-T^n\bar f\|_1\to0$. Let $g=\min(\bar f,M)$, $m=\int g\,d\nu$. For $i\le j$, $$\int T^ig\,T^jg\,d\nu=\int g\,T^{j-i}g\,d\nu.$$ Indeed, compose both factors with $S^i$ and use $g$ measurable with respect to $\mathcal F_i$ and the conditional expectation identity. Since $T^hf\nu\le\mu_{K+h}$, setwise convergence and $\|T^hf-T^h\bar f\|_1\to0$ imply $\limsup_{h\to\infty}\int gT^hg\,d\nu\le \int g\,d\nu=m$.

For a diffuse row $v_N$ on the shifted indices, put $A_Nh=\sum_n v_N(n)T^nh$. In the expansion of $\|A_Ng\|_2^2$, pairs with $|i-j|\le L$ have total weight at most $(2L+1)\max v_N$ and correlations at most $M^2$. For large $L$ all remaining correlations are at most $m+\epsilon$. Thus $\limsup_N\|A_Ng\|_2^2\le m$, and $\int A_Ng=m$ gives $\limsup_N\|A_Ng-1\|_1\le\sqrt{1-m}$. The diffuse averaging of $T^n(f-\bar f)$ tends to zero in norm, while $\|A_N(\bar f-g)\|_1=\int f-m$. Adding the singular remainder costs at most $\delta$. Sending $M\to\infty$ and then $\delta\to0$ proves condition 2.

Conversely, if condition 1 fails, some event has discrepancy of one sign bounded away from zero along a strictly increasing subsequence. Uniform sampling among its first $N$ indices contradicts 2. For 2 to 3, sample $X_N,R_N$ independently and set $Z=S^{R_N}X_N$ with law $\alpha$. The common measure $\eta=\alpha\wedge\nu$ has mass $1-d_{\rm TV}(\alpha,\nu)$. Accept with probability $(d\eta/d\alpha)(Z)$ and set $Y_N=Z$ on acceptance; otherwise use an independent draw from the normalized residual of $\nu$. This gives the required measurable success event without assuming measurability of the diagonal. The reverse implication is the coupling inequality tested on each measurable event.

# Why a fixed coupled pair need not suffice

Let $E=\{-1,1\}^{\mathbb Z}$, $\lambda$ fair product measure, $\theta$ the bilateral shift, and take the entire deterministic trajectory beginning at $y$ of law $(1+\epsilon y_0)\lambda$, $0<\epsilon\le1$. The stationary trajectory starts from $\lambda$. Their shifted path laws have initial densities $1+\epsilon y_{-j}$ and $1$; finite-coordinate approximation shows setwise convergence, but total variation stays $\epsilon/2$. This also proves that a common pair of trajectories cannot yield success at diffuse times: almost surely at most one time matches the stationary starting state, and that matching index (when it exists) has a tight distribution. Hence the probability of success tends to zero for any diffuse marginal. The negative answer to Problem 3.1 has also been claimed in [@zer]; this example is included to illuminate the new characterization, not as a priority claim. Problem 3.3 is separate.

#### AI Usage.

OpenAI Dot derived the diffuse-weight transfer-operator argument and coupling.

#### AI Reviewers.

Independent mathematical and primary-source review checked the tail, singular-part, and coupling arguments.
