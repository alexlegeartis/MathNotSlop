::: slopquestion
Do the covariance polynomials in the normal limit theorem equal the directly computed polynomials?
:::

# Uniform centered moments

For $G(n,p)$, set $S_k=\sum_C |C|^k$, summing over components. Fix $0<c<1$, integers $k\ge2,r\ge1$ and $0\le p\le c/n$. Write $M=\binom n2,\ \lambda=Mp$.

::: theorem
**Theorem 1**. *Uniformly as $n$ grows, $$\mathbb E|S_k-\mathbb ES_k|^{2r}\asymp_{c,k,r}\lambda^r+\lambda.$$ The upper bound holds also for any fixed additive component statistic $F=\sum_C f(|C|)$ with polynomially bounded $f$.*
:::

A breadth-first exploration of a component, with any one edge forced absent, is dominated by a branching process with offspring $\operatorname{Bin}(n,p)$: at each step pad the independent trials for new vertices to $n$ using fresh Bernoulli variables. Choose $\theta>0$ with $\delta=\theta-c(e^\theta-1)>0$. Total progeny $T\ge m$ forces the first $m-1$ individuals' offspring sum to be at least $m-1$. Chernoff gives $\Pr(T\ge m)\le e^{-\delta(m-1)}$, since the offspring exponential moment is at most $\exp(c(e^\theta-1))$. Thus all fixed moments of each component size are uniformly bounded. Forcing edge $e$ present instead of absent changes $F$ by either zero (already connected) or $f(a+b)-f(a)-f(b)$, where $a,b$ are the disjoint endpoint component sizes before addition. All fixed absolute moments of this increment $\Delta_e$ are uniformly bounded, by the polynomial bound and the component estimate.

Expose the independent edge bits $B_1,\ldots,B_M$ sequentially. Let $$L_j=\mathbb E(F\mid B_1,\ldots,B_j)-\mathbb EF.$$ The difference $$D_j=L_j-L_{j-1}=(B_j-p)g_j,\qquad
 g_j=\mathbb E(\Delta_j\mid B_1,\ldots,B_{j-1})$$ has predictable $g_j$ with uniformly bounded fixed moments by Jensen. For $2\le l\le2r$, $\mathbb E|B_j-p|^l\le2p$. Expanding the even power and using conditional centering for the linear term and Hölder for the higher terms gives $$\mathbb E|L_j|^{2r}-\mathbb E|L_{j-1}|^{2r}
 \le C p\sum_{l=2}^{2r}(\mathbb E|L_{j-1}|^{2r})^{(2r-l)/(2r)}.$$ Here the uniform moment bound on $g_j$ controls the complementary Hölder factor; no independence of $g_j,L_{j-1}$ is required. Let $s=\|L_M\|_{2r}$. Jensen's inequality for conditional expectations bounds each earlier norm by $s$. Summing yields $$s^{2r}\le C\lambda\sum_{l=2}^{2r}s^{2r-l}.$$ For $s\ge1$, divide by $s^{2r-2}$, obtaining $s^{2r}\le C'\lambda^r$; otherwise $s^{2r}\le C'\lambda$. This proves the upper estimate.

For $f(m)=m^k$, the edge difference is nonnegative and at least $d_k=2^k-2$ if endpoints are disconnected. In the graph missing that edge their connection probability is at most $\sum_{l\ge1}n^{l-1}p^l\le c/[n(1-c)]$ by a simple-path union bound. Hence $\mathbb Eg_j\ge d_k/2$ for large $n$. Martingale orthogonality and Jensen give $\operatorname{Var}S_k=p(1-p)\sum_j\mathbb Eg_j^2\ge C\lambda$. Lyapunov's inequality then yields the $\lambda^r$ lower term. When $\lambda\le1$, the events of zero or one edge have probabilities at least $e^{-2}$ and $e^{-2}\lambda$, respectively. Their values of $S_k$ are $n,n+d_k$; at least one is at distance $d_k/2$ from the mean. This gives the additional lower order $\lambda$. For $\lambda\ge1$ it is already dominated by $\lambda^r$, and at $p=0$ both sides vanish.

# Identifying the polynomials

Use the graph process $p=1-e^{-t}$, and fix $a\in(0,1/2)$, $t=a/n$, $x=(1-a)^{-1}$. The original mean bound (Theorem 3.4) gives $\mathbb ES_k=np_k(x)+O(1)$. Their joint normal limit (Theorem 5.10, with the usual $n$ covariance scaling) gives weak convergence of $n^{-1/2}(S_k-\mathbb ES_k)$ to the Gaussian with covariance $\widehat P_{k,l}(x)$. The fourth-moment estimate just proved bounds each component in $L^4$, so every pairwise product is uniformly integrable by Cauchy--Schwarz. Covariances of the scaled vector therefore converge to those of the Gaussian. Independently Theorem 6.1 of [@jl] gives $$n^{-1}\operatorname{Cov}(S_k,S_l)\longrightarrow
 P_{k,l}(x)=p_{k+l}(x)-p_{k+1}(x)p_{l+1}(x)/x.$$ Hence $\widehat P_{k,l}(x)=P_{k,l}(x)$ for every $x\in(1,2)$; both are polynomials, so this is an identity for every $k,l\ge2$. This proves Conjecture 5.11, using exactly the fixed-subcritical route proposed by the authors. No approximation in the critical regime is needed to identify the polynomials.

# Related work and scope {#related-work-and-scope .unnumbered}

The joint CLT, means, covariance formulas and the special cases checked by Janson and Łuczak [@jl] are their results. The branching domination and edge-exposure martingale are classical; the even-moment argument supplies the uniform integrability needed to identify their polynomials. Our uniform moment constants depend on the fixed subcritical upper bound $c<1$; no new near-critical high-moment claim is made.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the edge-exposure even-moment estimate, sharp sparse lower bounds and covariance-polynomial argument, and drafted the proof. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked the exact conjecture, component tail, forced-edge difference, martingale expansion and polynomial identity.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
