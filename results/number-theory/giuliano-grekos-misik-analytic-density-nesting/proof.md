::: slopquestion
At $\alpha=-1$, find a class with identical analytic and weighted lower and upper density endpoints. Are the analytic density intervals nested for $-1\le\alpha\le\beta$?
:::

For $A\subset\mathbb N$, write $H_\alpha(n)=\sum_{k\le n}k^\alpha$ and $$D_\alpha(n)=\frac{\sum_{k\le n} k^\alpha\mathbf1_A(k)}{H_\alpha(n)},\quad
 \Delta_\alpha(t)=t\sum_{k\ge1} k^\alpha e^{-tH_\alpha(k)}\mathbf1_A(k).$$ Let $\underline d_\alpha,\overline d_\alpha$ denote the lower and upper limits of $D_\alpha$ as $n\to\infty$, and $\underline\delta_\alpha,\overline\delta_\alpha$ those of $\Delta_\alpha$ as $t\downarrow0$.

# Mixture representation

Let $F(x)=\mathbf1_A(\lfloor x\rfloor)$ for $x\ge1$, zero otherwise. For $q=\alpha+1>0$, let $X_{q,a}$ have survival function $e^{-ax^q}$ on $x\ge0$. Then $$\Delta_\alpha(t)=\mathbb EF(X_{q,t/q})+o(1).$$ For $\alpha=-1$ the corresponding expression is $\mathbb EF(e^{L_t})+o(1)$ with $L_t$ exponential of rate $t$. To justify the approximations uniformly in $A$, on cells $[k,k+1)$ for large $k$ the ratios of the discrete weights to their continuous counterparts and of $H_\alpha(k)$ to $x^q/q$ (or $\log x$) tend uniformly to one. Sandwich the density by prefactors $1\pm\epsilon$ and decay parameters $t(1\pm\epsilon)$; their integrated errors are $O(\epsilon)$ because the rescaled density integrals are $1/(1\pm\epsilon)$. Finitely many small cells contribute $O(t)$.

For $0<q<r=\beta+1$, let $\theta=q/r$ and take $Z>0$ with Laplace transform $e^{-s^\theta}$. For completeness, it is the sum of Poisson jumps of intensity $\theta u^{-1-\theta}du/\Gamma(1-\theta)$; large jumps are finite in number, small ones have finite expected sum, and integration by parts gives the stated transform. Hence $X_{q,a}$ is a mixture of $X_{r,a^{1/\theta}Z}$, by equality of survival functions. The random parameter tends to zero almost surely. Boundedness of $F$ implies $$\underline\delta_\beta\le\underline\delta_\alpha
 \le\overline\delta_\alpha\le\overline\delta_\beta.$$ When $\alpha=-1<\beta$, let $E$ be unit exponential independent of $L_t$. The variable $e^{L_t}E^{1/r}$ is a mixture of $X_{r,e^{-rL_t}}$, with parameter tending to zero in probability. Its logarithm is $L_t+(\log E)/r$. The total variation distance of an exponential distribution of rate $t$ and its translate by $v$ is $1-e^{-t|v|}$, so conditioning on $\log E$ and dominated convergence show its distance to $L_t$ tends to zero. This proves the same inequalities at the endpoint.

# Equality criterion

Set $H=H_\alpha$, $H(0)=0$ and let $J(y)=\mathbf1_A(k)$ on $[H(k-1),H(k))$. Define $U(y)=y^{-1}\int_0^yJ(v)\,dv$. At $y=H(n)$, $U=D_\alpha(n)$; because $H(n-1)/H(n)\to1$, the continuous and discrete endpoints agree. Endpoint quadrature and integration by parts give $$\Delta_\alpha(t)=\int_0^\infty u e^{-u} U(u/t)\,du+o(1).$$ For the quadrature, at large $k$, $H(k-1)\ge(1-\epsilon)H(k)$; the difference is bounded by $\int_0^\infty t(e^{-ty}-e^{-ty/(1-\epsilon)})dy=\epsilon$, plus $O(t)$ for initial cells.

For $y'\ge y>0$, $|U(y')-U(y)|\le 1-y/y'\le\log(y'/y)$. Let $d^*=\limsup U$. We claim $\overline\delta_\alpha=d^*$ if and only if there are $y_j\to\infty$ with $U(uy_j)\to d^*$ uniformly on compact subintervals of $(0,\infty)$. Sufficiency follows by dominated convergence at $t_j=1/y_j$. Necessity follows by choosing $t_j\downarrow0$ attaining the analytic upper limit. The integral of the negative part of $d^*-U(u/t_j)$ tends to zero by dominated convergence; hence the positive part also has integral tending to zero. A fixed negative deviation of $U$ on a compact interval would, by log-Lipschitz continuity, persist on a log-interval of fixed length, whose positive Gamma weight is bounded below. This contradicts convergence of the positive deficit. Uniform upper deviations are excluded by the definition of limsup. The lower-endpoint version follows by replacing $J$ with $1-J$.

# Every logarithmic endpoint pair

Fix $0\le a\le b\le1$. Choose increasing $n_j$ with $Y_j=H_{-1}(n_j)$ and $Y_{j+1}/Y_j\to\infty$. On each block of whole cells choose membership with target $c_j=a$ for even $j$ and $b$ for odd $j$, including the next cell if the current selected weighted mass minus target mass is nonpositive, and excluding it otherwise. Because weights are at most one, the block discrepancy remains bounded by one at endpoints and two everywhere. The total discrepancy up to block $j$ is $O(j+1)$. Thus $\liminf U\ge a$ and $\limsup U\le b$. At $y_j=\sqrt{Y_jY_{j+1}}$ the previous blocks are negligible, and $U(uy_j)\to c_j$ uniformly for $u$ in any compact positive interval. Both endpoint equalities follow. This gives a nontrivial class even for $a<b$, and answers both clauses. Earlier regularity results for $\alpha>-1$ are discussed in [@gg08].

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent devised the stable-mixture argument, clock criterion and balanced block construction. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

OpenAI Dot reviewed the source statement, uniform density approximations, endpoint limits, and separation from already answered density questions.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
