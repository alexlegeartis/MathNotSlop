# Original question

Fix $0\le\alpha<1$, $\theta>-\alpha$ and $0<\epsilon<1$. Let $V_i$ be independent beta variables with parameters $1-\alpha,\theta+i\alpha$. Put $R_0=1$, $R_i=\prod_{j\le i}(1-V_j)$, $P_i=R_{i-1}V_i$, and $\tau=\min\{i\ge1:R_i<\epsilon\}$. The authors ask:

> “We have left as open problem for future research the study of the conditional distribution of the stick-breaking frequencies given the stopping time.” *Arbel, De Blasi and Prünster (2018), p. 16 (Arbel, De Blasi, and Prünster 2018); 2019, p. 1216 (Arbel, De Blasi, and Prünster 2019).*

They describe the case $\alpha=0$ by using uniform order statistics for a Poisson process. Their approximate positive-discount sampler draws an asymptotic truncation index and then unconditioned frequencies; it is not the conditional law at the given index.



**Theorem 1**. *For every $m\ge1$, the conditional law of $(P_1,\ldots,P_m,R_m)$ given $\tau=m$ admits the exact sampler below. It uses a positive discrete mixture with an explicit truncation bound and a rejection correction with acceptance probability at least $\epsilon^{\alpha/2}$, uniformly in $m$.*



# Logarithmic gaps

Set $t=-\log\epsilon$, $d=1-\alpha$, $\beta_i=\theta+i\alpha$ and $Y_i=-\log(1-V_i)$. The density of $Y_i$ on $(0,\infty)$ is $$\frac{e^{-\beta_i y}(1-e^{-y})^{-\alpha}}{B(d,\beta_i)}.$$ Every finite $m$ has $\mathbb P(\tau=m)>0$. For $m=1$, the answer is the beta draw $1-V_1$ truncated to $(0,e^{-t})$. Suppose $m>1$ and put $$N=m-1,\qquad D=Nd,\qquad \gamma_i=\beta_m-\beta_i.$$ For a prefix $y=(y_1,\ldots,y_N)>0$ of sum below $t$, put $r=t-\sum_i y_i$, and set $h(r)=e^{\beta_m r}\mathbb P(Y_m>r)$. Since gaps are positive, the only other condition is $Y_m>r$. Thus the prefix density is proportional to $b(y)F(y)$, where $$\begin{aligned}
 b(y)&=h(r)\exp\left(\sum_{i=1}^{N}\gamma_i y_i\right)
                    \prod_{i=1}^N y_i^{d-1},\\
 F(y)&=\prod_{i=1}^N\left(\frac{y_i}{1-e^{-y_i}}\right)^\alpha .
\end{aligned}$$ The fixed factor $e^{-\beta_m t}$ was omitted. The inequalities $$e^{-y/2}y\le1-e^{-y}\le y$$ follow from $2\sinh(y/2)\ge y$ and $e^{-y}\ge1-y$. It follows that $1\le F(y)\le e^{\alpha t/2}$. Once a proposal from the law proportional to $b$ is available, accept it with probability $e^{-\alpha t/2}F(y)$. Given the accepted prefix, draw $1-V_m$ from $\mathrm{Beta}(\beta_m,d)$ truncated to $(0,e^{-r})$. Then $P_i=e^{-\sum_{j<i}Y_j}(1-e^{-Y_i})$ and $R_m=e^{-\sum_{j\le m}Y_j}$. Further sticks retain their independent original laws.

# The proposal mixture

For $k\ge0$, define $$C_k=[z^k]\prod_{i=1}^N(1-\gamma_i z)^{-d},
 \qquad
 I_a(t)=\int_0^t h(r)(t-r)^{a-1}\,dr,\qquad
 w_k=\frac{C_k I_{D+k}(t)}{\Gamma(D+k)} .$$ All weights are nonnegative and $w_0>0$. Generate the proposal by:

1.  Draw $K=k$ with probabilities proportional to $w_k$.

2.  Given $K=k$, draw nonnegative integers $k_1,\ldots,k_N$ adding to $k$, with weight $\prod_i (d)^{\overline{k_i}}\gamma_i^{k_i}/k_i!$, normalized by $C_k$. Here $(d)^{\overline j}$ is the rising factorial, and $0^0=1$.

3.  Independently of these integers given $K$, draw $r\in(0,t)$ with density proportional to $h(r)(t-r)^{D+k-1}$. With independent $Q\sim\mathrm{Dirichlet}(d+k_1,\ldots,d+k_N)$, set $y_i=(t-r)Q_i$. When $N=1$, $Q_1=1$.

To verify the rule, expand $e^{\sum\gamma_i y_i}$ into its nonnegative multivariate Taylor series. At fixed $r$, the term indexed by the $k_i$ has a simplex integral equal to $$(t-r)^{D+k-1}\frac{\prod_i \Gamma(d+k_i)}{\Gamma(D+k)}
                      \prod_i\frac{\gamma_i^{k_i}}{k_i!}.$$ The Jacobian for $y_i=(t-r)Q_i$ is $(t-r)^{N-1}$ in the simplex and slack coordinates. The common factor $\Gamma(d)^N$ drops out and summation over $\sum k_i=k$ gives the displayed mixture. The integer composition can be sampled by successive finite coefficient convolutions.

# Certified draws

Put $z_*=t\max_i\gamma_i$. Grouping the Taylor series by total degree shows that $w_k/w_0$ is the expectation of $(\sum_i\gamma_i y_i)^k/k!$ under the degree-zero proposal law. In particular $$\mathbb P(K>L)\le\sum_{k>L}\frac{z_*^k}{k!}.$$ For $L\ge e^2z_*$ the right-hand side is at most $e^{-L}/(e-1)$ since $k!\ge(k/e)^k$. This certifies a finite support approximation. It also permits exact inverse transform for $K$: refine the finite weight evaluations and the remaining-tail bound until the independent uniform variate is separated from the relevant countably many CDF boundaries.

The incomplete beta integral evaluates $h$ at any specified $r$. Moreover $h$ is positive, nonincreasing and at most one, as seen by integrating the nonnegative binomial series: $$h(r)=\frac{1}{B(d,\beta_m)}\sum_{j\ge0}
       \frac{(\alpha)^{\overline j}}{j!(\beta_m+j)}e^{-jr},
 \qquad h(0)=1.$$ The substitution $r=t(1-u^{1/a})$ gives $$I_a(t)=\frac{t^a}{a}\int_0^1 h\big(t(1-u^{1/a})\big)\,du .$$ The integrand is monotone and bounded by one; its upper and lower uniform Riemann sums with $J$ intervals differ by at most $1/J$. Thus all the weights admit arbitrary-precision enclosures from one-dimensional calculations. For the slack draw, simply propose uniform $u$ under this substitution and accept with $h(r)$.

For fixed $t,\alpha,\theta$ the slack rejection step also has an acceptance lower bound uniform in $m\ge2$ and $k\ge0$. The proposal has $\mathbb E r=t/(D+k+1)$, so with probability at least $1/2$, $r\le 2t/(D+k+1)$. On this event $\beta_mr\le C_0$ for a fixed $C_0$, because $D=(m-1)(1-\alpha)$. The inequality $(1-e^{-y})^{-\alpha}\ge y^{d-1}$ gives $$h(r)\ge\mathbb P(Y_m>r)
   \ge \frac{\Gamma(\beta_m+d)}{\Gamma(\beta_m)\beta_m^d}
                   \mathbb P(G>C_0),
 \qquad G\sim\mathrm{Gamma}(d,1).$$ The gamma ratio is bounded below for $\beta_m\ge\beta_2>0$ by continuity and its limit one at infinity. Together with the outer correction, neither rejection bound relies on the probability of drawing the specified index in the original sequential simulation. These are acceptance bounds, not a runtime comparison.

For $\alpha=0$, all $\gamma_i=0$, $K=0$, $h=F=1$, and the gaps and slack divided by $t$ are the spacings of $m-1$ uniform order statistics. The terminal overshoot is exponential by memorylessness. This is precisely the case already described by the original authors.

# Related Work

Arbel, De Blasi and Prünster (Arbel, De Blasi, and Prünster 2019) derived the asymptotic law of the index and used it for numerical approximation. A later finite two-parameter Poisson–Dirichlet approximation (Zhang and Dassios 2024) uses a different truncation construction. Our result concerns the conditional stick frequencies for their exact residual threshold and each specified actual index, not an asymptotic or faster implementation of a sampler.

# AI Usage

OpenAI Dot developed the positive log-gap factorization, the simplex mixture and its finite tail enclosure, and the acceptance bounds for the conditional sampler.

# AI Reviewers

An independent OpenAI Dot pass checked the exact original asks, the conditional density and rejection factor, the simplex Jacobian and coefficient normalization, the scalar quadrature bound and the beta terminal draw.





Arbel, Julyan, Pierpaolo De Blasi, and Igor Prünster. 2018. “Stochastic Approximations to the Pitman–Yor Process.” <https://arxiv.org/pdf/1806.10867v1#page=16>.





———. 2019. “Stochastic Approximations to the Pitman–Yor Process.” *Bayesian Analysis* 14 (4): 1201–19. <https://doi.org/10.1214/18-BA1127>.





Zhang, Junyi, and Angelos Dassios. 2024. “Truncated Two-Parameter Poisson–Dirichlet Approximation for Pitman–Yor Process Hierarchical Models.” *Scandinavian Journal of Statistics* 51 (2): 590–611. <https://doi.org/10.1111/sjos.12688>.




