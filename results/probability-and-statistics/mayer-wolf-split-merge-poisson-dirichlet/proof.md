## The question

Mayer-Wolf, Zeitouni and Zerner (Mayer-Wolf, Zeitouni, and Zerner 2002, sec. 6, item 7) ask about the two-parameter Poisson--Dirichlet family of Pitman and Yor:

> *"Pitman raised the question, which we have not addressed, of whether there are splitting measures $\sigma$ which would lead to invariant measures from this family."* *[Original question, 2002, p. 24](https://cims.nyu.edu/~zeitouni/pdf/cofra.pdf#page=24)*

The kernel selects two indices independently with probabilities $p_i$ from a ranked mass partition $p$ of total mass one. For distinct indices it merges the selected masses with probability $\beta_m$; for equal indices it splits that mass into proportions $U,1-U$ with probability $\beta_s$, where $U\sim\sigma$ on $(0,1/2]$. Otherwise it holds. We assume $0<\beta_m,\beta_s\le1$.

::: theorem
**Theorem 1**. *For $0\le\alpha<1$, $\theta>-\alpha$, the law $\mathrm{PD}(\alpha,\theta)$ is invariant for this kernel if and only if $\alpha=0$, $\theta=\beta_s/\beta_m$, and $\sigma$ is uniform on $(0,1/2]$. No finite-mass PD law with $\alpha<0$, $\theta=-m\alpha$, $m\in\mathbb N$, is invariant.*
:::

## Stationarity

For integer $k\ge2$ the expected one-step change of $\sum_i p_i^k$ is zero, hence $$\begin{aligned}
 &\beta_s(1-\mathbb E[U^k+(1-U)^k])\mathbb E\sum_i p_i^{k+2}\\
 &=\beta_m\mathbb E\sum_{i\ne j}p_i p_j
             [(p_i+p_j)^k-p_i^k-p_j^k].
\end{aligned}$$ The sum on the right is over ordered pairs. Define rising factorials $(a)_k$ and put $a=1-\alpha$. The sampling formula (Pitman 2006, 1875:(3.6)) gives, for a specified partition of $N$ draws into blocks of sizes $n_1,\dots,n_b$, $$\mathbb E\sum_{i_1,\dots,i_b\ \mathrm{distinct}}
 \prod_jp_{i_j}^{n_j}=
 \frac{\prod_{j=1}^{b-1}(\theta+j\alpha)
              \prod_j(a)_{n_j-1}}{(\theta+1)_{N-1}} .$$ Cancel the common denominator in the balance and expand the binomial. Using $\sum_{\ell=0}^k {k\choose\ell}(a)_\ell(a)_{k-\ell}=(2a)_k$ gives the necessary identity $$1-\mathbb E[U^k+(1-U)^k]
 =\frac{\beta_m}{\beta_s}(\theta+\alpha)
   \frac{(2a)_k-2(a)_k}{(a)_{k+1}} .$$ Dominated convergence makes the left side tend to one. If $\alpha>0$, then $0<a<1$ and $$\frac{(2a)_k}{(a)_{k+1}}
 =\frac{\Gamma(a)\Gamma(k+2a)}
        {\Gamma(2a)\Gamma(k+a+1)}
 \sim\frac{\Gamma(a)}{\Gamma(2a)} k^{-\alpha}\to0 ,$$ a contradiction. For $\alpha=0$ the ratio in the balance is $(k-1)/(k+1)$, hence $\theta=\beta_s/\beta_m$ and $\mathbb E[U^k+(1-U)^k]=2/(k+1)$. Choose $V=U$ or $1-U$ at random with equal probability. All moments of $V$ are those of uniform $[0,1]$, which determine its law by polynomial density. As $U=\min(V,1-V)$, $\sigma$ is uniform. Sufficiency is the established Theorem 3(a) of (Mayer-Wolf, Zeitouni, and Zerner 2002). For $\alpha<0$ there are exactly $m$ positive masses almost surely, but a split creates $m+1$ with probability $\ge\beta_s/m$. This excludes these laws, including the singleton boundary.

## Related Work

The original work proves one-parameter uniform-splitting sufficiency. The Ewens--Pitman formula and family are classical (Pitman 2006; Pitman and Yor 1997). Bertoin (Bertoin 2008) constructs reversible two-parameter laws with a different fragmentation--coalescence process admitting multiple mergers, not the fixed binary kernel. We prove necessity for invariance, not just reversibility. Searches of later literature and recent AI-assisted collections yielded no exact matching necessity theorem for the original kernel; no absolute priority is claimed.

## AI Usage {#ai-usage .unnumbered}

An OpenAI Dot research agent developed the mathematical argument and checked the original question and related literature.

## AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot reviewer checked the proof and its scope, including stationary moment balance, sampling formula, Vandermonde convolution and boundary cases. No human verification or formalization is claimed.

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-bert .csl-entry}
Bertoin, Jean. 2008. "[Two-Parameter Poisson-Dirichlet Measures and Reversible Exchangeable Fragmentation-Coalescence Processes]{.nocase}." *Combinatorics, Probability and Computing* 17: 329--37. <https://doi.org/10.1017/S0963548307008784>.
:::

::: {#ref-kravatskiy2026slop .csl-entry}
Kravatskiy, Alexey, and Ivan Oseledets. 2026. "SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale." <https://mathnotslop.github.io/overview/>.
:::

::: {#ref-mw .csl-entry}
Mayer-Wolf, Eddy, Ofer Zeitouni, and Martin P. W. Zerner. 2002. "[Asymptotics of Certain Coagulation-Fragmentation Processes and Invariant Poisson-Dirichlet Measures]{.nocase}." *Electronic Journal of Probability* 7 (8): 1--25. <https://doi.org/10.1214/EJP.v7-107>.
:::

::: {#ref-pitman .csl-entry}
Pitman, Jim. 2006. *Combinatorial Stochastic Processes*. Vol. 1875. Lecture Notes in Mathematics. Springer.
:::

::: {#ref-py .csl-entry}
Pitman, Jim, and Marc Yor. 1997. "[The two-parameter Poisson-Dirichlet distribution derived from a stable subordinator]{.nocase}." *Annals of Probability* 25: 855--900.
:::
:::
