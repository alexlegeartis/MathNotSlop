::: slopquestion
Let $p_k(n)$ be the $k$th distinct prime factor of $n$. Determine the limiting distribution of the number of $k$ satisfying $k<\log\log p_k(n)<k+1$, normalized by $\sqrt{\log\log n}$.
:::

The original source [@erdos1979] observes that the unit-window count does not concentrate at a constant multiple of $\sqrt{\log\log n}$ and suggests determining its distribution. We answer that question explicitly. We also prove the two related assertions made by Erdős; Tenenbaum [@tenenbaum2013] noted the absence of a full detailed proof of the shrinking-target criterion. The convergence-case total mass necessarily includes the possible zero count.

# Main theorem

Write $p_1(n)<\cdots<p_{\omega(n)}(n)$ for distinct prime factors. For any nonnegative nonincreasing $\alpha_k\to0$, put $$h_\alpha(n)=\#\{1\le k\le\omega(n):|\log\log p_k(n)-k|<\alpha_k\}.$$ The following also holds with inclusive endpoints.

1.  If $\sum_k \alpha_k/\sqrt{k}<\infty$, then each natural density $\beta_m$ of $\{n:h_\alpha(n)=m\}$, $m\ge0$, exists, and $\sum_{m\ge0}\beta_m=1$. These masses are the probabilities of the corresponding count in the independent Bernoulli prime model.

2.  If the series diverges, then $h_\alpha(n)\to\infty$ in natural density (for each fixed $T$, the density of $h_\alpha(n)\le T$ is zero).

3.  Put $C(n)=\#\{k:k<\log\log p_k(n)<k+1\}$, and $W(n)=\sum_{k:k<\log\log p_k(n)<k+1}k^{-1/2}$. Then, for uniform $n\le x$, equivalently in natural density/distribution, $$\frac{C(n)}{\sqrt{\log\log n}}\ \xrightarrow{\mathrm d}\ |G|,\quad
    \frac{W(n)}{\log\log\log n}\ \xrightarrow{\mathbb P}\ \frac1{\sqrt{2\pi}},
    \qquad G\sim N(0,1).$$ In particular the law in (4) is the half-normal law: its limiting CDF for $z\ge0$ is $2\Phi(z)-1$, and zero for $z<0$.

# Independent-prime model and local estimates

Let $X_p$ be independent Bernoulli random variables with success probability $1/p$. By divergence of the reciprocal prime sum and ordinary Borel--Cantelli, the increasing selected-prime sequence is infinite almost surely; denote its kth member by $P_k$. For all sufficiently large k the target windows $I_k$ are disjoint, ordered sets of primes (strict or inclusive shrinking-target windows with $\alpha_k\le1/4$, or strict one-sided unit windows $(k,k+1)$ in logarithmic coordinates). Write $b_k=\sum_{p\in I_k}1/p$ and $A_k=\{P_k\in I_k\}$. By Mertens's prime harmonic estimate $\sum_{p\le v}p^{-1}=\log\log v+B+O(1/\log v)$, $$b_k=2\alpha_k+O(e^{-k})\quad\text{or}\quad b_k=1+O(e^{-k}),$$ respectively. Endpoints, if included, change the mass by at most two terms $1/p\ll e^{-k}$.

For a finite sum S of independent Bernoulli variables of parameters $a_j$, write $\mu=\sum a_j$, $V=\sum a_j(1-a_j)$. Fourier inversion gives $$\sup_h\Pr(S=h)\ll(1+V)^{-1/2},\qquad
\Pr(S=h)=(1+o(1))(2\pi V)^{-1/2}$$ as $V\to\infty$ uniformly for $h-\mu=O(1)$, with a fixed bound on the latter error. Indeed the centered characteristic function has modulus at most $\exp(-2V\sin^2(t/2))$, since each squared modulus is $1-4a_j(1-a_j)\sin^2(t/2)$. Integration over $[-\pi,\pi]$ proves the bound. On a fixed small t interval the logarithm of each centered factor is $-a_j(1-a_j)t^2/2+O(a_j(1-a_j)|t|^3)$ uniformly in $0\le a_j\le1$ (Taylor expansion and $\mathbb E|X-a_j|^3\le a_j(1-a_j)$). Rescale $t=s/\sqrt V$; dominated convergence with the preceding modulus bound yields the local limit.

For selected primes $p_1\in I_{k_1},\dots,p_r\in I_{k_r}$ with $k_1<\cdots<k_r$, the kth-rank conditions are exactly success at every $p_j$, $k_1-1$ successes among primes before $p_1$, and $k_j-k_{j-1}-1$ successes strictly between $p_{j-1}$ and $p_j$. These are independent conditions on disjoint variables. Mertens gives respective means $k_1+O(1)$, $k_j-k_{j-1}+O(1)$; their variance differs from their mean by at most $\sum_p1/p^2<\infty$. Uniformly over these choices, the exact local probabilities have the upper bound $C/\sqrt{\Delta_j}$, $\Delta_1=k_1,\Delta_j=k_j-k_{j-1}$ for $j\ge2$, and equal $(1+o(1))/\sqrt{2\pi\Delta_j}$ uniformly as the minimum gap tends to infinity. Bounded small gaps use the trivial bound one. Disjoint prime windows ensure $p_1<\cdots<p_r$ even adjacent, and the rank events for different tuples are disjoint. Summing over tuples yields for every fixed $r$ $$\Pr(A_{k_1}\cap\cdots\cap A_{k_r})\ll_r
 \prod_{j=1}^r\frac{b_{k_j}}{\sqrt{\Delta_j}},$$ and asymptotically $(2\pi)^{-r/2}\prod b_{k_j}/\sqrt{\Delta_j}$ as $\min\Delta_j\to\infty$. The latter is a uniform multiplicative estimate whenever the product of masses is positive, and both sides are zero otherwise. Exactly the same estimates hold conditioned on any fixed finite history of the $X_p$'s: the first rank mean and count are changed only by fixed constants, and the later intervals eventually avoid all history primes. In particular eventual upper/lower constants can be chosen absolute (starting index may depend on the conditioning).

# Shrinking windows

Convergence: $\Pr(A_k)\ll(\alpha_k+e^{-k})/\sqrt{k}$ for large k, so the model has finitely many hits almost surely by Borel--Cantelli.

Divergence: let $\gamma_k=\alpha_k+e^{-k}$, nonincreasing, and $S_M=\sum_{k=K}^M\gamma_k/\sqrt{k}$, where K is any sufficiently large starting rank. Then $S_M\to\infty$ and $\mathbb E H_{K,M}\asymp S_M$, $H_{K,M}=\sum_{k=K}^M1_{A_k}$. This follows from the uniform one-event local limit and $\sum b_k/\sqrt k=2\sum\alpha_k/\sqrt{k}+O(1)$; no lower bound for individual ultra-tiny windows is needed. The joint estimate gives $$\mathbb E H_{K,M}^2\ll S_M+\sum_{K\le i<j\le M}
\frac{\gamma_i\gamma_j}{\sqrt{i}\sqrt{j-i}}\ll_K S_M^2+S_M.$$ For $i\le j/2$ the double sum is $O(S_M^2)$. For $i<j<2i$, monotonicity bounds the sum over j for a fixed i by $C\gamma_i^2$, since $\sum_{h\le i}h^{-1/2}\le2\sqrt i$. Taking the cumulative $S_i$, for $i\ge2K$ we have $S_i\ge c\gamma_i\sqrt i$; the initial finite block contributes only a fixed constant. Hence $\sum_{i\ge2K}\gamma_i^2\ll\sum_i S_i(S_i-S_{i-1})\le S_M^2$. The leading constant in the second-moment bound can be absolute for all fixed K as M tends to infinity; finite terms are negligible. Paley--Zygmund implies a fixed positive lower bound for the probability of at least any prescribed number of hits in the tail starting at K. Equivalently $E=\{\sum_{k\ge1}1_{A_k}=\infty\}$ has probability at least an absolute $c>0$. The entire argument remains valid conditioned on each assignment of any fixed finite set of initial Bernoulli variables (as shown above), so every conditional probability of E on these finite-history sigma fields is at least c. By the martingale convergence theorem these probabilities tend almost surely to $1_E$, proving $\Pr(E)=1$. We do not merely assume a tail zero-one law: changing the first few selected primes can shift all ranks.

# Unit-window count

Now use the windows $I_k=\{p:k<\log\log p<k+1\}$, and put $C_M=\sum_{k=1}^M1_{A_k}$. For each fixed positive integer r, the factorial moment is $r!\sum_{k_1<\cdots<k_r\le M}\Pr(\cap_j A_{k_j})$. With the previous estimates and $b_k\to1$, division by $M^{r/2}$ gives the limit $$\frac{r!}{(2\pi)^{r/2}}\int_{d_j>0,\,\sum_{j=1}^r d_j\le1}\prod_j d_j^{-1/2}\,d\mathbf{d}
=\frac{r!}{2^{r/2}\Gamma(1+r/2)}.$$ For rigor, first restrict every discrete gap $\Delta_j\ge\varepsilon M$, where the joint asymptotic is uniform and the Riemann sum ordinary. The omitted terms are $O_r(\sqrt\varepsilon M^{r/2})$ before normalization, since a small gap contributes at most $2\sqrt{\varepsilon M}$ to the sum of inverse square roots and each other gap at most $2\sqrt M$, dropping the constraint on the total. The analogous continuous bound tends to zero; then let $\varepsilon\downarrow0$. The Dirichlet integral is $\Gamma(1/2)^r/\Gamma(1+r/2)$ (including a slack variable of exponent 1). The normalized ordinary moments have the same limits since lower factorial powers are $O_r(M^{j/2})$, $j<r$. By gamma duplication these are the moments of $|G|$, whose moment generating function is finite for all real t and which is moment determinate. The method of moments gives $C_M/\sqrt M\Rightarrow|G|$.

# Weighted unit-window count

Let $W_M=\sum_{k\le M}k^{-1/2}1_{A_k}$, $c=(2\pi)^{-1/2}$. Its expectation is $(c+o(1))\log M$. The diagonal terms of its second moment are bounded by $\sum k^{-1}\Pr(A_k)\ll1$. We show $\limsup\mathbb EW_M^2/(\log M)^2\le c^2$, which with the mean proves variance $o((\log M)^2$). Fix $\delta\in(0,1/2)$ and a large threshold J for the uniform joint asymptotic. For $J\le i\le\delta j$ and $j-i\ge J$, the weighted probability is at most $$(1+o_J(1))c^2 [i\sqrt{j(j-i)}]^{-1}
\le (1+o_J(1))(1-\delta)^{-1/2}c^2/(ij).$$ The sum of terms with $i<J$ or $j-i<J$ is $O_J(\log M)$ using the joint bound, since for fixed i and large j the term is $O_i(1/j)$, and a bounded gap with large i contributes $O_J(i^{-3/2})$. For $\delta j<i<j$, the same bound gives an inner sum $\ll(\delta j\sqrt j)^{-1}\sum_{h\le j}h^{-1/2}\ll_\delta1/j$, hence $O_\delta(\log M)$ total. The far terms occur twice in the second moment and $2\sum_{i<j\le M}1/(ij)\le(\log M+O(1))^2$. Send $M\to\infty$, $J\to\infty$, then $\delta\downarrow0$; the asserted limsup follows. Chebyshev gives $W_M/\log M\to c$ in probability.

# Transfer to integer densities

Let $L=\log\log x$, $u=L^{1/4}$, $y=x^{1/u}$. Tenenbaum's total-variation version of the Kubilius model, quoted as Lemma 2.1 on p. 6 of Kevin Ford, \*Joint Poisson distribution of prime factors in sets\* (2022) [@ford2022], says the joint law of $(v_p(n):p\le y)$ for uniform integer $n\le x$ and independent geometric variables with probabilities $(1-1/p)p^{-a}$ differs by $O_\varepsilon(u^{-u}+x^{-1+\varepsilon})=o(1)$ in total variation. Projecting each exponent to its nonzero indicator gives the required Bernoulli comparison. Hence every statistic using only selected primes $\le y$, even one with an x-dependent cutoff, transfers with error o(1) in distribution.

Discarding actual hits with $p>y$ has probability $o(1)$, uniformly for the windows considered. Indeed $\log\log p>L-\log u$, while $\log\log p\le L$; since the window offset is bounded (by 1 for all sufficiently large ranks), the rank k lies between $L-\log u-O(1)$ and $L+O(1)$. The total number of prime factors larger than y is at most u, because their product is at most x, so $L-\log u-O(1)\le\omega(n)\le L+u+O(1)$. The Erdős--Kac theorem implies this event has probability o(1), since $u+\log u=o(\sqrt L)$ and the limiting Gaussian law has no atom at zero. Finitely many small fixed ranks cannot hit primes $>y$ once y is large.

For shrinking windows, the model count of hits with $P_k\le y$ increases monotonically to the full count as $y\to\infty$. It therefore converges almost surely to the finite count in the convergence case, and to infinity in the divergence case. Transferring via total variation and the discarded-large-hit bound proves the natural-density assertions. In convergence, the limiting probabilities are nonnegative and total one, including zero.

For unit windows, all complete windows with $k+1<L-\log u$ are below y and only ranks $k<L-\log u$ can hit below y. Their model count thus differs from $C_{\lfloor L\rfloor}$ by at most $O(1+\log u)$, which is $o(\sqrt L)$. Similarly their weighted count differs from $W_{\lfloor L\rfloor}$ by at most $O((1+\log u)/\sqrt L)=o(1)$. Transfer and discard large hits gives the stated limits with L and $\log L$ in the denominators. Finally, $n\ge\sqrt x$ except on a set of probability $O(x^{-1/2})$; then $|\log\log n-\log\log x|\le\log 2$. Thus replacing the cutoff-based denominators with those involving n itself does not change either limit (finitely many n where logarithms are undefined are irrelevant). This proves the theorem.

# AI Usage {#ai-usage .unnumbered}

Research led by OpenAI Dot; mathematical derivation and drafting by the research agent. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent mathematical and primary-source audit by OpenAI Dot passed on 27 December 2026. No human peer review or Lean formalization is claimed.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
