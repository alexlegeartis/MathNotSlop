# Question and statement

For $Pg f(x)=g(x)\int_0^x f(t)\,dt$, Martín-Reyes and Ortega [@mr98 p. 1740] discuss the general $1\le q<p$ weak-type characterization and solve monotone cases. The 2010 survey [@survey Section 2, p. 101] explicitly asks for a characterization with arbitrary $g$. García García and Ortega Salvador [@recent] discuss this range and give further special-case conditions.

Fix $p>1$ and $0<q<p$. Let $g,u,v$ be nonnegative measurable finite-a.e. functions, $\mu=u\,dx$, $p'=p/(p-1)$ and $r=pq/(p-q)$. Put $$V(x)=\int_0^x v^{1-p'},\quad I_k=\{2^k\le V(x)<2^{k+1}\},\quad k\in\mathbb Z.$$ Interpret a zero weight raised to a negative power as infinity. Let $A_k=2^{k/p'}g$ on $I_k$, $D_k(t)=\mu(\{x\in I_k:A_k(x)>t\})$, and define $$\Phi(x)=\sup_{0<t<A_k(x)}tD_k(t)^{1/p}\qquad(x\in I_k),$$ zero off the blocks (the empty supremum is zero). Weak norms use the convention $$\|h\|_{q,\infty;\mu}=\sup_{t>0}t\mu(|h|>t)^{1/q}.$$

::: theorem
**Theorem 1**. *The inequality $\|Pg f\|_{q,\infty;\mu}\le C\|f\|_{p;v}$ holds if and only if $g=0$ $\mu$-a.e. on $\{V=\infty\}$ and $B=\|\Phi\|_{r,\infty;\mu}<\infty$. When these hold, $$2^{-1/p'}B\le C_{\rm opt}\le
    \frac{2^{1/q}}{1-2^{-1/p'}} B.$$ The same formulas apply on an arbitrary interval with its left endpoint in place of zero. This answers the whole original $1\le q<p$ question and extends it to $0<q<1$.*
:::

# Dyadic comparison

It suffices to consider nonnegative $f$. If $g$ is nonzero on a positive-$\mu$-measure part of $\{V=\infty\}$, there is $x_0$ with $V(x_0)=\infty$ and $\mu(\{x>x_0:g(x)>d\})>0$ for some $d>0$, using atomlessness. The supremum of $\int_0^{x_0}f$ over unit $L^p(v)$ nonnegative functions there is infinity, by weighted Hölder duality. If $v>0$ a.e., use increasing integrals of $v^{1-p'}$ on subsets and normalize this function in $L^p(v)$; if $v=0$ on a positive length set, indicator multiples have zero norm. Hence the degenerate region condition is necessary. With it imposed we ignore the region, interpreting the zero multiplier there as zero output.

On the initial interval where $V$ is finite it is continuous, strictly increasing and starts at zero. Its dyadic blocks have mass $\int_{I_j}v^{1-p'}\le2^j$, and every positive-measure target block has a full preceding block of mass $2^{j-1}$. A final truncated block is harmless.

Let $N$ be the norm of the diagonal map $a\mapsto a_k A_k$ on $I_k$ from nonnegative $\ell^p$ to weak-$L^q(\mu)$. For $f\ge0$ put $a_j=(\int_{I_j}f^pv)^{1/p}$. By Hölder, $$Pg f(x)\le A_k(x)\sum_{j\le k}2^{-(k-j)/p'}a_j\quad(x\in I_k).$$ The geometric convolution on $\ell^p$ has norm at most $(1-2^{-1/p'})^{-1}$ by Minkowski's inequality. Thus $C_{\rm opt}\le N/(1-2^{-1/p'})$.

Conversely, for finitely supported $a\ge0$ on positive-measure target blocks, choose $$f=\sum_k a_k 2^{-(k-1)/p}v^{1-p'}1_{I_{k-1}}.$$ The supports are disjoint and $\|f\|_{p;v}=\|a\|_p$. On $I_k$, the integral over its preceding block gives $Pg f\ge2^{-1/p'}a_k A_k$. Monotone truncation extends the bound to arbitrary $a$, hence $N\le 2^{1/p'}C_{\rm opt}$.

# Exact distribution criterion for the diagonal map

The function $\Phi$ is measurable by approximation with rational $t$. For $\eta>0$, its superlevel set on $I_k$ is the nested union of $\{A_k>t\}$ over $tD_k(t)^{1/p}>\eta$. Its measure is the supremum of the corresponding $D_k(t)$, so $$B=\sup_{\eta>0}\eta\left(\sum_k
       \sup_{t:\,tD_k(t)^{1/p}>\eta}D_k(t)\right)^{1/r}.$$ An infinite $D_k(t)$ gives $N=B=\infty$ immediately. Otherwise for finite selections of $t_k$ with $t_kD_k(t_k)^{1/p}>\eta$, set $a_k=1/t_k$ and all other entries zero. The diagonal output above level one has mass $S=\sum_k D_k(t_k)$, while $\sum a_k^p<\eta^{-p}S$. Consequently $N\ge\eta S^{1/q-1/p}=\eta S^{1/r}$. Approximate the suprema and increase the finite selections to get $N\ge B$.

For the reverse direction it suffices by homogeneity to estimate level one. Given $a\in\ell^p_+$, put $t_k=1/a_k$ when $a_k>0$, and split at $t_kD_k(t_k)^{1/p}>\eta$. By the criterion the high part has total mass at most $(B/\eta)^r$, and the low part at most $\eta^p\|a\|_p^p$. Thus $$\mu(\{a_kA_k>1\})\le(B/\eta)^r+\eta^p\|a\|_p^p .$$ If $B=0$ the diagonal map is zero. Otherwise balance at $\eta=(B^r/\|a\|_p^p)^{1/(p+r)}$ for nonzero $a$. Since $pr/(p+r)=q$, the weak norm is at most $2^{1/q}B\|a\|_p$. Combine both comparisons to prove the theorem.

The criterion contains only weight integrals and within-block multiplier distributions. It does not involve optimization over test functions or monotonicity. For example an indicator of a compact fat Cantor subset of $(1,2)$ with $u=v=1$ gives positive operator norm, although an interval-infimum criterion that assumes monotonicity can vanish identically.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the dyadic diagonal reduction, arbitrary-multiplier weak-norm criterion and primary-source screen.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent mathematical review checked the degeneracy, both norm comparisons, strict-level supremum and endpoint range of exponents. Source scope was checked from the available primary texts. No formal verification or absolute priority claim.
