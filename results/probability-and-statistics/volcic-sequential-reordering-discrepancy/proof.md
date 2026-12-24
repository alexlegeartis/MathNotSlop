# Proof

# Statement

The three questions in [@volcic Section 4, p. 12] concern the model of Theorem 3.4: concatenate independent uniform permutations of successive whole point sets $W_n$, each of size $k_n$, in $[0,1]$. Put $K_n=\sum_{i\le n}k_i$, $K_0=0$. For a prefix of length $N=K_{n-1}+m$, $0\le m\le k_n$, define the deterministic signed measure $$A_N=\sum_{i<n}\sum_{x\in W_i}\delta_x+\frac{m}{k_n}\sum_{x\in W_n}\delta_x-N\,dx,
 \quad B_N=\|A_N\|_I,$$ where $\|\mu\|_I=\sup_{0\le a<b\le1}|\mu([a,b))|$. Write $D_N$ for interval discrepancy of the first $N$ points and $u=\sqrt{m(k_n-m)/k_n}$.

::: theorem
Uniformly over all finite sets of distinct points and every prefix, for absolute constants $c,C>0$, $$c(B_N+u)\le N\,\mathbb E D_N\le C(B_N+u).$$ If $\min(m,k_n-m)\to\infty$ and $B_N=o(u)$, then $N\mathbb E D_N/u\to\sqrt{\pi/2}$. Almost surely the difference between $ND_N$ and $B_N$ is at most $Cu\sqrt{\log(n+1)+\log(k_n+1)}$ for all prefixes of all sufficiently late blocks.

If $D(W_n)=O(1/n)$, the probability of low discrepancy, $D_N=O(\log(N+1)/N)$, is zero. In fact this holds for every sequence of partition endpoint sets (each containing $0$ or $1$).

Deterministic low-discrepancy sequential reorderings exist if and only if $$B_{K_n}=O(\log(K_n+1)).$$ An explicit recursive rank-order algorithm attains $ND_N\le B_N+2+\lceil\log_2(m+1)\rceil$ for every prefix.
:::

# Random reorderings

Sort the current block of size $k=k_n$. Let $I_i$ indicate selection of rank $i$ in its random prefix, and $S_j=\sum_{i\le j}(I_i-m/k)$, $0\le j\le k$. The centered random signed count measure $E_N$ has interval norm $R=\max_j S_j-\min_j S_j$; a rank at $1$ causes no issue since $S_k=S_0=0$. Thus $ND_N=\|A_N+E_N\|_I$, so $$|ND_N-B_N|\le R,\qquad N\mathbb E D_N\ge B_N,
 \qquad \mathbb E R\le 2N\mathbb E D_N.$$ The last two inequalities follow by Jensen and the triangle inequality.

Take independent uniform samples of sizes $m$ and $k-m$, with empirical cdfs $F,G$. The ranks of the first sample in the combined order form a uniform $m$-subset. Thus for $0<m<k$ the whole range $R/u$ has exactly the distribution of $$\operatorname{range}_{t\in[0,1]}\{u(F(t)-G(t))\}.$$ The Dvoretzky--Kiefer--Wolfowitz inequality [@massart] applied to the two samples bounds the tail by $4e^{-z^2/8}$ at threshold $z$. In particular $\mathbb E R\le Cu$ and $\mathbb E R^4\le Cu^4$. For $j=\lfloor k/2\rfloor$, hypergeometric variance gives $$\mathbb E S_j^2=\frac{m(k-m)}{k-1}\frac jk(1-j/k)\ge \frac29 u^2.$$ Hölder's inequality yields $\mathbb E R\ge\mathbb E|S_j|\ge cu$. Together these prove the uniform comparison (the case $u=0$ is exact). A union bound over the $k+1$ possible prefix sizes and Borel--Cantelli give the stated almost-sure estimate.

When both sample sizes diverge, the independent uniform empirical processes converge to independent standard Brownian bridges [@billingsley]. Along each subsequence on which $m/k\to\lambda$, the normalized difference converges to $\sqrt{1-\lambda}\,B_1-\sqrt\lambda\,B_2$, again a standard bridge. The range converges in law, and the exponential tail gives uniform integrability. The mean range of a standard bridge is $2\int_0^\infty e^{-2z^2}dz=\sqrt{\pi/2}$. Since the deterministic drift contributes at most $B_N=o(u)$, this proves the constant.

# Probability of low discrepancy

At the midpoint $m=j=\lfloor k/2\rfloor$, the same empirical-process limit gives $S_j/u\Rightarrow \mathcal N(0,1/4)$: the combined sample median tends to $1/2$ and the limiting bridge is continuous. Because the limiting distribution has a continuous cdf, the maximum probability that $S_j$ lies in an interval of length $o(\sqrt{k})$ tends to zero, uniformly in the location of that interval.

If $D(W_n)=O(1/n)$, then $D(W_n)\ge1/k_n$ implies $k_n\ge cn$. Select infinitely many record block sizes $k_n\ge\max_{i<n}k_i$. At their midpoints $K_n\le nk_n=O(k_n^2)$, hence $\log(N+1)=o(\sqrt{k_n})$. The event $ND_N\le L\log(N+1)$ forces the discrepancy at a deterministic median-rank cut to lie in such a shrinking normalized interval, with a deterministic shift from $A_N$. For each fixed $L$ its probability therefore tends to zero along records. The probability of the bound holding eventually at all record midpoints is zero. Taking the union over positive integer $L$ proves the assertion.

For endpoint partitions, every completed block contains $0$ or $1$. Tiny intervals at $0$, or $[0,1)$ for atoms at $1$, give $B_{K_n}\ge n/2$. Thus low discrepancy requires $n=O(\log(K_n+1))$. If this fails there are no such reorderings. Otherwise record sizes diverge and $K_n\le nk_n$ on records gives $n=O(\log(k_n+1))$ by absorbing $O(\log n)$; the same midpoint argument applies. The zero probability conclusion is therefore independent of growth restrictions for partition endpoints.

# Explicit deterministic ordering

Split the sorted ranks into contiguous halves of sizes $\lceil k/2\rceil,\lfloor k/2\rfloor$, recursively order both halves and alternate them, starting with the left; use the trivial ordering when $k=1$. After $m$ selections the left half has $\lceil m/2\rceil$ selections, differing by at most $1/2$ from its proportional share. For a threshold rank, the prefix count error is the error inside one half plus an interpolation of the split-count error, bounded by $1/2$ in absolute value. After $\lceil\log_2 m\rceil$ recursive levels at most one selected point remains, contributing at most one. Thus rank-threshold error is bounded by $1+\lceil\log_2 m\rceil/2$, and interval error by $2+\lceil\log_2(m+1)\rceil$; the empty prefix has zero error.

The exact identity $A_N=(1-m/k_n)A_{K_{n-1}}+(m/k_n)A_{K_n}$ and concavity of $\log(1+N)$ then establish sufficiency of the endpoint condition. Necessity follows at the ends of blocks, where no ordering changes the discrepancy. In particular $D(W_n)\le C/k_n$ suffices if $n=O(\log(K_n+1))$. Without a growth or aggregate condition, even equally spaced grids $W_n=\{0,1/n,\ldots,(n-1)/n\}$ make low discrepancy impossible: $B_{K_n}\ge n$, while $K_n=n(n+1)/2$.

#### Scope and prior.

The results answer the three sequential full-block questions in Section 4, not the separate question about the discrepancy of $\rho$-refinement partitions themselves. Earlier special constructions of low-discrepancy sequences from refinements, including Carbone [@carbone], are not contradicted, particularly when only newly appearing points are used. The standard two-sample empirical process and van der Corput construction are classical ingredients.

#### AI Usage.

OpenAI Dot derived the rank-process comparison, impossibility proof and deterministic feasibility criterion.

#### AI Reviewers.

Independent review checked the primary question, empirical-process argument, boundary endpoints and recursive algorithm.
