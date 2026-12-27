::: slopquestion
For a random partition $\lambda$ of n and random self-conjugate partition $\mu$ of n, does the character indexed by $\lambda$ vanish at the principal-hook cycle type of $\mu$ with high probability?
:::

::: theorem
**Theorem 1**. *Let $\lambda,\mu$ be independent and uniform among partitions and self-conjugate partitions of $n$, respectively. Let $\widehat\mu$ be the partition of principal hook lengths. Then $$\Pr(\chi^\lambda[\widehat\mu]\ne0)=O(n^{-1/2}(\log n)^3).$$ In fact the nonzero fraction of each column with largest part $$h\ge H_n=\frac{\log n-2\log\log n-10}{c_n},
 \qquad c_n=\pi/\sqrt{6n},$$ has this bound uniformly, and all but $O(n^{-10})$ of the principal-hook columns meet the threshold (as a fraction).*
:::

# A bound for individual columns

The Murnaghan--Nakayama rule allows the largest part $h$ of the cycle partition to be removed first as a rim hook. If the character is nonzero, a removable rim hook of length $h$ exists. By the hook/rim-hook correspondence, the diagram of $\lambda$ therefore contains a cell of hook length exactly $h$. If $N_h$ counts these cells, then $$\Pr_\lambda(\chi^\lambda[\nu]\ne0)\le \mathbb E_\lambda N_h.$$ Write $p(n)$ for the partition numbers, with $p(0)=1$ and $p(m)=0$ for negative $m$. The identity of Bacher and Manivel [@bm Theorem 1.1], summed over arms of a fixed hook length, gives $$\mathbb EN_h=h\sum_{j\ge1}\frac{p(n-jh)}{p(n)}.$$ Indeed the total generating function of $h$-hooks is $h z^h/(1-z^h)$ times the ordinary partition generating function. From Hardy--Ramanujan asymptotics [@hr], uniformly for $jh\le n/2$, $$\frac{p(n-jh)}{p(n)}\le C e^{-c_n jh},$$ using $\sqrt{n-jh}\le\sqrt n-jh/(2\sqrt n)$ and $n/(n-jh)\le2$. For $n/2<jh\le n$, monotonicity and the same asymptotic bound the ratio by $C e^{-b\sqrt n}$ for some $b>0$. There are at most $n/h$ terms. Hence $$\mathbb EN_h\le C\frac{h e^{-c_nh}}{1-e^{-c_nh}}+C'n e^{-b\sqrt n}.$$ For $h\ge H_n$ the denominator is bounded below and $h e^{-c_nh}$ decreases. At $H_n$ this equals $e^{10}H_n(\log n)^2/n=O((\log n)^3/\sqrt n)$.

# The largest odd-distinct part

Principal-hook lengths biject self-conjugate partitions with partitions into distinct odd parts. Take $\beta=c_n/2$ and independent Bernoulli variables $B_j$, for positive odd $j$, with $\Pr(B_j=1)=e^{-\beta j}/(1+e^{-\beta j})$. Their sum of occupied sizes $S=\sum_j j B_j$ is finite almost surely by finite expectation. Each finite subset of sizes of sum $n$ has probability $e^{-\beta n}/Z(\beta)$, where $Z(\beta)=\prod_{j\ {\rm odd}}(1+e^{-\beta j})$. Thus conditioning on $S=n$ gives the desired uniform odd-distinct partition.

The classical self-conjugate partition asymptotic [@cossaboom Eq. 14] is $sc(n)\asymp n^{-3/4} e^{\pi\sqrt{n/6}}$. The decreasing function $f(x)=\log(1+e^{-x})$ has integral $\pi^2/12$ on the positive half-line, by its exponential series. Comparing the odd-spaced sum to this integral shows $$\log Z(\beta)\le \log2+\pi^2/(24\beta)=\log2+\beta n.$$ Therefore $\Pr(S=n)=sc(n)e^{-\beta n}/Z(\beta)\ge C n^{-3/4}$.

Before conditioning, absence of every odd $j\ge H_n$ has probability $$\prod_{j\ge H_n,\,j\ {\rm odd}}(1+e^{-\beta j})^{-1}
 \le \exp\left(-\tfrac12\sum_{j\ge H_n,\,j\ {\rm odd}}e^{-\beta j}\right)
 \le \exp(-e^{-\beta H_n}/(8\beta)).$$ The first inequality uses $\log(1+y)\ge y/2$ for $0\le y\le1$; the second follows by summing the geometric series starting at the first odd integer in $[H_n,H_n+2)$. By definition of $H_n$, $e^{-\beta H_n}/(8\beta)=(\sqrt6 e^5/(4\pi))\log n>28\log n$. Dividing by the conditioning probability bounds the fraction of exceptionally small maxima by $O(n^{-10})$. Combining the uniform column bound with the exceptional fraction proves the theorem.

# Related work and scope {#related-work-and-scope .unnumbered}

The exact-hook enumeration is classical, and the missing-largest-part hook mechanism is a type-I zero in Peluse and Soundararajan [@ps]; related growing-core estimates appear in Barman and Mahatab [@barman]. Those works concern ordinary uniform column partitions. Our argument establishes the specific principal-hook column conjecture via the larger extreme part of the odd-distinct law. The printed inequality in Proposition 8.8 of [@ppv] is incompatible with the printed Conjecture 8.7, although the surrounding heuristic discusses a positive fraction of zeros; we prove the conjecture as stated and do not infer an author-confirmed correction. No tensor-square, ordinary-column or optimal-rate claim is made.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the first-exact-hook estimate combined with the conditioned odd-distinct extreme tail, checked the literature and drafted the proof. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked the source conjecture, classical identities, uniform ratio estimate, conditioning cost and tail bound.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
