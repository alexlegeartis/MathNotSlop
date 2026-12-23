# The conjectured rank window

Liechty, Lin and McDermott (Liechty, Lin, and McDermott 2003, sec. 5, p. 98) reported a rank error of at most $\sqrt[3]{m+k}$ about the sample median after $k$ new observations had been processed, in addition to the initial $m$. They wrote:

> *we conjecture that this result will hold when the proposed method is used for data that comes from an arbitrary continuous distribution.*

The rule in their paper retains actual observations, evicting an old one or rejecting the incoming one. We allow any such rule and unlimited side information, including numeric summaries. All that matters is which *observations* remain eligible for output. No lower bound is asserted for an algorithm allowed to return a synthesized real number or to retrieve an observation it has discarded.

For an elementary finite obstruction, put $N$ independent uniform observations in $(1/3,2/3)$, an event of positive probability. At most $m$ are retained, so at least $(N-m)/(m+1)$ consecutive observations have been discarded. Choose a rank $r$ in the middle of this run. Of the next $N$ observations let $N-r$ fall below $1/3$ and the rest above $2/3$. This has positive conditional probability and places rank $N$ of the $2N$ observations in the middle of the discarded run. Even without any further evictions, the nearest eligible rank can be of order $N/(m+1)$ away. The next theorem does not rely on a single exceptional sample: a smaller, but still super-cube-root, error occurs infinitely often almost surely.

# A pathwise lower bound

Let $X_1,X_2,\ldots$ be iid with continuous distribution function $F$. Write $\mathrm{rk}_n(i)=\#\{j\le n:X_j\le X_i\}$. An adapted tracker with capacity $m$ retains indices $A_n\subseteq\{1,\ldots,n\}$ satisfying $$|A_n|\le m,\qquad A_{n+1}\subseteq A_n\cup\{n+1\}.$$ It may use independent randomization. Set $e_n=\min_{i\in A_n}|\mathrm{rk}_n(i)-\lceil qn\rceil|$, with an empty minimum interpreted as infinity.



**Theorem 1**. *For each $q\in(0,1)$ there is $c_q>0$ such that, for every fixed $m\ge1$, every such tracker and every continuous $F$, $$\limsup_{n\to\infty}\frac{e_n}{n^{1/3}(\log n)^{2/3}}
 \ \ge\ c_q(m+1)^{-2/3}\qquad\text{almost surely.}$$*





*Proof.* Realize $X_i=F^{-1}(U_i)$ using independent uniform variables $U_i$ on $(0,1)$, where the inverse is the quantile function. Orders agree almost surely. Include the independent random coins in the filtration. The tracker may see the actual $X_i$, not just their order.

Write $M=m+1$. Inspect the prefix at time $N=N_j=j^4$, and use $$h=\left\lfloor(\varepsilon/M)^{2/3}N^{1/3}(\log N)^{2/3}\right\rfloor,
 \qquad L=\left\lceil M\sqrt{Nh}\right\rceil .$$ Here $\varepsilon>0$ will depend only on $q$. Eventually $n_j=N+L<N_{j+1}$ and $n_j/N\to1$. Let $r_s=\lfloor qN\rfloor+sh$ for $0\le s<M$. Among the $M$ disjoint open intervals $(U_{(r_s)},U_{(r_s+h)})$ of prefix order statistics, take the first whose interior contains no retained observation. Call its endpoints $a,b$ and its left rank $r$. Retention of either endpoint is allowed.

Let $G_j$ denote the prefix event that *all* these endpoints lie within $3N^{-2/5}$ of $q$ and all $M$ widths are at most $2h/N$. Almost surely $G_j$ holds eventually. Indeed, the binomial counts below $q\pm3N^{-2/5}$ bracket the endpoint ranks with failure probability $O(\exp(-cN^{1/5}))$, by Chernoff’s inequality and $Mh=o(N^{3/5})$. Each width has the $\mathrm{Beta}(h,N+1-h)$ spacing law; its upper tail at $2h/N$ is $\Pr\{\mathrm{Bin}(N,2h/N)<h\}\le e^{-c h}$. A union bound and Borel–Cantelli suffice.

Condition on the entire prefix and suppose $G_j$ holds. The next $L$ observations miss $(a,b)$ with probability at least $\exp(-4hL/N)$. Conditional on missing, their number $D$ below $a$ is binomial $(L,p)$ with $p=a/(1-b+a)=q+O(N^{-2/5})$. Under the miss event no eligible observation can lie in the open interval at time $N+L$. The endpoint ranks then are $r+D,r+h+D$. For $R=\lceil q(N+L)\rceil$ it is enough to have $$R-r-3h/4\le D\le R-r-h/4$$ to force $e_{n_j}\ge h/4$.

The interval contains at least $\lfloor\sqrt L\rfloor$ integers for large $N$, since $h/\sqrt L\to\infty$. Each of its integers $d$ lies within $C M h$ of $Lp$: indeed $|r-qN|\le Mh+1$ and $LN^{-2/5}=o(h)$. Also $Mh=o(L)$, so $d/L$ and $p$ lie in a fixed compact subinterval of $(0,1)$. Stirling’s bounds give $$\Pr\{\mathrm{Bin}(L,p)=d\}\ge c_q L^{-1/2}
 \exp[-C_q(d-Lp)^2/L],$$ using the quadratic upper bound for Bernoulli relative entropy on that subinterval. Summing $\lfloor\sqrt L\rfloor$ terms and multiplying by the miss probability gives, on $G_j$, $$\Pr\{e_{n_j}\ge h/4\mid\mathcal F_{N_j}\}
 \ge c_q\exp[-C_q(hL/N+M^2h^2/L)]\ge c'_q N_j^{-C'_q\varepsilon}.$$ The two costs are balanced by the choice of $L$, and $M h^{3/2}/\sqrt N\le\varepsilon\log N$. All constants are independent of $m$; how large $j$ must be may depend on $m$.

Choose $\varepsilon$ so that $4C'_q\varepsilon<1$. For $B_j=G_j^c\cup\{e_{n_j}\ge h/4\}$ the conditional lower bound holds on every prefix. Each $B_j$ is measurable at $N_{j+1}$. Iterating conditional expectations, the chance of avoiding all $B_j$ for $J\le j\le K$ is bounded by the product of $1-c'_qN_j^{-C'_q\varepsilon}$, which tends to zero as $K\to\infty$. Since $G_j$ holds eventually, the rank defect occurs infinitely often. Divide by $n_j^{1/3}(\log n_j)^{2/3}$ and use $n_j/N_j\to1$. ◻



# Related Work

Guha and McGregor (Guha and McGregor 2009) already obtained polynomial-space lower bounds for one-pass random-order rank approximation at powers strictly below $1/3$. McGregor and Valiant (McGregor and Valiant 2012) achieved a fixed-horizon rank accuracy of $n^{1/3+o(1)}$ with high probability using a constant number of data points and counters. Thus the critical power itself is not new. The theorem concerns the endpoint on a *single infinite iid stream*, for which the output must be an irrevocably retained observation. The empirical multi-quantile procedure of McDermott et al. (McDermott et al. 2007) concerns a different tracker. No optimality of the logarithmic exponent, and no inconsistency for a population quantile, follows from our lower bound.

# AI Usage

OpenAI Dot developed the discarded-rank-block argument and the conditional probability estimate, checked the original rank window and retention rule, and compared the conclusion with finite-horizon streaming results.

# AI Reviewers

A separate OpenAI Dot review checked uniform spacing tails, rank bookkeeping after a missed block, the binomial moderate-deviation estimate and its exponent, and the conditional infinitely-often argument. No formal verification is claimed.





Guha, Sudipto, and Andrew McGregor. 2009. “Stream Order and Order Statistics: Quantile Estimation in Random-Order Streams.” *SIAM Journal on Computing* 38 (5): 2044–59. <https://doi.org/10.1137/07069328X>.





Liechty, John C., Dennis K. J. Lin, and James P. McDermott. 2003. “Single-Pass Low-Storage Arbitrary Quantile Estimation for Massive Datasets.” *Statistics and Computing* 13: 91–100. <https://www.stat.purdue.edu/~dkjlin/documents/publications/2003/2003_StatComp.pdf>.





McDermott, James P., G. Jogesh Babu, John C. Liechty, and Dennis K. J. Lin. 2007. “Data Skeletons: Simultaneous Estimation of Multiple Quantiles for Massive Streaming Datasets with Applications to Density Estimation.” *Statistics and Computing* 17: 311–21. <https://doi.org/10.1007/s11222-007-9021-3>.





McGregor, Andrew, and Paul Valiant. 2012. “The Shifting Sands Algorithm.” In *Proceedings of the Twenty-Third Annual ACM-SIAM Symposium on Discrete Algorithms*. <https://doi.org/10.1137/1.9781611973099.39>.




