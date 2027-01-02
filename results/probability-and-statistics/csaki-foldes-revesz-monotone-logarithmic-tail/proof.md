Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 2361

# An increasing-threshold counterexample to the almost-sure logarithmic tail average (1993)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First published 29 December 2026; revised 2 January 2027.

## Abstract

We prove that the one-sided almost-sure logarithmic tail average asked about by Csáki, Földes and Révész (1993) need not converge to one. For standard Gaussian increments we construct a positive strictly increasing deterministic threshold $a_k=O(\sqrt{k\log\log k})$ crossed infinitely often almost surely, with both original numerical probability sums finite, yet the inverse-probability logarithmic average tends to zero almost surely. Its expectation tends to one, so uniform integrability fails.

Let $X_1,X_2,\dots$ be independent standard Gaussian random variables and $S_k=X_1+\cdots+X_k$. Csáki, Földes and Révész [3], p. 335, (4.5)–(4.6), ask whether, for positive deterministic thresholds $a_k$ satisfying $\mathbb P(S_k>a_k\text{ i.o.})=1$, the logarithmic average
$$
\frac{1}{\log n}\sum_{k=1}^n
\frac{\mathbf 1_{\{S_k>a_k\}}}{k\mathbb P(S_k>a_k)}
$$
converges almost surely to one. For the fixed-multiple case $a_k=C\sqrt{k}$ they already obtain an affirmative answer from the classical almost-sure central limit theorem (their Theorem A and (1.1), p. 321, with credit to Brosamler, Schatte, Fisher and Lacey–Philipp). Their Theorems 2.3 and 2.5 (p. 324) assume centered i.i.d. variables of finite absolute third moment, with bounded density further assumed in Theorem 2.3. Their interval condition (2.11) requires the intervals to contain zero; the respective partial numerical probability sums (2.12) and (2.16) need only be $O(\log n)$. Our one-sided positive thresholds are outside that interval condition, even with stronger numerical summability. All logarithms below are natural and normalized averages are taken for $n\ge2$.



**Theorem.** There is a strictly increasing positive deterministic sequence $a_k\to\infty$, $a_k=O(\sqrt{k\log\log k})$, such that, writing $p_k=\mathbb P(S_k>a_k)$,
$$
\sum_{k\ge1}\frac{1}{k^2p_k}<\infty,\qquad
\sum_{k\ge1}\frac{\log k}{k^{3/2}p_k}<\infty,
$$
and
$$
\mathbb P(S_k>a_k\text{ i.o.})=1,\qquad
\frac{1}{\log n}\sum_{k=1}^n
\frac{\mathbf 1_{\{S_k>a_k\}}}{kp_k}\longrightarrow0
\quad\text{almost surely}.
$$

**Proof.** The construction keeps the threshold high during most of each extremely long block, where a crossing almost surely eventually becomes impossible, while at its endpoint the threshold lies on the standard-deviation scale. Crossings at infinitely many endpoints remain possible. The logarithmic length of the portion with possible crossings is negligible.

### Threshold and block geometry

Put
$$
n_0=0,\qquad n_j=2^{\,2^{j^2}}\quad(j\ge1),\qquad
m_j=\left\lfloor n_j/j^4\right\rfloor\quad(j\ge1),
$$
and set $g(k)=3\sqrt{kL_k}$, $L_k=\log\log(k+e^e)$. On each block $n_{j-1}<k\le n_j$, define
$$
h_j(k)=\left(1+\frac{k}{4n_j}\right)\sqrt{n_j},
\qquad a_k=\min(g(k),h_j(k)).
$$
Since $L_k\ge1$ and increases, $g$ is strictly increasing; so is $h_j$ on each block. Also $n_{j+1}\ge n_j^8$ for $j\ge1$, hence $\sqrt{n_{j+1}}>\frac54\sqrt{n_j}$. The later block's $h$ exceeds the earlier block's maximal value, so the minimum is strictly increasing across boundaries as well. Both entries are at least $\sqrt{k}$, proving positivity and divergence. For large $k$, $k+e^e\le2k$, so
$$
L_k\le\log(2\log k)=\log2+\log\log k\le2\log\log k,
$$
giving the claimed growth estimate via $a_k\le g(k)$. At the endpoint $a_{n_j}\le\frac54\sqrt{n_j}$, which suffices for the crossings.

The block ratios obey
$$
\sum_{j\ge1}\frac{n_j}{n_{j+1}}<\infty,\qquad
\sum_{j\ge1}\frac{\log n_j}{\log n_{j+1}}<\infty,
\qquad
\sum_{j\ge1}\frac{1+\log(2j^4)}{\log n_j}<\infty,
$$
Indeed $n_j\ge2^j$, $n_{j+1}\ge n_j^8$, and $\log n_j=(\log2)2^{j^2}$ for $j\ge1$; the consecutive log ratio is $2^{-2j-1}$, bounded by $2^{-j}$. For sufficiently large $j$, $m_j\ge n_j/(2j^4)$, and $m_{j+1}>n_j$ since $n_{j+1}\ge n_j^8$ and $j+1\le n_j$. Hence for sufficiently large $j$,
$$
n_{j-1}<m_j\le n_j,\qquad
\frac{\log m_j}{\log n_j}\to1 .
$$
For the latter, use $\log m_j\ge\log n_j-\log(2j^4)$. Equivalently, the finite-floor estimate $n_{j+1}<(m_{j+1}+1)(j+1)^4\le m_{j+1}n_j^5$ for large $j$ gives $\log m_{j+1}/\log n_{j+1}\ge1-5\log n_j/\log n_{j+1}$.

### Gaussian estimates and the probability sums

Write $Q(x)=\mathbb P(Z>x)$ for standard normal $Z$, and $c=(2\pi)^{-1/2}$. For $x\ge0$, integrating the density on $(x,x+1]$ gives
$$
Q(x)\ge c\,e^{-(x+1)^2/2}.
$$
In particular the tail is positive everywhere. The actual Gaussian law of each $S_k$ is $N(0,k)$, by summing independent Gaussian laws, so $p_k=Q(a_k/\sqrt{k})\ge Q(3\sqrt{L_k})$. Using $(u+1)^2/2\le u^2+1$ gives $p_k\ge c e^{-9L_k-1}$. For sufficiently large $k$, $9L_k+1\le\frac14\log k$: for example the preceding estimate $L_k\le\log(2\log k)$ and $\log x\le2\sqrt{x}$ yield $L_k\le4\sqrt{\log k}$, which implies the claim. Consequently $p_k^{-1}\le c^{-1}k^{1/4}$ eventually. Both probability series converge, the second using $\log k\le8k^{1/8}$ and comparison with $k^{-9/8}$.

For a centered Gaussian $Y$ of variance $v>0$, its moment-generating function gives the Chernoff bound
$$
\mathbb P(Y>x)\le e^{-x^2/(2v)}\qquad(x\ge0)
$$
by choosing $t=x/v$. We also use the classical one-sided Lévy maximal inequality (Gut [5], Chapter 3, §7, Theorem 7.1, p. 139) for independent symmetric increments:
$$
\mathbb P\bigl(\max_{k\le m}S_k>x\bigr)
\le2\mathbb P(S_m>x)\le2e^{-x^2/(2m)}\quad(m\ge1,\ x\ge0).\tag{1}
$$
Gut and Stadtmüller [6], Lemma 3.1(a), p. 252, state its multidimensional counterpart in their random-field setting. We derive the one-dimensional inequality directly by first crossings, as used in the formalization. For each $0\le k\le m$, let $A_k$ be the event that the first strict crossing of $x$ occurs at $k$, and let $D_k=\{S_m-S_k\ge0\}$. The finite sequence of increments forming the suffix is independent of the first $k$ increments, so $D_k$ is independent of $A_k$. Its sum is symmetric: reflecting each increment preserves its marginal law and, by independence, the joint law of the suffix. Thus $\mathbb P(D_k)\ge1/2$, including the empty suffix at $k=m$. The disjoint events $A_k\cap D_k$ are contained in $\{S_m>x\}$. Consequently
$$
\mathbb P(\max_{0\le k\le m}S_k>x)
=\sum_{k=0}^m\mathbb P(A_k)
\le2\sum_{k=0}^m\mathbb P(A_k\cap D_k)
\le2\mathbb P(S_m>x).
$$
For nonnegative $x$, inclusion of $k=0$ is harmless. The Gaussian laws are invariant under sign reflection; the standard density is bounded and all finite absolute moments exist. Thus the original moment and density assumptions hold, while the interval condition (2.11) is specifically not imposed.

### Infinitely many crossings

The increments $D_j=S_{n_j}-S_{n_{j-1}}$ depend on disjoint families of independent variables, so they are mutually independent and have laws $N(0,n_j-n_{j-1})$. For all sufficiently large $j$, the variance is at least $n_j/2$, which gives
$$
\mathbb P(D_j>2\sqrt{n_j})\ge Q(4)>0.
$$
The second Borel–Cantelli lemma gives infinitely many such crossings almost surely. By the one-sided Gaussian estimate on $-S_{n_{j-1}}$, and $e^{-s}\le1/s$ for $s>0$,
$$
\mathbb P(-S_{n_{j-1}}>\tfrac12\sqrt{n_j})\le
\exp\!\left(-\frac{n_j}{8n_{j-1}}\right)\le8\,\frac{n_{j-1}}{n_j}
$$
when $j\ge2$. The right sides are summable. Hence almost surely, for infinitely many $j$,
$$
S_{n_j}=S_{n_{j-1}}+D_j>\tfrac32\sqrt{n_j}>a_{n_j}.
$$
The assertion holds on the actual Gaussian sample space with its probability measure; equivalently the limsup event has probability one.

### Eventually, no crossings in the initial portions of blocks

A crossing of $g(k)$ on $2^r\le k<2^{r+1}$ implies that the walk exceeds $g(2^r)$ by time $2^{r+1}$. Inequality (1) bounds its probability by
$$
2\exp(-g(2^r)^2/(2\cdot2^{r+1}))
=2(\log(2^r+e^e))^{-9/4}.
$$
This series converges: $L_{2^r}\ge1$, so the exponential is bounded by $2e^{-2L_{2^r}}\le2/(r\log2)^2$ for $r\ge1$. Borel–Cantelli implies $S_k\le g(k)$ for all sufficiently large $k$, almost surely.

For sufficiently large $j$, $m_j\ge1$. Another application of (1) gives
$$
\mathbb P\bigl(\max_{k\le m_j}S_k>\sqrt{n_j}\bigr)
\le2e^{-n_j/(2m_j)}\le4m_j/n_j\le4/j^4.
$$
The first Borel–Cantelli lemma and $h_j(k)\ge\sqrt{n_j}$ yield $S_k\le h_j(k)$ for every $k\le m_j$ eventually almost surely. Combining with the estimate for $g$ shows
$$
S_k\le a_k\quad(n_{j-1}<k\le m_j)
$$
for every sufficiently large block, almost surely.

### The logarithmic average

Put
$$
T_n=\sum_{k=1}^n \frac{\mathbf1_{\{S_k>a_k\}}}{kp_k},
\qquad R_j=\sum_{k=m_j+1}^{n_j}\frac{\mathbf1_{\{S_k>a_k\}}}{kp_k}.
$$
Each summand is nonnegative, integrable, and has expectation $1/k$ because $p_k>0$ is precisely the probability of its event. Let $H_n=\sum_{k=1}^n1/k$. The elementary logarithm inequalities give
$\log(n+1)\le H_n\le1+\log n$ and
$\sum_{k=m+1}^n 1/k\le\log n-\log m$ for $1\le m\le n$.
Thus
$$
\frac{\mathbb ET_{n_{j-1}}+\mathbb ER_j}{\log n_j}
\le \frac{\log n_{j-1}}{\log n_j}+
\frac{1+\log(2j^4)}{\log n_j}
$$
for all sufficiently large $j$. The majorant is summable. Since these random variables are nonnegative, Tonelli's theorem implies $\sum_j (T_{n_{j-1}}+R_j)/\log n_j<\infty$ almost surely; the summands tend to zero. Eventually, no crossings in the initial portions of blocks almost surely, hence $T_{n_j}=T_{n_{j-1}}+R_j$ there. Therefore $T_{n_j}/\log n_j\to0$ almost surely.

Fix a sample path satisfying the two almost-sure conclusions just proved. For $n_{j-1}<n\le m_j$, monotone nonnegative sums and absence of crossings give
$$
0\le \frac{T_n}{\log n}\le\frac{T_{n_{j-1}}}{\log n_{j-1}}\to0 .
$$
For $m_j<n\le n_j$,
$$
0\le \frac{T_n}{\log n}\le\frac{T_{n_j}}{\log n_j}
\,\frac{\log n_j}{\log m_j}\to0 .
$$
The last ratio tends to one by the floor and block geometry, and the block index tends to infinity as $n\to\infty$. This proves the claimed all-times almost-sure limit, not merely a subsequence limit. Finally $\mathbb E(T_n/\log n)=H_n/\log n\to1$, so the normalized sums are not uniformly integrable: on a probability space, almost-sure convergence to zero together with uniform integrability would give convergence to zero in $L^1$ by Vitali's convergence theorem, contradicting the limiting expectation one. □

## Related work

Földes [4], §3, surveys the fixed-standardized-threshold and centered local-visit settings. Horváth and Khoshnevisan [7] study related weighted local central limit theorems on lattice points. Berkes and Horváth [2] treat shrinking standardized intervals, according to their abstract; the full paper was not independently available. Szabłowski [8], §3.2.3, discusses generalized logarithmic and Riesz means, and Berkes and Csáki [1] consider general almost-sure weak limits. These settings differ from the one-sided moving-threshold question (4.5)–(4.6). We make no firstness claim and address no other question of Section 4.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/3c7e3a428f45689eaac337e20673c4bbe0e87610/results/probability-and-statistics/csaki-foldes-revesz-monotone-logarithmic-tail/lean) verifies the full counterexample for measurable i.i.d. standard Gaussian increments on a probability space, constructs the canonical infinite product model, and proves the strict threshold growth, both summability conditions, strict crossings infinitely often, the all-times almost-sure zero limit and limiting expectation one. It also proves failure of uniform integrability and the classical maximal inequality directly. No external mathematical theorem parameters remain (grade A). The series start at $k=1$; the formal conventions of totalized reciprocals at $k=0$ and division at $n=1$ do not affect any limit or sum. All 21 accepted modules were independently replayed, and the 41 audited declarations use standard Lean axioms.

## AI Usage

OpenAI Dot developed the threshold construction and proof, revised the Gaussian estimates and maximal inequality argument, checked sources and formalized the result in Lean.

## AI Reviewers

A separate OpenAI Dot review reconstructed the complete proof, checked the indexed original question and related work, independently replayed the accepted modules and audited their axioms. This is AI review.

## Revision history

The revised proof uses a unit-interval Gaussian lower bound, a one-sided past-tail estimate and the direct Lévy maximal inequality in place of the earlier short-interval bound, Chebyshev and Doob/Kolmogorov maxima. It retains the long-block and Tonelli construction and all original conclusions.

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/probability-and-statistics/csaki-foldes-revesz-monotone-logarithmic-tail/note.pdf) remains available.

## References

[1] István Berkes and Endre Csáki. A universal result in almost sure central limit theory. *Stochastic Processes and their Applications*, 94(1):105–134, 2001.
[doi:10.1016/S0304-4149(01)00078-3](https://doi.org/10.1016/S0304-4149(01)00078-3)

[2] István Berkes and Lajos Horváth. Between local and global logarithmic averages. *Statistics and Probability Letters*, 30(4):369–378, 1996.
[doi:10.1016/S0167-7152(96)00004-1](https://doi.org/10.1016/S0167-7152(96)00004-1)

[3] Endre Csáki, Antónia Földes, and Pál Révész. On almost sure local and global central limit theorems. *Probability Theory and Related Fields*, 97:321–337, 1993.
[doi:10.1007/BF01195069](https://doi.org/10.1007/BF01195069)

[4] Antónia Földes. Some of my favorite results with Endre Csáki and Pál Révész -- A survey. *Periodica Mathematica Hungarica*, 50(1–2):117–134, 2005.
[doi:10.1007/s10998-005-0006-8](https://doi.org/10.1007/s10998-005-0006-8)

[5] Allan Gut. *Probability: A Graduate Course*. Springer Texts in Statistics. Springer, New York, 2005.
[doi:10.1007/b138932](https://doi.org/10.1007/b138932)

[6] Allan Gut and Ulrich Stadtmüller. Laws of the single logarithm for delayed sums of random fields. *Bernoulli*, 14(1):249–276, 2008.
[doi:10.3150/07-BEJ103](https://doi.org/10.3150/07-BEJ103)  [arXiv:0803.2181v1](https://arxiv.org/abs/0803.2181v1)

[7] Lajos Horváth and Davar Khoshnevisan. Weight functions and pathwise local central limit theorems. *Stochastic Processes and their Applications*, 59(1):105–123, 1995.
[doi:10.1016/0304-4149(95)00021-X](https://doi.org/10.1016/0304-4149(95)00021-X)

[8] Paweł J. Szabłowski. Extracting information from random data: Applications of laws of large numbers in technical sciences and statistics. 2016.
[arXiv:1611.03395v2](https://arxiv.org/abs/1611.03395v2)
