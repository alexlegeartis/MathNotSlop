# The gap between the two longest head runs (1987)

[Original source](https://www.renyi.hu/~p_erdos/1987-26.pdf#page=3) · [PDF](note.pdf).

## Original problem and result

Erdős and Révész (Erdős and Révész 1987, 61, Problem 8) asked about the properties of $Z_n^{(1)}-Z_n^{(2)}$, where $Z_n^{(i)}$ denotes the length of the $i$-th-longest head run in the first $n$ tosses of a fair coin. They noted that ties recur infinitely often, and that *The lim sup properties of $Z_n^{(1)}-Z_n^{(2)}$ look harder.* We count maximal consecutive head blocks, with multiplicity; an unfinished block is counted up to the observation time.

> Describe the difference of the lengths of the two longest head runs, in particular its limsup.

<div class="theorem">

**Theorem 1**. *Let the iid head probability be $0<p<1$, put $a=1/p$, and set $G_n=Z_n^{(1)}-Z_n^{(2)}$ (the convention before two runs exist is immaterial). For every deterministic nondecreasing $h:\mathbb N\to\{1,2,\ldots\}$, $$\mathbb P(G_n\ge h(n)\text{ infinitely often})=
 \begin{cases}
 0&\text{if }\displaystyle\sum_{n\ge2}\frac{p^{h(n)}}n<\infty,\\
 1&\text{if }\displaystyle\sum_{n\ge2}\frac{p^{h(n)}}n=\infty.
 \end{cases}$$ In particular, almost surely, $$\limsup_{n\to\infty}\frac{G_n}{\log_a\log n}=1,\qquad
 \limsup_{n\to\infty}
 \frac{G_n-\log_a\log n}{\log_a\log\log n}=1.$$ For every integer $d\ge1$, almost surely, $$\lim_{N\to\infty}\frac1{\log N}
 \sum_{n=1}^N\frac{\mathbf 1_{\{G_n\ge d\}}}{n}
 =\frac{(1-p)p^{d-1}}{\log(1/p)}.$$ Consequently the logarithmic limiting distribution has mass $1-(1-p)/\log(1/p)$ at zero and mass $(1-p)^2p^{d-1}/\log(1/p)$ at each $d\ge1$. In particular $\liminf G_n=0$ almost surely.*

</div>

## Record increments and the integral test

Discard the initial tail block, whose finite length is $B$. The consecutive maximal head and tail run lengths $(H_i,T_i)$, $i\ge1$, are independent, with $$\mathbb P(H_i=k)=(1-p)p^{k-1},\qquad
 \mathbb P(T_i=k)=p(1-p)^{k-1},\quad k\ge1.$$ Write $L_i=H_i+T_i$, $C_m=B+\sum_{i=1}^m L_i$ and $\mu=\mathbb E L_i=1/(1-p)+1/p$. By the strong law, $C_m/m\to\mu$ almost surely.

Let $M_m=\max_{i\le m}H_i$. Its strict record indices are $R_j$ ($R_1=1$), and its record heights are $J_j=H_{R_j}$. They are all finite, and $R_j\to\infty$, almost surely. The geometric memoryless property gives $$\mathbb P(H\ge J+d\mid H>J)=p^{d-1}\quad(d\ge1).$$ At a strict record, the first subsequent exceedance is obtained by independent trials, and its overshoot is independent of the preceding history and of the number of trials. Thus $J_1$ and $\Delta_j=J_j-J_{j-1}$, $j\ge2$, are iid with this geometric law, and $J_j/j\to1/(1-p)$ almost surely.

Also $M_m/\log_a m\to1$ almost surely. Indeed, the upper bound follows from Borel–Cantelli applied to $\mathbb P(H_i>(1+\eta)\log_a i)=O(i^{-1-\eta})$. For the lower bound, $\mathbb P(M_m<(1-\eta)\log_a m)\le \exp(-c m^\eta)$; apply Borel–Cantelli at $m=2^k$ and interpolate monotonically. Taking the subsequence $m=R_j$ gives $$\frac{\log R_j}{j}\longrightarrow
 \gamma:=\frac{\log a}{1-p}.$$ Let $S_j=C_{R_j-1}+1$ and $E_j=C_{R_j-1}+H_{R_j}$ denote the starting and ending toss times of record head run $j$. The strong law, by squeezing between successive pair completions, shows that for all large $j$, $$e^{c_1j}\le S_j\le E_j\le e^{c_2j}
 \quad \text{almost surely}$$ for any fixed $0<c_1<\gamma<c_2$.

At $E_j$, $G_{E_j}=\Delta_j$. After that time, head runs that do not exceed the current record can only increase the second-largest length. During the next record run, once its growing head block exceeds the previous record, the observed gap is at most $\Delta_{j+1}$. Hence infinitely many exceedances of the boundary imply infinitely many $j$ with $\Delta_j\ge h(S_j)$, and every $j$ with $\Delta_j\ge h(E_j)$ supplies an exceedance at $E_j$.

For every $c>0$, monotonicity of $h$ and grouping according to the intervals $[\lfloor e^{cj}\rfloor,\lfloor e^{c(j+1)}\rfloor)$ show that $\sum_j p^{h(\lfloor e^{cj}\rfloor)}$ converges if and only if $\sum_n p^{h(n)}/n$ converges; the same holds with ceilings. In the convergence case, first Borel–Cantelli applied to the geometric record increments with thresholds $h(\lfloor e^{c_1j}\rfloor)$ rules out infinitely many necessary record events. In the divergence case, second Borel–Cantelli applied to thresholds $h(\lceil e^{c_2j}\rceil)$ guarantees infinitely many sufficient record events. This proves the integral test. The two limsup claims follow by choosing respectively the ceilings of $$(1\pm\eta)\log_a\log n,\qquad
 \log_a\log n+(1\pm\eta)\log_a\log\log n$$ for large $n$, and using the usual logarithmic series tests as $\eta\downarrow0$.

## The logarithmic gap law in run index

Let $V_m$ be the second-largest member of $H_1,\ldots,H_m$ with multiplicity, $g_m=M_m-V_m$, and $I_m=\mathbf 1_{\{g_m\ge d\}}$ for fixed $d\ge1$. There is a unique maximum whenever this event occurs. Consequently $$\mathbb P(g_m\ge d)=m\sum_{k\ge d+1}
 (1-p)p^{k-1}(1-p^{k-d})^{m-1}.$$ Summing the finite geometric series in $m$ after substituting $j=k-d$ gives $$\sum_{m=2}^N\frac{\mathbb E I_m}{m}
 =(1-p)p^{d-1}\sum_{j\ge1}
 [1-(1-p^j)^N-p^j].$$ The sum on the right is $\log_a N+O(1)$. To see this, split at $J=\lfloor\log_a N\rfloor$. For $j\le J$, the difference from $1$ in the first two terms is at most $e^{-Np^j}\le e^{-a^{J-j}}$, with bounded sum. For $j>J$, it is at most $Np^j$, also with bounded sum. Finally $\sum p^j<\infty$.

For $i<j$, construct $I'_j$ from $H_{i+1},\ldots,H_j$, independent of $I_i$. If at least two observations remain, attach iid continuous tie-breakers only to identify the top two indices exchangeably. Their values do not change unless one of these indices is in the first $i$ observations, an event of probability at most $2i/j$. Thus $\lvert\operatorname{Cov}(I_i,I_j)\rvert\le2i/j$, also trivially when fewer than two observations remain. Therefore $$\operatorname{Var}\left(\sum_{m=2}^N I_m/m\right)=O(\log N).$$ Chebyshev’s inequality and Borel–Cantelli along $N_\ell=\lfloor e^{\ell^2}\rfloor$ give the asserted logarithmic limit in run index along that subsequence. Since the summands are nonnegative and $\log N_{\ell+1}/\log N_\ell\to1$, interpolation gives it for all $N$.

## Transfer to toss time

During tosses $C_m+1,\ldots,C_{m+1}$, the gap indicator agrees with $I_m$ unless the next head length $H_{m+1}$ strictly exceeds $V_m$. Denote this exceptional event by $A_{m+1}$. Its probability is at most $2/(m+1)$, by exchangeability of the top two indices after inserting the new observation. As $\mathbb E L_i^2<\infty$, Cauchy–Schwarz gives $$\sum_m \mathbb E[L_{m+1}\mathbf 1_{A_{m+1}}/m]<\infty.$$ Since $C_m\ge\mu m/2$ eventually, the total harmonic weight of discrepant toss times is almost surely finite.

Uniformly for $C_m<n\le C_{m+1}$, the strong law gives $n/(\mu m)\to1$. Thus the harmonic weight of this pair is $L_{m+1}(1+o(1))/(\mu m)$. The error in replacing $L_{m+1}$ by its mean is controlled by $$\sum_m \frac{I_m(L_{m+1}-\mu)}{\mu m},$$ a martingale with summable second moments of increments, and hence almost surely convergent. The same holds for $I_m\equiv1$, so the total weight is $O(\log N)$ up to pair index $N$; the uniform relative $o(1)$ error is therefore $o(\log N)$. Using $\log C_N=\log N+O(1)$, first at pair completions and then interpolating between them, proves the toss-time logarithmic limit. Intersect the events of probability one over $d\ge1$; subtraction gives the claimed masses, and the positive mass at zero implies the stated liminf.

## Relation to prior work

Móri (Móri 1994a, 1994b) solved the separate longest-head versus longest-tail gap questions (Problems 7 and 11), and studied tied maxima and maximal head-run multiplicity (Problem 9) in (Móri 2000). In particular the logarithmic frequency of a unique maximum is already implied by that work; we do not claim novelty for the zero-gap versus positive-gap law alone. The present result treats positive gaps of arbitrary size and gives a full monotone-boundary integral test for Problem 8. Geometric record overshoots and deletion estimates for sample extremes are classical; for the latter see also (Peng, Li, and Nadarajah 2009). No earlier result settling the full stated integral test was identified in the targeted literature and catalogue checks.

## AI Usage

OpenAI Dot developed the record-clock argument, logarithmic distribution calculation, transfer to toss time, and this note. The literature screen distinguished Problems 7, 9 and 11 from the original Problem 8.

## AI Reviewers

An independent review within OpenAI Dot checked the primary scan, record overshoot and record-time bounds, monotone-boundary equivalence, exact geometric summation, covariance estimate, and renewal-time transfer. The argument passed that review. No formal proof-assistant verification or independent human review is claimed.

<div id="refs" class="references csl-bib-body hanging-indent" entry-spacing="0">

<div id="ref-ER1987" class="csl-entry">

Erdős, Paul, and Pál Révész. 1987. “Problems and Results on Random Walks.” In *Mathematical Statistics and Probability Theory, Vol. B*, 59–65. D. Reidel. <https://www.renyi.hu/~p_erdos/1987-26.pdf>.

</div>

<div id="ref-Mori1994a" class="csl-entry">

Móri, Tamás F. 1994a. “On Long Runs of Heads and Tails.” *Statistics & Probability Letters* 19: 85–89. <https://doi.org/10.1016/0167-7152(94)90137-6>.

</div>

<div id="ref-Mori1994b" class="csl-entry">

———. 1994b. “On Long Runs of Heads and Tails II.” *Periodica Mathematica Hungarica* 28: 89–97.

</div>

<div id="ref-Mori2000" class="csl-entry">

———. 2000. “On the Multiplicity of the Sample Maximum and the Longest Head Run.” *Periodica Mathematica Hungarica* 41: 195–212. <https://mori.web.elte.hu/cikkek/csakileg.pdf>.

</div>

<div id="ref-Peng2009" class="csl-entry">

Peng, Zuoxiang, Jiaona Li, and Saralees Nadarajah. 2009. “Almost Sure Convergence of Extreme Order Statistics.” *Electronic Journal of Statistics* 3. <https://doi.org/10.1214/08-EJS303>.

</div>

</div>
