# The historical question

For a Markov chain on the positive integers with $P(k,j)=0$ for $j\le k$, put $$\tau(n)=\sup_k\sum_{j\ge k+n+1}P(k,j),\qquad
 G(k,l)=\sum_{t\ge0}P^t(k,l).$$ Theorem 4.1 of (Spitzer 1967) (p. 318) assumes $\sum_n n\tau(n)<\infty$, constant bounded harmonic functions, and a solution $Pf-f=1$ with bounded increments. It concludes $$f(n)-f(k)=\sum_{l\ge1}[G(k,l)-G(n,l)].$$ The concluding question on p. 320 explicitly asks whether the tail condition can be relaxed to $\sum_n\tau(n)<\infty$ while retaining the strictly increasing chain and bounded harmonic condition.

<div class="theorem">

**Theorem 1**. *For every nonincreasing nonnegative envelope $a(n)$ with $\sum_n a(n)<\infty$ and $\sum_n n a(n)=\infty$, such a chain exists with $\tau(n)\le a(n)$ for all $n\ge6$ and a bounded-increment solution $f$, but the stated series is divergent for some two starting states.*

</div>

<div class="proof">

*Proof.* Number the positive integers in layers $r\ge0$: $$A_r=4r+1,\quad A'_r=4r+2,\quad B_r=4r+3,\quad B'_r=4r+4 .$$ Let $f$ be the layer index. The ordinary transition sends both $A$ states to $A_{r+1}$ and both $B$ states to $B_{r+1}$. These transitions increase the integer and increase $f$ by one.

Choose $R\ge1$ so that $\sum_{d\ge R}a(8d)\le1/2$ and $2d a(8d)\le1/2$ for all $d\ge R$; this is possible by summability and monotonicity. Moreover $\sum_d d a(8d)=\infty$, since the original weighted sum on $[8d,8d+7]$ is bounded above by $8(8d+7)a(8d)$.

Construct successive finite blocks $j\ge1$, with starting layer $s_j$ and heavy layers $s_j,\ldots,N_j-1$, where $N_j=s_j+H_j$ and $H_j\ge R$ will be large. Set $s_1=0$. At an $A_r$ in a heavy layer with $d=N_j-r\ge R$, replace the ordinary rule by $$\begin{array}{c|c}
 \text{destination}&\text{probability}\\ \hline
 A_{r+2d}&p_d=a(8d)\\
 A'_r&(2d-1)p_d\\
 A_{r+1}&1-2dp_d
 \end{array}$$ and keep all other heavy transitions ordinary. This maintains expected increment of $f$ equal to one, since the long jump adds $2d$ and the auxiliary step adds zero. Integers increase strictly.

After each heavy block put ordinary guard layers $N_j,\ldots,N_j+H_j$ and a mixing gate $g_j=N_j+H_j+1$. At gate entries $A_{g_j},B_{g_j}$ move to the next layer in the same lane with probability $3/4$, opposite lane with probability $1/4$. Gate auxiliary states move ordinarily. Put $s_{j+1}=g_j+1$. Long jumps have maximal destination layer $N_j+H_j$, so no path can skip the gate. All nongrouped moves advance the integer by at most six, while a long jump of size $8d>n$ has probability $a(8d)\le a(n)$. This proves the claimed tail envelope. The mean layer increment is always one, so $Pf-f=1$, and $|f(k+1)-f(k)|\le1$.

#### Bounded harmonics.

Any bounded harmonic $h$ has values at successive pairs of gate states related by the matrix with diagonal $3/4$ and off-diagonal $1/4$, by bounded-time optional stopping. Within each block the lane stays fixed, and each next gate is reached. The difference of the two values at one gate is half the next difference, so boundedness forces every difference to vanish. The common values agree between gates, and each state reaches some future gate. Thus $h$ is constant.

#### Divergence.

Choose $H_j$ large enough that $$\frac12\sum_{d=R}^{H_j}d a(8d)\ge2^{2j}.$$ At the integer threshold $m_j=4N_j$, the $B$ lane exits into layer $N_j$ exactly. In the $A$ lane, visiting the heavy layers in succession before the first long jump is certain (an auxiliary step moves to the usual next layer). The first long jump with remainder $d$ lands in layer $N_j+d$. The expected overshoot in layers is $$b_j=\sum_{d=R}^{H_j} d p_d\prod_{t=d+1}^{H_j}(1-p_t)
 \ge\tfrac12\sum_{d=R}^{H_j}d a(8d)\ge 2^{2j}.$$ The inequality follows from $\prod(1-p_t)\ge1-\sum p_t$. Starting from $A_0$ and $B_0$, the difference in the probabilities of the $A$ lane at block $j$ is $2^{-(j-1)}$. Thus their expected exit-layer indices differ by $2^{-(j-1)}b_j\to\infty$.

For $T_m=\min\{t\ge0:X_t>m\}$, the process $f(X_t)-t$ is a martingale and $T_m$ is bounded (strict integer growth). Every transition has finite support, so integrability for bounded time is automatic. Since both starting $f$ values are zero, $$\mathbb E_{A_0}T_{m_j}-\mathbb E_{B_0}T_{m_j}
 =\mathbb E_{A_0}f(X_{T_{m_j}})-\mathbb E_{B_0}f(X_{T_{m_j}})\longrightarrow\infty .$$ But strict growth gives $\mathbb E_kT_m=\sum_{l\le m}G(k,l)$, as in Spitzer’s Eq. (4.7). At the thresholds $4g_j$, both paths enter gate layer $g_j$ exactly, so the difference of expected crossing times, and hence the partial sum, is zero. Therefore the proposed series fails to converge. ◻

</div>

For instance $a(n)=n^{-2}$ suffices. The obstruction is sharp as a universal envelope condition; no claim is made that the weighted assumption is necessary for any one particular chain. The new ingredient is the paid rare long jump combined with sparse gates that erase bounded harmonic distinctions while retaining enough transient lane information to make overshoot differences diverge.

# AI Usage

OpenAI Dot selected and screened the historical question, derived the four-state layered chain and sharp envelope construction.

# AI Reviewers

The root independently checked the original conditions and identity, strict transitions, tail bounds, martingale and gate harmonic argument, and nonconvergent partial sums. No human peer review or formal verification is claimed.

<div id="refs" class="references csl-bib-body hanging-indent" entry-spacing="0">

<div id="ref-spitzer" class="csl-entry">

Spitzer, Frank. 1967. “Renewal Theorems for Markov Chains.” In *Proceedings of the Fifth Berkeley Symposium on Mathematical Statistics and Probability*, II, Part 2:311–20. University of California Press. <https://projecteuclid.org/euclid.bsmsp/1200513474>.

</div>

</div>
