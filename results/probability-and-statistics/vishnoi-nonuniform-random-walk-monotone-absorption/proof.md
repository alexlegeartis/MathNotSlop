# Proof

# Model and mean formula

In Problems 1.1 and 5.1 of [@vishnoi], state $1$ is absorbing, state $n$ jumps uniformly to a lower state, and each intermediate state $i$ jumps uniformly higher with probability $\epsilon_i$ and uniformly lower otherwise. All $\epsilon_i\in[0,1]$ are allowed in our formulas. Denote the hitting time of $1$ by $\tau$ and $T_i=\mathbb E_i\tau$. Expectations are finite since every state has positive probability of reaching $1$ within two steps (if $\epsilon_i=1$, go first to $n$).

For $2\le i<n$ write $a_i=(1-\epsilon_i)/(i-1)$, $b_i=\epsilon_i/(n-i)$, with $a_n=1/(n-1)$ and $b_n=0$. Let $A=n^{-1}\sum T_j$ and $R_i=\sum_{j\le i}T_j-iA$. The first-step equation $T_i=1+a_i\sum_{j<i}T_j+b_i\sum_{j>i}T_j$ and $a_i(i-1)+b_i(n-i)=1$ give $$(1+b_i)R_i=1+(1+a_i)R_{i-1},\qquad R_n=0 .$$ Set $r_i=-R_i$. This immediately yields the exact recurrence and result $$r_n=0,\qquad r_{i-1}=\frac{1+(1+b_i)r_i}{1+a_i},\qquad T_i=r_1+r_{i-1}-r_i\quad (i\ge2).$$ Indeed $A=r_1$ since $T_1=0$. In particular $$T_n=\frac{n-1}{n}+\sum_{i=2}^n\frac1{1+a_i}
       \prod_{j=2}^{i-1}\frac{1+b_j}{1+a_j}.$$ This computes all means in $O(n)$ rational arithmetic operations (not counting bit growth). Increasing any $\epsilon_j$ increases $b_j$, strictly decreases $a_j$, and strictly increases $r_{j-1}$ in the recurrence, hence increases $T_n$. This settles Problem 5.1.

# Asymptotics for constant backward probabilities

Section 6, item 3 of [@vishnoi] asks for absorption-time asymptotics, beginning with a constant choice of the interior backward probabilities (toward larger states), and suggests the value $1/2$. Suppose $\epsilon_i=p$ for $2\le i<n$, where $0<p<1$ is fixed. Then

$T_n\sim \Gamma(2-p)B(p,1-p)n^p,\qquad B(p,1-p)=\int_0^1 x^{p-1}(1-x)^{-p}\,dx.$

In particular, at the suggested parameter,

$\boxed{T_n\sim\frac{\pi^{3/2}}2\sqrt n.}$

To prove this, evaluate the finite mean formula above for the constant vector. Put $P_k=\prod_{j=2}^k(1+b_j)/(1+a_j)$ for $1\le k<n$, with the empty product $P_1=1$. The gamma recurrence gives

$
\begin{aligned}
 P_k&=\prod_{j=2}^k\frac{j-1}{j-p}\left(1+\frac{p}{n-j}\right)\\
 &=\Gamma(2-p)\frac{\Gamma(k)}{\Gamma(k+1-p)}
   \frac{\Gamma(n-1+p)}{\Gamma(n-1)}
   \frac{\Gamma(n-k)}{\Gamma(n-k+p)} .
\end{aligned}
$

Thus for $2\le i<n$ the $i$-th summand, $P_{i-1}/(1+a_i)$, in the formula for $T_n$ is

$s_{n,i}=\Gamma(2-p)\frac{\Gamma(i)}{\Gamma(i+1-p)}
\frac{\Gamma(n-1+p)}{\Gamma(n-1)}
\frac{\Gamma(n-i+1)}{\Gamma(n-i+1+p)}.$

The remaining summand is $(n-1)P_{n-1}/n=O_p(n^{2p-1})=o(n^p)$, by the standard asymptotic $\Gamma(t+r)/\Gamma(t+s)\sim t^{r-s}$ as $t\to\infty$. The additive term $(n-1)/n$ is also $o(n^p)$. All constants in the estimates may depend on the fixed $p$.

On each compact subinterval of $(0,1)$, the difference

$n^{1-p}s_{n,i}-\Gamma(2-p)(i/n)^{p-1}(1-i/n)^{-p}$

tends uniformly to zero over the indices $i$ whose ratios $i/n$ lie in that interval. The gamma-ratio estimate also implies the bound

$s_{n,i}\le C_p i^{p-1}n^p(n-i)^{-p}\qquad(2\le i<n);$

indeed, each ratio divided by its limiting power is bounded for arguments at least one. For $0<\delta<1/2$, the contribution from $i\le\delta n$, after division by $n^p$, is at most $C'_p n^{-p}\sum_{1\le i\le\delta n}i^{p-1}\le C''_p\delta^p$. The contribution from $n-i\le\delta n$ is at most $C'_p n^{p-1}\sum_{1\le j\le\delta n}j^{-p}\le C''_p\delta^{1-p}$, where $j=n-i$. Both bounds vanish as $\delta\downarrow0$. Taking the Riemann-sum limit on $[\delta,1-\delta]$ and then letting $\delta\downarrow0$ proves the formula. Finally, $B(1/2,1/2)=\pi$ and $\Gamma(3/2)=\sqrt\pi/2$.

# Exact distribution

Let $h_i(z)=\mathbb E_i z^\tau$ for $0<z<1$, $H=n^{-1}\sum h_i$ and $R_i=\sum_{j\le i}h_j-iH$. The same first-step argument now gives $$(1+zb_i)R_i=(1+za_i)R_{i-1}-(1-z)H.$$ Set $u_n=0$ and $u_{i-1}=[1+(1+zb_i)u_i]/(1+za_i)$. Then $R_i=(1-z)Hu_i$. Using $h_1=1$ yields $H=[1+(1-z)u_1]^{-1}$, and $$h_i(z)=H[1+(1-z)(u_i-u_{i-1})],\qquad
 h_n(z)=\frac{znH}{n-1+z}.$$ The rational generating functions determine the entire hitting-time distributions.

# Stochastic order from every state

Let $L_r$ denote the first time to reach a state strictly below $r$ from $r$. At any jump crossing down into a prefix $[k]$, conditional on the history and the event of crossing at that step, the landing position is uniform in $[k]$. This is because the down move is uniform among the entire set of lower positions. Thus the crossing location is independent of its duration; the successive strictly descending records form a uniform pure-death chain, with durations at record $q$ distributed as $L_q$ and independent of each next record. The strong Markov property gives successive conditional independence.

Consider two vectors $\epsilon\le\epsilon'$ and induct down in $r$. $L_n=1$ for both. Suppose all $L_q$ for $q>r$ are stochastically ordered. The duration $D_r$ of reaching $[r]$ from a uniform state greater than $r$ is a sum of record durations at levels $q>r$ along the same decreasing-record law. Using common record choices and quantile-coupled durations gives $D_r\preceq_{\rm st}D_r'$; its landing state $J$ is independent uniform on $[r]$.

Starting at $r$, each trial either jumps directly below $r$ with probability $1-\epsilon_r$ and cost one, or jumps up with probability $\epsilon_r$, then pays an excursion of duration $D_r$ plus one for its initial jump. The excursion lands at $J$; $J<r$ ends the passage, while $J=r$ starts a fresh independent trial. Couple decisions by common uniforms, landing states by a common uniform $J$, and excursion durations by the ordered coupling. Every simultaneous excursion has no smaller cost under $\epsilon'$, with identical retry event. If the smaller walk ends with direct down, the larger either ends directly or takes an additional excursion. Until that exit, a direct down in the larger walk cannot occur while the smaller walks up. Consequently $L_r\preceq_{\rm st}L_r'$.

Induction proves the order for every record duration. Finally concatenate durations along common descending records all the way to state $1$. This yields stochastic dominance of $\tau$ from every initial state. We claim strict ordering of the means from state $n$ (for distinct parameter vectors) but not from unreachable lower states.

#### Scope and prior.

The source's matrix inverse and special-family estimates are prior. The stochastic order concerns absorption, not expected position at a fixed time (Problem 5.4). The constant-parameter asymptotic addresses the explicitly suggested family in Section 6, item 3, not arbitrary vectors depending on $n$. The finite mean formula was established in the initial version of this note; the added asymptotic is its evaluation.

#### AI Usage.

OpenAI Dot derived the scalar recurrences, record-duration coupling, and constant-parameter asymptotic evaluation.

#### AI Reviewers.

Independent mathematical and primary-source review checked the recurrences, coupling and endpoint parameters. A separate independent OpenAI Dot review checked the constant-parameter asymptotic, its source scope and priority.
