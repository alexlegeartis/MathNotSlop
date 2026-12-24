# Proof

# Model and mean formula

In Problems 1.1 and 5.1 of [@vishnoi], state $1$ is absorbing, state $n$ jumps uniformly to a lower state, and each intermediate state $i$ jumps uniformly higher with probability $\epsilon_i$ and uniformly lower otherwise. All $\epsilon_i\in[0,1]$ are allowed in our formulas. Denote the hitting time of $1$ by $\tau$ and $T_i=\mathbb E_i\tau$. Expectations are finite since every state has positive probability of reaching $1$ within two steps (if $\epsilon_i=1$, go first to $n$).

For $2\le i<n$ write $a_i=(1-\epsilon_i)/(i-1)$, $b_i=\epsilon_i/(n-i)$, with $a_n=1/(n-1)$ and $b_n=0$. Let $A=n^{-1}\sum T_j$ and $R_i=\sum_{j\le i}T_j-iA$. The first-step equation $T_i=1+a_i\sum_{j<i}T_j+b_i\sum_{j>i}T_j$ and $a_i(i-1)+b_i(n-i)=1$ give $$(1+b_i)R_i=1+(1+a_i)R_{i-1},\qquad R_n=0 .$$ Set $r_i=-R_i$. This immediately yields the exact recurrence and result $$r_n=0,\qquad r_{i-1}=\frac{1+(1+b_i)r_i}{1+a_i},\qquad T_i=r_1+r_{i-1}-r_i\quad (i\ge2).$$ Indeed $A=r_1$ since $T_1=0$. In particular $$T_n=\frac{n-1}{n}+\sum_{i=2}^n\frac1{1+a_i}
       \prod_{j=2}^{i-1}\frac{1+b_j}{1+a_j}.$$ This computes all means in $O(n)$ rational arithmetic operations (not counting bit growth). Increasing any $\epsilon_j$ increases $b_j$, strictly decreases $a_j$, and strictly increases $r_{j-1}$ in the recurrence, hence increases $T_n$. This settles Problem 5.1.

# Exact distribution

Let $h_i(z)=\mathbb E_i z^\tau$ for $0<z<1$, $H=n^{-1}\sum h_i$ and $R_i=\sum_{j\le i}h_j-iH$. The same first-step argument now gives $$(1+zb_i)R_i=(1+za_i)R_{i-1}-(1-z)H.$$ Set $u_n=0$ and $u_{i-1}=[1+(1+zb_i)u_i]/(1+za_i)$. Then $R_i=(1-z)Hu_i$. Using $h_1=1$ yields $H=[1+(1-z)u_1]^{-1}$, and $$h_i(z)=H[1+(1-z)(u_i-u_{i-1})],\qquad
 h_n(z)=\frac{znH}{n-1+z}.$$ The rational generating functions determine the entire hitting-time distributions.

# Stochastic order from every state

Let $L_r$ denote the first time to reach a state strictly below $r$ from $r$. At any jump crossing down into a prefix $[k]$, conditional on the history and the event of crossing at that step, the landing position is uniform in $[k]$. This is because the down move is uniform among the entire set of lower positions. Thus the crossing location is independent of its duration; the successive strictly descending records form a uniform pure-death chain, with durations at record $q$ distributed as $L_q$ and independent of each next record. The strong Markov property gives successive conditional independence.

Consider two vectors $\epsilon\le\epsilon'$ and induct down in $r$. $L_n=1$ for both. Suppose all $L_q$ for $q>r$ are stochastically ordered. The duration $D_r$ of reaching $[r]$ from a uniform state greater than $r$ is a sum of record durations at levels $q>r$ along the same decreasing-record law. Using common record choices and quantile-coupled durations gives $D_r\preceq_{\rm st}D_r'$; its landing state $J$ is independent uniform on $[r]$.

Starting at $r$, each trial either jumps directly below $r$ with probability $1-\epsilon_r$ and cost one, or jumps up with probability $\epsilon_r$, then pays an excursion of duration $D_r$ plus one for its initial jump. The excursion lands at $J$; $J<r$ ends the passage, while $J=r$ starts a fresh independent trial. Couple decisions by common uniforms, landing states by a common uniform $J$, and excursion durations by the ordered coupling. Every simultaneous excursion has no smaller cost under $\epsilon'$, with identical retry event. If the smaller walk ends with direct down, the larger either ends directly or takes an additional excursion. Until that exit, a direct down in the larger walk cannot occur while the smaller walks up. Consequently $L_r\preceq_{\rm st}L_r'$.

Induction proves the order for every record duration. Finally concatenate durations along common descending records all the way to state $1$. This yields stochastic dominance of $\tau$ from every initial state. We claim strict ordering of the means from state $n$ (for distinct parameter vectors) but not from unreachable lower states.

#### Scope and prior.

The source's matrix inverse and special-family estimates are prior. The stochastic order concerns absorption, not expected position at a fixed time (Problem 5.4).

#### AI Usage.

OpenAI Dot derived the scalar recurrences and record-duration coupling.

#### AI Reviewers.

Independent mathematical and primary-source review checked the recurrences, coupling and endpoint parameters.
