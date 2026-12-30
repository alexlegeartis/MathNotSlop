# Asymptotic ordering of consecutive 213 avoidance in flattened set partitions (2015)

Alexey Kravatskiy

Research led by OpenAI Dot

Let $f_n^\sigma$ count the set partitions of $[n]$ whose standard-form flattening avoids the consecutive pattern $\sigma$, and let $B_n$ be the Bell number. For $r>0$ determined by $re^r=n$, we prove $\log(f_n^{213}/B_n)=-r^2/2+r+O(1)$. In particular, $f_n^{213}/f_n^{321}\to0$ and $f_n^{213}/f_n^{132}\to\infty$, settling the asymptotic ordering question posed by Mansour, Shattuck and Wagner in 2015. The proof combines a local dependence estimate for Poisson boxes with a multiplicative transfer from deterministic to random stopping times.

## Original question and result

In their study of subwords of flattened set partitions, Mansour, Shattuck and Wagner ([Section 4, p. 2004](https://doi.org/10.1016/j.disc.2015.04.023)) ask:

> It would be very interesting to determine where $f_n^{213}$ fits in. Numerically, it seems to be between $f_n^{321}$ and $f_n^{132}$.

To define the statistic, write each block of a partition of $[n]$ increasingly, arrange the blocks by increasing least element, and erase the block delimiters. The resulting permutation is its standard-form flattening. The integer $f_n^\sigma$ counts all underlying set partitions whose flattening avoids the *consecutive* pattern $\sigma$, counting two partitions separately even when their flattenings coincide. The original paper proves $f_n^{321}=B_n$ (Proposition 2.1), and $f_n^{132}/B_n\sim\exp(-r^2/2)$, where $re^r=n$ (Theorem 2.10). Theorem 3.5 gives an ordinary generating-function equation for $f_n^{213}$, without its asymptotic placement.

**Theorem.** With this notation,
$$
 \log(f_n^{213}/B_n)=-r^2/2+r+O(1).
$$
Consequently,
$$
 \frac{f_n^{213}}{B_n}\longrightarrow0,\qquad
 \frac{f_n^{213}}{f_n^{132}}=\Theta(e^r)=\Theta(n/r)\longrightarrow\infty.
$$
Thus the position is strictly between the two neighboring avoidance counts in the asymptotic chain. No leading multiplicative constant for $f_n^{213}$ is claimed.

## Proof

### 1. Random urn model and concentration

Use Stam's classical uniform random-partition generator (Theorem 1 of [Stam (1983)](https://doi.org/10.1016/0097-3165(83)90009-2)). Select integer $M\ge1$ with probabilities
$$
 P(M=m)=m^n/(eB_n m!).
$$
Given $M=m$, let $m$ independent rate-one Poisson processes be boxes. Label their arrivals in chronological order and stop at the superposition's $n$-th arrival $\tau_n$. The sequence of box labels is independent uniform on $\{1,\dots,m\}$. For a specified $k$-block partition, its conditional probability is $(m)_k/m^n$ (zero for $m<k$), where $(m)_k=m!/(m-k)!$. Multiplication by the respective urn probabilities and summation over $m$ gives $1/B_n$. Thus the ratio in the theorem is the probability of avoiding consecutive 213 at $\tau_n$.

Let $m_0=e^r=n/r$ and $\delta=n^{-1/4}$. For some absolute $c>0$,
$$
 P(|M-m_0|>m_0\delta)\le e^{-c\sqrt n}
 \tag{1}
$$
for sufficiently large $n$. To see this, put $v_m=m^n/m!$. The log ratio $\log(v_{m+1}/v_m)=n\log(1+1/m)-\log(m+1)$ strictly decreases in $m$, and on $[m_0/2,2m_0]$ equals $n/m-\log m+O(r^2/n)$. This latter main term is zero at $m_0$, with derivative $-n/m^2-1/m\le-r/(4m_0)$ on that interval. Hence at distances at least $m_0\delta/2$ above or below $m_0$ in the interval, the log ratio has the appropriate sign towards the mode and magnitude at least $c_1r\delta$. In particular the mode is within the inner half-window. Multiplying ratios along the outer half-window on either side shows that edge masses relative to the mode are at most $\exp(-c_2rm_0\delta^2)=\exp(-c_2\sqrt n)$. Monotone ratios beyond the edge bound the tails by the edge mass times a geometric-series factor $O((r\delta)^{-1}+1)$. Rounding integer endpoints has no effect on these inequalities for sufficiently large $n$, and normalizing by at least the modal mass proves (1).

Condition henceforth on any $m$ in the good window. Put $T=n/m$, $\eta=n^{-1/4}$, $t_-=T-\eta$, $t_+=T+\eta$. The Poisson Chernoff bounds for superposition counts at these two fixed times give
$$
 P(\tau_n\notin[t_-,t_+]\mid M=m)
 \le 2\exp(-c_3\sqrt n/r^2).
 \tag{2}
$$
Their means differ from $n$ by $m\eta$, of order $n^{3/4}/r$, and the quadratic exponent is of order $(m\eta)^2/n$. Uniformly over good $m$ and $t\in[t_-,t_+]$,
$$
 t=r+O(r\delta),\quad m e^{-t}=1+O(r\delta),
 \quad m e^{-t}(t^2/2-t)=r^2/2-r+o(1).
 \tag{3}
$$
Here $r=O(\log n)$. All ensuing error estimates are uniform over this window.

### 2. Local conditional probabilities

At fixed $t$, ignore empty boxes and index the $K$ nonempty boxes $1,\dots,K$ by increasing first-arrival times $s_1<\cdots<s_K\le t$. Put $\lambda_i=t-s_i$. All original labelled first times are independent rate-one exponentials. Condition on these times, including those greater than $t$. Subsequent arrivals in nonempty boxes are independent rate-one Poisson processes on their respective $(s_i,t]$; sorting conditioned labelled times preserves this independence.

A consecutive 213 must start at a descent, hence at a block boundary. Let $X$ be the preceding box's last arrival in box $i-1$; the middle letter is $s_i$. If the current box $i$ is nonsingleton, its second point $Y$ is the third letter and the occurrence is exactly $s_i<X<Y\le t$. Call this event $A_i$. If box $i$ is a singleton with $i<K$, the next first point $s_{i+1}$ is the third letter and the occurrence is exactly $s_i<X<s_{i+1}$. Call this $D_i$, and set $D_K=\varnothing$. These exhaust the possible occurrences. The events $E_i=A_i\sqcup D_i$ for $2\le i\le K$ depend, given all first points, only on the processes of boxes $i-1,i$, since $s_{i+1}$ is fixed.

For $x>s_i$ the density of $X$ is $e^{-(t-x)}\,dx$; its earlier possible atom at $s_{i-1}$ is irrelevant. Independently, the probability of $Y\in(x,t]$ is $e^{-(x-s_i)}-e^{-\lambda_i}$. Integrating the product over $s_i<x<t$ gives
$$
 a(\lambda_i)=P(A_i\mid(s_j))=(\lambda_i-1+e^{-\lambda_i})e^{-\lambda_i}.
$$
For $D_i$, integrate the density of $X$ from $s_i$ to $s_{i+1}$ and multiply by the probability of a singleton. This gives
$$
 d_i=P(D_i\mid(s_j))=e^{-\lambda_i}(e^{-\lambda_{i+1}}-e^{-\lambda_i})
 \quad(i<K).
$$
Consequently, with $d_K=0$,
$$
 p_i=P(E_i\mid(s_j))=a(\lambda_i)+d_i\le\lambda_i e^{-\lambda_i},
 \quad d_i\le e^{-2\lambda_{i+1}}\quad(i<K).
 \tag{4}
$$
When $K<2$ all boundary sums are empty. Fix $L=5$; for $x\ge L$, $xe^{-x}<1/8$.

### 3. Local path avoidance bound

Consider any finite indexed sequence of events depending on adjacent independent coordinates. Each $E_i$ is independent of the sigma-field generated by events at indices $\le i-2$, and $E_i\cap E_{i-1}$ is independent of the sigma-field through $i-3$. Put $p_i=P(E_i)$, $J_i=P(E_i\cap E_{i-1})$, let $F_i$ be absence of all events through $i$, and define $q_i=P(E_i\mid F_{i-1})$. Treat missing previous terms as zero. Assume $p_i\le1/8$ for every $i$. By successive conditioning,
$$
 q_i=\frac{p_i-P(E_i\cap E_{i-1}\mid F_{i-2})}{1-q_{i-1}} .
$$
Inductively $q_i\le p_i/(1-q_{i-1})\le2p_i\le1/4$, so conditioning is legitimate, and $q_i\le p_i(1+4p_{i-1})$. Independence of the consecutive pair from $F_{i-3}$ also gives
$$
 P(E_i\cap E_{i-1}\mid F_{i-2})\le J_i/(1-q_{i-2})\le2J_i,
$$
hence $q_i\ge p_i-2J_i$ (the actual numerator is nonnegative). The total avoidance probability is $\prod_i(1-q_i)$. Using bounds on $\log(1-q)$ on $[0,1/4]$ and $2p_ip_{i-1}\le p_i^2+p_{i-1}^2$ proves
$$
 \exp(-\textstyle\sum_i p_i-C\sum_i p_i^2)
 \le P(\cap_i E_i^c)
 \le \exp(-\textstyle\sum_i p_i+2\sum_i J_i)
 \tag{5}
$$
with absolute $C$. Apply this conditionally on first-arrival times.

### 4. Lower bound at fixed time

Let $H$ be the event that no original labelled first-arrival time belongs to $(t-L,t]$. A box whose first arrival is greater than $t$ is still admissible. For $t>L$ write $b=1-e^{-t}(e^L-1)$; $P(H)=b^m=\Theta(1)$ by (3). Conditional on $H$, labelled first times remain independent and have density $e^{-s}/b$ for $s\in[0,t-L]$, with the other allowed mass beyond $t$. All active boxes thus have $\lambda\ge L$. Apply the lower bound (5) to the $E_i$ and average conditionally using Jensen for the exponential; the result is at least
$$
 \exp(-\mathbb E[\sum_i p_i\mid H]-C\mathbb E[\sum_i p_i^2\mid H]).
$$
The expectation of the sum of $a$-terms is at most that over all active boxes (the first is omitted):
$$
 \frac{m e^{-t}}b\int_L^t(u-1+e^{-u})\,du
 =m e^{-t}(t^2/2-t)+O(1).
$$
Use $m e^{-t}=\Theta(1)$, $1/b=1+O(e^{-t})$, and fixed cutoff. By (4) each $d_i$ is bounded by $e^{-2\lambda_{i+1}}$ with distinct next indices, so
$$
 \mathbb E[\sum_i d_i\mid H]\le \frac{m e^{-t}}b\int_L^t e^{-u}\,du=O(1).
$$
Similarly $\mathbb E[\sum_i p_i^2\mid H]\le (m e^{-t}/b)\int_L^t u^2e^{-u}\,du=O(1)$. Include the cost of $H$, obtaining uniformly
$$
 P(\text{avoid 213 at }t\mid M=m)
 \ge \exp(-m e^{-t}(t^2/2-t)-O(1)).
 \tag{6}
$$

### 5. Upper bound at fixed time

Discard all $D_i$ and retain only $A_i$ for $i\ge2$ with $\lambda_i\ge L$; the retained indices form an initial contiguous interval because $\lambda_i$ decreases. Bound a consecutive pair $A_i,A_{i+1}$. Put $s=s_i$, $u=s_{i+1}>s$, and in the middle box $i$ let $Y,Z$ be its second and last arrivals; its number $N$ of post-first arrivals must be positive for $A_i$. Conditional on the entire middle process, the two outside boxes are independent. Event $A_i$ requires $s<X<Y$, of conditional probability at most $e^{-(t-Y)}$, since the preceding box can have no arrival after $Y$. Event $A_{i+1}$ requires $u<Z<W\le t$ where $W$ is the second point in box $i+1$. Its conditional probability is zero when $Z\le u$ and otherwise at most $e^{-(Z-u)}$, since box $i+1$ can have no additional arrival before $Z$. Thus their joint probability is at most
$$
 e^{-(t-u)}\mathbb E[\mathbf{1}_{N\ge1}e^{-(Z-Y)}\mid(s_j)] .
$$
Writing $\lambda=t-s$, the expectation is precisely
$$
 e^{-\lambda}(\lambda+\lambda^2/2).
$$
For $N=1$, $Z=Y$, giving the first term. For $N\ge2$, the joint density of first and last post-first arrivals relative to $s$, at $0<y<z<\lambda$, is $e^{-y}e^{-(\lambda-z)}\,dy\,dz$ (interior arrivals unrestricted). Multiplication by $e^{-(z-y)}$ gives the constant $e^{-\lambda}$; integration yields the second term. Since $\lambda_i\ge\lambda_{i+1}\ge L$ and $(x+x^2/2)e^{-x}$ decreases there (derivative $(1-x^2/2)e^{-x}$),
$$
 P(A_i\cap A_{i+1}\mid(s_j))\le w(\lambda_{i+1}),\qquad
 w(x)=(x+x^2/2)e^{-2x}.
 \tag{7}
$$
The upper bound (5) therefore gives a conditional bound
$$
 C_0\exp\left(\sum_{\mathrm{active}\ \lambda\ge L}[-a(\lambda)+2w(\lambda)]\right).
$$
The first box is absent from the negative probability sum, costing at most fixed $C_0$; each consecutive-joint term is charged to a distinct next box and other positive $w$-terms may be added. This holds even if there are no retained boundaries. Average over unconditioned independent labelled first-arrival times; the bound becomes
$$
 C_0\left(1+e^{-t}\int_L^t e^x[\exp(-a(x)+2w(x))-1]\,dx\right)^m .
$$
The bracket is a positive expectation. On $x\ge L$, $\exp(-a+2w)-1=-a+O(a^2+w)$. The integral of $e^xa(x)$ from $L$ to $t$ equals $t^2/2-t+O(1)$; that of $e^x(a(x)^2+w(x))$ is uniformly bounded because it is bounded by a polynomial times $e^{-x}$. Using $\log(1+v)\le v$ and (3), conclude uniformly
$$
 P(\text{avoid 213 at }t\mid M=m)\le
 \exp(-m e^{-t}(t^2/2-t)+O(1)).
 \tag{8}
$$

### 6. Multiplicative stopping-time transfer

A bound tending to zero on the probability of a changed occurrence cannot transfer this exponentially small probability. Use a multiplicative argument. Write $F(t)$ for no consecutive 213, and $U(t)$ for the number of original labelled boxes with at most one arrival (including empty boxes). Then
$$
 U(t_-)\sim\operatorname{Binomial}(m,(1+t_-)e^{-t_-})
$$
with expectation $O(r)$, so a binomial Chernoff bound gives
$$
 P(U(t_-)>R\mid M=m)\le \exp(-c_4r^2\log r),\quad R=\lceil r^2\rceil .
 \tag{9}
$$
The process $U(t)$ is nonincreasing.

At a current time $v$, deterministic or a stopping time, suppose there are no arrivals to boxes currently with at most one point in an ensuing interval. All additions go to existing boxes already having at least two points; each arrival is a new global maximum at its own insertion. No new blocks are created; their first and second points remain unchanged. A 213 must start at a block boundary; all boundary triples whose preceding last point is unchanged are unchanged (next first or second points and singleton status are unchanged). An updated preceding last point is the new global maximum at its arrival, which cannot start a 213. Thus each insertion preserves $F$ if it held immediately before it, and $F$ persists through the entire interval. This argument uses new maxima at each insertion, not the assertion that every updated last point remains globally maximal at later times.

From a state with $U(v)\le R$, the conditional probability of the restriction over a further interval of length at most $2\eta$ is at least $e^{-2\eta R}=1-o(1)$, by independent Poisson increments or the strong Markov property. Write $\epsilon_n,\zeta_n$ for the failure-probability bounds in (2), (9). For a lower bound use deterministic $t_-$ and forbid arrivals to its at-most-one-count boxes through $t_+$; when $\tau_n$ is in this interval, avoidance persists precisely to that time. Hence
$$
 P(F(\tau_n)\mid M=m)\ge
 e^{-2\eta R}[P(F(t_-)\mid M=m)-\zeta_n]-\epsilon_n .
 \tag{10}
$$
For an upper bound let $E=F(\tau_n)\cap\{t_-\le\tau_n\le t_+\}\cap\{U(t_-)\le R\}$. This event is measurable at $\tau_n$ (the observation of $U(t_-)$ occurs no later than that stopping time on $E$). On $E$, $U(\tau_n)\le R$. Forbid arrivals to those boxes from $\tau_n$ until $t_+$. By the strong Markov property and persistence, $P(F(t_+)\mid M=m)\ge e^{-2\eta R}P(E\mid M=m)$; hence
$$
 P(F(\tau_n)\mid M=m)\le
 e^{2\eta R}P(F(t_+)\mid M=m)+\epsilon_n+\zeta_n.
 \tag{11}
$$
Both errors are uniformly $o(\exp(-r^2/2+r))$, since $r=O(\log n)$. Use (3), (6), (8), and $\eta R\to0$ in (10)–(11) to obtain
$$
 P(F(\tau_n)\mid M=m)=\Theta(\exp(-r^2/2+r))
$$
uniformly on the good $m$-window. Averaging over $M$ and using (1) (whose tail is negligible at the same scale) gives the stated theorem. The urn identity in the first step identifies this probability with $f_n^{213}/B_n$. Theorem 2.10 and Proposition 2.1 of Mansour, Shattuck and Wagner then yield the requested ordering.

## Related work

Callan ([2009](https://arxiv.org/abs/0802.2275)) studied the earlier classical-subsequence avoidance problem for flattened partitions. Mansour and Shattuck ([2022, p. 147](https://pefmath.etf.bg.ac.rs/vol16num1/AADM-Vol16-No1-146-177.pdf)) explicitly distinguish the two enumeration models; their Table 1 (p. 150) and Theorem 5 (p. 168) enumerate distinct flattening words avoiding consecutive 213, rather than all partitions that flatten to those words. For example, on four letters the four distinct admissible flattenings have thirteen underlying partitions in total. Nabawanda and Rakotondrajao ([2020](https://arxiv.org/abs/2011.07304v1)) and Mansour, Nabawanda and Shattuck ([2026](https://arxiv.org/abs/2610.11271v1)) concern distinct flattenings avoiding classical subsequence patterns.

A separate note ([occurrence limit laws](https://mathnotslop.github.io/notes/mansour-shattuck-wagner-flattened-213-312-limit-laws/)) on the occurrence limit-law question from the same 2015 paper uses Stam's urn model, Poisson processes, and the same conditional boundary-event probabilities as in the present proof. Those ingredients are not new here. Its occurrence asymptotics do not give relative estimates for the much smaller probability of zero occurrences. The additional steps here are the sharper integrated adjacent-event estimate, the conditional path-avoidance bound, and the multiplicative stopping-time transfer.

## AI Usage

OpenAI Dot developed the proof and exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original question, the complete mathematical proof, and related literature.
