# Original question

Write $D_n$ for the time from a stationary departure leaving $n$ customers in an $M/G/s$ queue until the next departure. Veeger, Kerner, Etman and Adan conjectured that if the service failure rate is increasing (decreasing), then

> “the sequence $D_n$ is stochastically decreasing (increasing) in $n\ge s$.” *[Conjecture 2, p. 358](https://doi.org/10.1007/s11134-011-9240-3) (Veeger et al. 2011)*

The conditioning is at a departure, not at an arbitrary observation time. The decreasing-failure-rate counterexample below refutes Conjecture 2. It does not concern the question about asymptotic means in Conjecture 1.



**Theorem 1**. *Consider a two-server FCFS queue with Poisson arrival rate $5$ and a mixture of exponential service times with rates $(1,10,20)$ and probabilities $(1,3,6)/10$. The service failure rate is strictly decreasing. In stationarity, $$\mathbb P(D_7>t)<\mathbb P(D_6>t)
 \qquad(0<t\le 10^{-6}).$$*



Let $\alpha_i$ be the phase probabilities and $r_i$ the rates. The failure rate is the mean of $r_i$ under weights proportional to $\alpha_i e^{-r_i t}$. Its derivative is minus the variance under those weights, which is strictly negative. The mean service time is $m=4/25$, so even the queue with only one server is stable.

# Departure rates and regeneration

When a departure leaves $n\ge2$ customers, a fresh job starts at the just-freed server. Its phase is independent with law $\alpha$. Conditional on the phase $j$ in the other server, memorylessness gives residual service $\mathrm{Exp}(r_j)$, and no subsequent arrival can change either of these services before the next departure. Thus $D_n$ is a mixture of exponentials with rates $r_i+r_j$. Write $h_n$ for the conditional mean of $r_j$. The right derivative of the survival probability at zero is $-151/10-h_n$.

The Markov state records $n$ and the unordered pair of running phases, or a single phase at $n=1$. Waiting service times can be assigned independently and revealed only on starting service. An empty queue is a regeneration state. Start a busy period with one job of phase law $\alpha$. Let $C_n$ denote the expected number of departures leaving $n$ during the busy period, and $R_n$ the expected sum of the rate of the other occupied server at those departures. Renewal reward, applied to the two stationary departure intensities, gives $h_n=R_n/C_n$. The following bounds will be certified: $$3.19011<h_6<3.19013,\qquad
 3.19445<h_7<3.19447.
 \tag{1}$$ All the mixture rates of $D_n$ are at most $40$. The inequalities $1-u\le e^{-u}\le1-u+u^2/2$ for $u\ge0$ and (1) give $$\mathbb P(D_7>t)-\mathbb P(D_6>t)
 \le -(h_7-h_6)t+800t^2
 < -0.00432t+800t^2.$$ This is negative throughout the claimed interval.

# An analytic truncation bound

We stop the busy-period calculation at the first state with $B=200$ customers. To bound the reward lost at that boundary, set $$\theta=\tfrac23,\qquad
 u_i=\frac{r_i}{r_i-\theta},\qquad z=\sum_i\alpha_i u_i.$$ For $n\ge2$ define $F(n,i,j)=z^{n-2}u_i u_j$, and set $F(1,i)=u_i$. When $n\ge2$, an arrival multiplies $F$ by $z$, and a departure of phase $i$ multiplies $F$ in conditional mean by $1/u_i$, whether or not a replacement starts. The generator divided by $F$ is therefore $$5(z-1)-2\theta<0,\qquad z>6/5.$$ These two rational inequalities follow from $u=(3,15/14,30/29)$. In the embedded jump chain, $F$ is a nonnegative supermartingale during an excursion from level $2$ until level $1$ or $B$. It starts at most $9$ and is at least $z^{B-2}$ on reaching $B$. Optional stopping at a bounded number of jumps and then passage to the limit bound the probability of reaching $B$ during one excursion by $9(5/6)^{B-2}$.

For the same service requirements and arrival times, a work-conserving one-server queue cannot empty before the two-server queue’s first empty time. Indeed, while the latter is nonempty, it drains total remaining work at rate at least one. For initial work $x$, compensation at the one-server empty time truncated at time $t$, and nonnegativity of the remaining work, give a mean time to empty at most $x/(1-5m)=5x$. Starting with a fresh job, this bounds expected departures during the two-server busy period by $1+5m/(1-5m)=5$, and bounds expected entrances into level $2$ from level $1$ by the same number. Summing the conditional excursion bounds gives a busy-period probability of hitting $B$ at most $45(5/6)^{B-2}$.

From a given state with $n\ge2$, the expected initial work is at most $2+(n-2)m$. The same comparison and compensation bound the expected total remaining departures by $5n+42$; at level $1$ they give at most $26$. The strong Markov property at the first hit of $B$ now bounds the reward lost in any one of $C_6,R_6,C_7,R_7$ by $$45(5/6)^{B-2}(5B+42)\cdot20<10^{-9}.
 \tag{2}$$ For the reward $R_n$, the factor $20$ is the largest phase rate. The same departure-count bound gives expected embedded jumps before killing at most $2(5B+42)=2084$ from every uncensored state: each jump is an arrival or a departure.

# Integer calculation

In the jump chain killed at $0$ or $B$, let $P$ be the matrix restricted to the $1191$ unabsorbed states and $b$ the conditional mean one-step reward for one of the four quantities above. The expected total reward vector $v$ satisfies $v=b+Pv$. The supplied `verify.js` uses only integers: each transition denominator is ten times the state’s total rate, and each numerator is ten times the corresponding transition rate. Starting from zero, at each state it updates the stored integer $V$ to $\lfloor S b+PV\rfloor$ in place, where $S=10^{12}$. After a sweep with no changes, $w=V/S$ has residual $0\le b+Pw-w<1/S$ entrywise. Summing residuals until killing, or iterating the Bellman equation, gives $0\le v-w\le2084/S$, without floating-point assumptions. Adding (2) leaves an error below $10^{-8}$ in each full reward at the initial phase mixture.

On the scale $10^{13}$, the script obtains the following lower endpoints; adding $100000$ to each gives upper endpoints. $$\begin{array}{c|r|r}
 n&C_n&R_n\\ \hline
 6&273745159696&873279738896\\
 7&207938365438&664249999214
 \end{array}$$ The script checks (1) after $656$ sweeps by integer cross-multiplication.

# Related Work

Veeger et al. illustrate Conjecture 2 with two-phase services (Veeger et al. 2011, sec. 4); Kerner studies the one-server residual service law (Kerner 2008). Neither settles the multiserver question. The separate asymptotic-mean conjecture in (Veeger et al. 2011, sec. 3) is untouched.

# AI Usage

OpenAI Dot developed the counterexample, analytic bounds and exact verifier.

# AI Reviewers

An independent OpenAI research agent checked the source, proof and truncation bounds, and replayed the exact certificate.





Kerner, Yoav. 2008. “The Conditional Distribution of the Residual Service Time in the $M_n/G/1$ Queue.” *Stochastic Models*. <https://doi.org/10.1080/15326340802232210>.





Veeger, Casper, Yoav Kerner, Pascal Etman, and Ivo Adan. 2011. “Conditional Inter-Departure Times from the M/G/s Queue.” *Queueing Systems* 68: 353–60. <https://doi.org/10.1007/s11134-011-9240-3>.




