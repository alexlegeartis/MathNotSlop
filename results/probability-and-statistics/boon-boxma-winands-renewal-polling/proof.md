# Original question

Boon, Boxma and Winands (M. Boon, Boxma, and Winands 2011, sec. 4.2) considered a server visiting $N$ queues in cyclic order. Each switch takes $Ss_i$, with fixed ratios $s_i$ summing to one; $S$ tends to infinity at fixed subcritical load. They conjectured:

> “A cyclic polling system with general (renewal) arrival processes converges to a deterministic cyclic system when the deterministic switch-over times tend to infinity.” *[Boon, Boxma and Winands, Conjecture 4.2 and Open Problem 2 (2011)](https://arxiv.org/pdf/1408.0142#page=5)*

Their §§2, 4 define the starting policy class by the Poisson branching property: the output populations replacing the initial customers are iid with one fixed generating function. Replacing Poisson input by renewal input need not preserve this property, even for ordinary exhaustive service. We separate the unrestricted extrapolation from two sufficient conditions in the renewal system.

# A two-queue counterexample

Both switch-over times are $S/2$, for large even integers $S$, and both service times are $1/2$. At queue 2 serve just the customers present at the gate. At queue 1, an independent fair coin at each visit chooses one half of a service interval. Serve all initial customers and, recursively, all their queue-1 descendants born during the chosen half of an eligible parent’s service. Other queue-1 arrivals wait for the next visit. Eligible families can be served depth first.

For independent Poisson inputs, at every service start the numbers of queue-1 arrivals in the chosen and other halves and queue-2 arrivals in the whole interval are independent Poisson variables. Crucially, their joint law is the same under either value of the visit coin. Strong Markov at consecutive starts makes the vectors iid conditional on either coin. Grouping by initial family gives iid replacements with the same generating function under both choices. The rule therefore has the stated Poisson branching property.

Now use independent stationary periodic renewals of periods $1$ and $16$. First work in a frame with queue-1 arrival offset $1/8\bmod 1$ and service starts on $\tfrac12\mathbb Z$. The grid is preserved by service and switch times. In this frame every queue-1 arrival during service lies in the first half, so the common coin makes the visit either exhaustive or gated. The total load is $17/32$.

Let $X_k$ be the backlog at the $k$-th queue-1 poll, $V_k$ its busy duration, and $U_k$ the following queue-2 busy duration. Periodic counts differ from length times rate by at most one. In an exhaustive visit $2V_k\le X_k+V_k+1$; a gated visit has $V_k=X_k/2$. Using the time between the two successive queue-2 gates, we obtain $$V_k\le X_k+1,\qquad
 S-1\le X_{k+1}\le S+U_k+X_k/2+2,\qquad
 U_{k+1}\le (S+U_k+V_{k+1})/32+1/2.$$ Thus $S-1\le X_k\le3S,\ U_k\le S/4$ is forward invariant for $S\ge16$, and can be initialized with $X_0=S$ and queue 2 empty at that poll. The second queue’s count at a queue-1 poll is at most $2U_k$. The reachable embedded state, given by both counts and the grid clock modulo 16, is finite, so an invariant poll law exists. Its cycles are bounded for fixed $S$.

After an exhaustive coin, $X_{k+1}\le S+U_k+1\le 5S/4+1$, because the queue was empty at the end of the visit. After a gated coin, arrivals since its last gate give $X_{k+1}\ge S+X_k/2-1\ge 3S/2-3/2$. A stationary poll law therefore gives at least half the mass to each of two separated ranges for $X_k/S$. This precludes a deterministic scaled cycle at the polls.

Here is a stationary construction with independent input phases. In the grid frame hold queue 2’s offset $u\bmod16$ fixed. Choose the invariant poll law by Cesàro averaging from the initial state above; the finite transition data are piecewise constant in $u$. Suspend that law by cycle-length bias and a uniform time within the cycle. Translating from the grid frame to the time observation subtracts the same phase $\theta\bmod16$ from both input offsets. Time stationarity makes that phase uniform on the orbit. Mix these stationary systems over a uniform $u\in[0,16)$. The input phases thus have representation $$((1/8-\theta)\bmod1,(u-\theta)\bmod16),
 \qquad u,\theta\ \text{independent uniform on }[0,16),$$ and are independent uniforms on their respective periods. Null boundary ties may be omitted. The separated-range bounds hold at every fixed offset under poll stationarity, hence also in the mixture.

# A stationary renewal limit

Consider independent stationary renewal inputs of rates $\lambda_i>0$, iid service times of positive finite means $b_i$, and fixed cyclic setups as above. Write $\rho_i=\lambda_i b_i$ and assume $\rho=\sum_i\rho_i<1$. As in the original problem, assume a stationary system with finite workload for each $S$. Do not inspect a pending customer’s service size to decide whether to serve it. We consider either condition at each queue:

1.  Select each initial customer independently with probability $p_{i,0}>0$, or select a rounded fraction $p_{i,0}$ of the queue. Serve the selected generation 0, then subsequent generations in order. Admit each arrival during service of generation $k$ independently with fixed probability $p_{i,k+1}$ into the next generation; defer all others.

2.  In the actual renewal system, conditional on $q$ customers at the poll, the exiting count is a sum of $q$ iid variables with one fixed integrable law of mean $m_i<1$.

The first condition includes gated, exhaustive, fractional exhaustive and binomial forms. The second requires only the marginal replacement law at a queue, not multitype independence.



**Theorem 1**. *Under the law seen at a poll of queue 1, queue counts and times scaled by $S$ converge over each fixed number of cycles to a deterministic periodic trajectory. Its cycle length is $c=(1-\rho)^{-1}$, and visit $i$ lasts $\rho_i c$. In coordinates $x_j=b_j q_j/S$, a visit at $i$ of duration $a_i x_i$ and the switch after it act by $$x\longmapsto x+(\boldsymbol\rho-e_i)a_i x_i,\qquad
 x\longmapsto x+s_i\boldsymbol\rho,$$ respectively. In the two cases, $$a_i=p_{i,0}\sum_{h\ge0}\rho_i^h\prod_{r=1}^h p_{i,r},
 \qquad
 a_i=(1-m_i)/(1-\rho_i),$$ respectively. At an ordinary stationary time the limiting cycle has uniform phase.*



#### Moving the input law to polls.

Stationary busy occupation is $\rho$: workload conservation, the renewal-reward law and finiteness of stationary workload give the limit of the time-averaged busy fraction in probability. It is bounded, so its expectation is $\rho$, without an integrability assumption on workload. If $\nu_S$ is the queue-1 poll intensity, switch occupation gives $S\nu_S=1-\rho$. Palm inversion gives mean cycle length $1/\nu_S=Sc$, so the scaled cycle length is tight.

Ordinary stationary renewal counts, arriving work and independently marked arrivals satisfy the functional law of large numbers on bounded scaled windows. To use it at the polls, call a poll bad if a centered increment in its window of radius $MS$ exceeds $\varepsilon S$. Every time in the $S$-interval following a bad poll is then bad in its own enlarged window of radius $(M+1)S$. Those following intervals are disjoint, giving $$(1-\rho)\Pr^{\mathrm{poll}}(\mathrm{bad\ on\ radius\ }MS)
 \le \Pr^{\mathrm{time}}(\mathrm{bad\ on\ radius\ }(M+1)S)\to0.$$ Service sizes can be sampled in service-start order, independently with their original distributions. They remain fresh at the poll: in the Palm sum of polls in a deterministic interval each start is a stopping time, and inclusion is determined at that start. The uniform strong law of each service list and its inverse now give an $o_{\mathbb P}(S)$ error between busy time and $b_i$ times the completed service count on bounded scaled windows. The largest service in $O(S)$ draws is $o_{\mathbb P}(S)$, also by the uniform strong law.

#### The visit maps.

Departures per cycle divided by $S$ are tight by the mean cycle bound and inverse service law. Conditional on a large initial queue of size $q$, in case 1 with probability bounded below a positive fraction of the $q$ customers is selected and served. For Bernoulli selection this follows from $M\le q$ and $\mathbb E[M\mid q]=p_{i,0}q$. In case 2, the conditional Markov bound at $(1+m_i)q/2$ gives the same conclusion for departures. Thus counts at own polls divided by $S$ are tight. At the cycle start every later queue count is no larger than its own poll count in that cycle, so the whole initial vector is tight.

In case 1 the marked-arrival and service laws imply that each fixed generation $h$ takes scaled time $x_i p_{i,0}\rho_i^h\prod_{r=1}^h p_{i,r}+o_{\mathbb P}(1)$. To pass to all generations, bound the remaining service by the pending work of the next generation plus all arriving work during that remaining time. The uniform laws and $\rho_i<1$ bound the scaled remainder by that pending scaled work divided by $1-\rho_i$, up to $o_{\mathbb P}(1)$. First localize the cycle length to a bounded scaled window, then use the geometric factor and tightness. In case 2 the fixed iid law gives $q_i^+=m_iq_i^-+o_{\mathbb P}(S)$ by the ordinary law of large numbers, uniformly for bounded $q_i^-/S$ (use Markov when $q_i^-/S$ is small). Count conservation gives $b_i(q_i^+-q_i^-)=-(1-\rho_i)V_i+o_{\mathbb P}(S)$. Both yield the stated durations and maps.

#### Stationary convergence.

Each linear visit map is nonnegative, since $a_i(1-\rho_i)\le1$, and removes mass $(1-\rho)a_ix_i$ from a nonnegative vector. Apply the linear part of a cycle to $e_j$. Before visit $j$ its $j$-th coordinate is at least one, since earlier visits only increase it. Thus the cycle matrix has all column sums at most $1-(1-\rho)\min_i a_i<1$; the affine cycle map $F$ is a strict $\ell^1$ contraction. Successive stationary scaled poll vectors obey $X'_S=F(X_S)+o_{\mathbb P}(1)$. Tightness and equal marginal laws make every subsequential limit $F$-invariant. Iterating $F$ proves that the sole invariant law is the point mass at its fixed point. The same uniform laws give path convergence and the state between visits. Flow balance on the limiting cycle gives durations $\rho_i c$ and $c=1+\sum_i\rho_i c$. The scaled lengths converge with their exact mean $c$, so they are uniformly integrable. Palm inversion gives the uniform ordinary-time phase.

#### Tagged FCFS delay.

At queue $i$ set the local gate phase to zero, write $v=\rho_i c$, and let $s$ be the scaled arrival phase. For exhaustive service the delay is $(1-\rho_i)(v-s)$ for $0<s<v$, and $c-s+\rho_i(s-v)$ for $v<s<c$. These are the current workload during service and the residual time to the next poll plus preceding arrivals during the switch-away interval. For gated service the delay is $c-s+\rho_i s$ throughout $0<s<c$. The sample-path FCFS identities converge uniformly away from the gate and departure phases by the primitive laws above. For exhaustive service the initial workload is the work of its first $q_i$ services, so equals $b_iq_i+o_{\mathbb P}(S)$; the remaining preceding work uses the renewal-reward law.

The stationary arrival expectation is $\nu_S/\lambda_i$ times the poll-Palm expectation of the sum over queue-$i$ arrivals in its cycle, by stationary mass balance. The scaled empirical arrivals converge to $\lambda_i\,ds$ by the Palm input law. Their total divided by $S$ has exact mean $\lambda_i c$ and converges to that constant, so is uniformly integrable; vanishing phase collars do not contribute. The limits are therefore uniform on $[0,(1-\rho_i)c]$ for exhaustive service and $[\rho_i c,c]$ for gated service.

# Related Work

Winands (Winands 2011, Theorem 3.3) proved the large switch-over limit for Poisson input and the original note describes its antecedents. Hu, Dong and Perry (Hu, Dong, and Perry 2022) prove stationary fluid and optimal control results under Poisson input. Boon, van der Mei and Winands (M. A. A. Boon, Mei, and Winands 2017, sec. 3.5) discuss the corresponding large-setup fluid regime in a routing model. The present comparison concerns fixed-load renewal input, not a heavy-traffic limit. The counterexample does not challenge those Poisson theorems or the positive result under a fixed replacement law for the actual renewal arrivals.

# AI Usage

OpenAI Dot constructed the service-half branching rule and its phase-lock counterexample, and derived the Palm transfer, contractive cycle argument and tagged-arrival limit.

# AI Reviewers

An independent OpenAI research agent checked the original scope, the finite-state stationary counterexample and independence of arrival phases, and the Palm and fluid convergence arguments. The review clarified that iid replacement requires a fixed integrable law, not just a fixed mean.





Boon, Marko A. A., Rob D. van der Mei, and Erik M. M. Winands. 2017. “Heavy Traffic Analysis of Roving Server Networks.” *Stochastic Models* 33: 171–209. <https://doi.org/10.1080/15326349.2016.1226142>.





Boon, Marko, Onno J. Boxma, and Erik M. M. Winands. 2011. “On Open Problems in Polling Systems.” *Queueing Systems* 68: 365–74. <https://doi.org/10.1007/s11134-011-9247-9>.





Hu, Yue, Jing Dong, and Ohad Perry. 2022. “Asymptotic Optimality of the Binomial-Exhaustive Policy for Polling Systems with Large Switchover Times.” *The Annals of Applied Probability* 32 (6): 4803–48. <https://arxiv.org/abs/2005.08840>.





Winands, Erik M. M. 2011. “Branching-Type Polling Systems with Large Setups.” *OR Spectrum* 33: 77–97. <https://doi.org/10.1007/s00291-009-0174-7>.




