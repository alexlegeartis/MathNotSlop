# Increasing convex order fails in three-station polling (2015–2016)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

## Original question and result

A single server visits $N\ge2$ identical stations with an infinite supply of customers. Each customer requires a preparation of duration $B$ and service of duration $A$. Immediately after service a fresh preparation begins. Distinguish cyclic routing $C$ from dynamic routing $D$ (earliest completed preparation, allowing repeated visits to a station). Write $W^C,W^D$ for limiting stationary server waiting times before service.

The [2016 article, §5.1 p.175](https://ir.cwi.nl/pub/25116/server_waiting_times_in_infinite_supply_polling_systems_with_preparation_times.pdf#page=23) of Dorsman, Perel and Vlasiou asks:

> In other words, one might expect that $\mathbb E[\varphi(W^C)]\ge\mathbb E[\varphi(W^D)]$ for any increasing convex function $\varphi$.

The same corrected direction is in [Dorsman’s 2015 thesis, §11.3.1 p.207](https://staff.fnwi.uva.nl/j.l.dorsman/Downloads/thesis.pdf#page=217). The earlier [2013 report, §5.1 p.17](https://www.eurandom.tue.nl/reports/2013/018-report.pdf#page=18) has the reversed sign, evidently a slip given the subsequent established mean comparison. We refute the corrected question, not the sign slip.

**Theorem.** Let $N=3$ and $\varepsilon=10^{-15}$. Independently draw $A$ uniform on $[1,1+\varepsilon]$, and $B$ from the mixture of uniforms on $[1-\varepsilon,1]$, $[3,3+\varepsilon]$, $[4,4+\varepsilon]$, with probabilities $1/100$, $3/100$, $96/100$. There exist unique limiting stationary laws, satisfying $\mathbb E(W^D-1)^+>\mathbb E(W^C-1)^+$. Thus increasing convex order fails with continuous positive durations.

## Embedded recursions

Consider three identical stations under the above rules. Just after a departure, two other stations have residual preparation times $r,s\ge0$ (zero means the preparation is complete or already waiting); the just-served station starts new independent preparation B. For the cyclic case, order the pair (r,s) by the next two stations to be visited in cyclic order. The server waits r to serve the first one, spends the next service duration A, and the next pair comprises the old second station followed by the former just-served station. Thus, writing $x^+=\max(x,0)$,
$$
w_C=r,\qquad T_C((r,s);b,a)=((s-r-a)^+,(b-r-a)^+).
$$
For the dynamic case order the pair nondecreasingly. Let $u\le v\le z$ be the rearrangement of $r,s,b$. Serve the earliest prepared station, waiting w_D=u, followed by service duration a; the remaining two stations are in ordered residual state
$$
w_D=u,\qquad T_D((r,s);b,a)=((v-u-a)^+,(z-u-a)^+).
$$
When several stations are already ready, they all have residual zero and it does not affect the residual multiset which zero is removed. Hence these updates are exact regardless of the identity convention at a tie. Sequentially sampling independent preparation and service durations at departure epochs is equivalent to independent i.i.d. streams at each station: the routing depends only on preparations already drawn, and the new duration is sampled only after the station is served. Both cases are precisely the source's embedded Markov recursions, §2 (VOR p157), with the fresh B omitted from state until drawn. In the cyclic case the full recurrence also agrees with source Eq(1).

## Exact stationary calculation

Initially take $A_0\equiv1$ and $B_0$ with
$$
P(B=1)=1/100,\quad P(B=3)=3/100,\quad P(B=4)=96/100.
$$
Write $p=1/100$. This discrete model is an intermediate step only. Each remaining time after a service lies in $[0,4]$, and five consecutive marks $B=1$ force both residual states to (0,0): every older residual decreases by at least 1 each step until discarded or zero, and a new preparation of duration 1 has residual zero after one service if not selected. This yields a uniform regeneration probability $p^5$ on every disjoint five-step block. Consequently each chain has a unique stationary law and from any initial bounded state it converges to that law: couple all starts using the same inputs and observe that once a reset block occurs they agree forever. A stationary law exists by the finite closed class below or by the two-sided reset construction.

The exact stationary laws from (0,0) are given by the following balance certificates. The three successor columns are evaluated directly from T_C or T_D at b=1,3,4, a=1; each row's arrows carry respective probabilities 1/100,3/100,96/100. The integer weight column gives a positive invariant row after dividing by its sum. These are small, explicitly finite exact balance equations, not a simulation or approximate numerical proof.

Cyclic table (ordered as next two stations; total weight 51400):

| (r,s) | b=1 | b=3 | b=4 | weight |
|---|---|---|---|---:|
| (0,0) | (0,0) | (0,2) | (0,3) | 559 |
| (0,2) | (1,0) | (1,2) | (1,3) | 7500 |
| (0,3) | (2,0) | (2,2) | (2,3) | 9600 |
| (1,0) | (0,0) | (0,1) | (0,2) | 147 |
| (1,2) | (0,0) | (0,1) | (0,2) | 7137 |
| (1,3) | (1,0) | (1,1) | (1,2) | 7200 |
| (2,0) | (0,0) | (0,0) | (0,1) | 96 |
| (2,2) | (0,0) | (0,0) | (0,1) | 288 |
| (2,3) | (0,0) | (0,0) | (0,1) | 9216 |
| (0,1) | (0,0) | (0,2) | (0,3) | 9441 |
| (1,1) | (0,0) | (0,1) | (0,2) | 216 |

All listed successors are in the table. To check balance in integers, for each target take the sum of incoming weights from the $b=1$ column, plus three times the weights from the $b=3$ column, plus 96 times the weights from the $b=4$ column; this equals 100 times the target's weight. For example influx at (0,0) is (559+147+7137+9441+216)+4(96+288+9216)=55900. The same equations for remaining 10 states follow directly from the displayed table. State (0,0) is accessible from each state as noted; hence this unique stationary law is the one governing the limiting embedded wait.

Dynamic table (sorted pair; total weight 179761204):

| (r,s) | b=1 | b=3 | b=4 | weight |
|---|---|---|---|---:|
| (0,0) | (0,0) | (0,2) | (0,3) | 1668937 |
| (0,2) | (0,1) | (1,2) | (1,3) | 24750000 |
| (0,3) | (0,2) | (2,2) | (2,3) | 35289600 |
| (0,1) | (0,0) | (0,2) | (0,3) | 35091063 |
| (1,2) | (0,0) | (0,1) | (0,2) | 23552100 |
| (1,3) | (0,1) | (1,1) | (1,2) | 23760000 |
| (2,2) | (0,0) | (0,0) | (0,1) | 1058688 |
| (2,3) | (0,1) | (0,0) | (0,1) | 33878016 |
| (1,1) | (0,0) | (0,1) | (0,2) | 712800 |

Again check target balance with integer multipliers 1,3,96; all weights positive and sum to indicated denominator. For example influx at (0,0) is 1668937+35091063+23552100+712800+4·1058688+3·33878016=166893700. Each column's contributions verify by direct integer additions. No hidden stationary equation or numerical accuracy assumption.

Under $C$, $w_C=r$ is supported on $\{0,1,2\}$, and its probability at two is $(96+288+9216)/51400=48/257$. Under $D$, $w_D=\min(r,s,B)$ also lies in $\{0,1,2\}$, and equals 2 exactly when the pair is (2,2) or (2,3) with $B\ge3$, independently of the pre-draw state. Thus
$$
\begin{aligned}
E[(W^C_0-1)^+]&=\frac{48}{257},\\
E[(W^D_0-1)^+]&=\frac{99(1058688+33878016)}{100\cdot179761204}
=\frac{216170856}{1123507525},\\
E[(W^D_0-1)^+]-E[(W^C_0-1)^+]
&=\frac{1627548792}{288741433925}>0.005.
\end{aligned}
$$
The final inequality follows directly by cross-multiplication. Here subscript 0 denotes unperturbed model, not an epoch. For clarity the source mean comparison holds here: $\mathbb E W^C=(147+2\cdot96)/514=339/514$, and $\mathbb E W^D=(302339169+2\cdot216170856)/1123507525=734680881/1123507525$, with former strictly larger. What fails is the stronger increasing convex order, with $\varphi(x)=(x-1)^+$.

## Passage to continuous durations

Set $\varepsilon=10^{-15}$. Let independent i.i.d. service times $A_\varepsilon$ be uniform on $[1,1+\varepsilon]$. Independently draw marks $I\in\{1,3,4\}$ with the respective probabilities above for each new preparation; conditional on the mark b, use the continuous uniform distribution
$$
 B_\epsilon\mid I=1\sim U[1-\epsilon,1],\quad
 B_\epsilon\mid I=3\sim U[3,3+\epsilon],\quad
 B_\epsilon\mid I=4\sim U[4,4+\epsilon].
$$
All durations strictly positive and bounded, with continuous (absolutely continuous) laws. Couple each with the corresponding discrete variables $A_0\equiv1$, $B_0=I$ by common marks and independent auxiliary uniform random variables. Thus $|A_\varepsilon-A_0|\le\varepsilon$ and $|B_\varepsilon-B_0|\le\varepsilon$.

Both models in either version have residual pairs in $[0,4+\varepsilon]^2$, since fresh preparations are bounded by $4+\varepsilon$ and every event subtracts a nonnegative amount. In a block of five consecutive I=1, every retained old residual decreases by at least 1 per step (or is removed), and every newly drawn preparation retained after any service has residual zero because its duration is at most 1 and $A\ge1$. By 5 steps all residuals are zero under both policies in both versions, independently of their state at the block's beginning. The marks are independent with p=1/100, so each disjoint five-step block has probability $p^5$ of resetting. By coupling common future inputs, convergence of any two bounded-state initial laws follows from failure probability at most $(1-p^5)^{\lfloor n/5\rfloor}$ and exact agreement after the first reset. A stationary process exists by using a two-sided i.i.d. sequence of all inputs: for a given epoch choose the latest reset-block end before that epoch (almost surely there is one because disjoint blocks succeed independently), initialize the residual pair there at (0,0), and apply the updates up to the epoch. This prescription agrees when starting from any earlier reset; it is translation-equivariant, hence stationary. It holds for both policies and ε values on the same sequence. Therefore these are unique limiting stationary waiting distributions. No continuity of invariant laws is presumed; the coupling below proves a quantitative bound.

Let K be the number of embedded transitions from the latest common reset end before a chosen epoch to the epoch (if it is itself a reset end, K=0). Group the past transitions into disjoint five-step blocks going backwards from the chosen epoch. If J successive blocks fail before a successful block, $K\le5J$. Here J has the geometric failure-count distribution with success probability $p^5$, so $\mathbb E K\le5(1-p^5)/p^5<5p^{-5}$. This bound does not require the latest reset to be a stopping time relative to the future, only the independence of disjoint past input blocks.

We bound the difference of the two ε versions under a fixed policy along a fixed finite history since a common reset, using absolute completion times rather than residuals. Start the clock at time zero with remaining two completion times zero (both already prepared). At each step add the new completion time $T+b$, where T is the most recent departure time, and b the new preparation duration. In C select the first of the two existing completion times in prescribed cyclic order, retain the second and T+b in that order. In D sort all three absolute completion times, select the smallest and retain the other two in sorted order. Given selected time c, wait $w=(c-T)^+$ and the departure time becomes $T'=\max(T,c)+a$. Pre-completed times older than T may be retained as absolute times; truncating them to T yields the identical residual update and waits. Which earlier completed station is selected (ties of zero residual) does not affect the residual multiset or waits. Thus this is a valid representation of the coupled policy using the exact embedded model.

Suppose the absolute departure time and two retained completion coordinates at a step differ between versions by at most d in sup norm. Their three completion coordinates after adding T+b differ by at most $d+\varepsilon$. Sorting on $\mathbb R^3$ is nonexpansive in sup norm (order statistics are coordinatewise monotone and equivariant under common translation), so selection and retained times, for either policy, differ by at most d+ε. The new departure time differs by at most $d+2\varepsilon$ because max is also nonexpansive in sup norm and the service times differ by at most ε. Thus coordinate error at the next step is at most d+2ε. Starting equal at reset, after k transitions $d\le2k\varepsilon$, and the wait computed at that step differs by at most $(d+\varepsilon)+d\le(4k+1)\varepsilon$, since positive part is 1-Lipschitz. This estimate remains valid even when completion times exchange order under the dynamic policy. The absolute completion-time description and shared departure-indexed inputs follow the source’s own [Section 5.2, pp. 175–176, equations (13)–(17)](https://ir.cwi.nl/pub/25116/server_waiting_times_in_infinite_supply_polling_systems_with_preparation_times.pdf#page=23); the quantitative perturbation estimate is the additional argument.

Apply the pointwise estimate from the common reset and average in stationarity. Since stop-loss φ is 1-Lipschitz,
$$
 |E\varphi(W_\epsilon^j)-E\varphi(W_0^j)|
 \le(4 E K+1)\epsilon <(20p^{-5}+1)\epsilon,\quad j=C,D.
$$
For p=1/100, ε=10^{-15}, the sum of the two errors is <0.000401, strictly smaller than the exact unperturbed gap >0.005. Therefore
$$
 E[(W_\epsilon^D-1)^+]>E[(W_\epsilon^C-1)^+].
$$
This violates the literal increasing convex order in the exact source model with continuous A and B and N=3. It answers the entire corrected universal general-N question negatively, without assuming phase-type or numerical approximation. No inference about N=2, which is an older distinct special case, or about every increasing convex φ, except that at least one such φ reverses the proposed universal inequality. The standard mean comparison established by the original authors remains correct.

## Related Work

The proof resolves the corrected general-$N$ conjecture negatively. It does not answer the distinct two-station question of [Vlasiou–Adan (2004/05)](https://pure.tue.nl/ws/files/2373913/580263.pdf#page=15), explicitly reposed in [Litvak–Vlasiou (2010), arXiv:1404.5591v1, p. 21](https://arxiv.org/pdf/1404.5591v1#page=21). Their earlier numerical single-crossing observations and conditional Karlin–Novikoff argument concern two stations. The [2013 conference paper of Perel, Dorsman and Vlasiou](https://www.scitepress.org/Papers/2013/42065/42065.pdf) investigates only cyclic routing. The source’s mean comparison is established in §5.2 and is not new. Later [Hristov et al. (2018)](https://doi.org/10.1017/S0269964817000237) and [Perel–Perel–Yechiali (2020)](https://doi.org/10.1016/j.cor.2019.104809) address nested-session throughput and shortest-arrival/longest-service queueing policies, respectively, rather than the present server waiting-time comparison. The source’s recursions and shared sample-path coupling are credited explicitly.

## AI Usage

OpenAI Dot developed the counterexample, found the finite-state stationary laws, derived the perturbation bound, and prepared the exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original question, all transition and balance equations, the stationary coupling and perturbation argument, and relevant prior work.

## References

[Full bibliography](refs.bib).
