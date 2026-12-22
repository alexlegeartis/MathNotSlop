# Original question

In the nonpreemptive $\mathrm{GI}/\mathrm{G}/1/K$ queue there are $K-1$ waiting places. Arrivals are renewal; service durations in service order are independent and identically distributed, independent of arrivals, with no bias toward particular service sizes. A job arriving at capacity is lost. Let $c_a^2,c_s^2$ be the squared coefficients of variation of the two duration laws. Nazarathy conjectured:

> “For the GI/G/1/K queue with $\lambda=\mu$ and light-tailed inter-arrival and service times,” $$\gamma^*=\tfrac13(c_a^2+c_s^2)+O(1/K).$$ *[Nazarathy, Conjecture 1, p. 388](https://people.smp.uq.edu.au/YoniNazarathy/pub/questa2011.pdf#page=4) (Nazarathy 2011)*

Here $\gamma^*=\lim_{t\to\infty}\operatorname{Var}(D(t))/\mathbb E D(t)$, with $D(t)$ the departure count. The coefficient above is the corrected journal statement; the conjecture was proposed in 2009.



**Theorem 1**. *If the interarrival and service durations have equal positive means and each has a positive exponential moment, then $\gamma^*$ exists and satisfies the displayed estimate as $K\to\infty$. The result holds from an empty system and in stationarity.*



# Corrected queue and cycles

By rescaling time, suppose both means are one. Write $U,V$ for the duration laws, with variances $a,b$, and $s=a+b$. If $s=0$ the departures have only a bounded timing phase and $\gamma^*=0$. Otherwise sample $U$ at each arrival, including losses, and $V$ at each service start. At coincident times, process completions first and settle any immediate completions before the next arrival. Zero-duration runs are finite almost surely because the means are positive. Write $Q,\alpha,\beta,J$ for the queue length, residual arrival and service clocks, and busy indicator, with $\beta=0$ while idle. Let $I$ be cumulative idle time, $L$ cumulative losses, and $A,D,C$ the arrival, departure, and service-start counts.

Define $X=Q-\alpha+\beta-J$. Between events $dX=dI$, and $X=-\alpha$ while idle. At a loss from $X=K+\beta-1$, first apply a deterministic decrement by one. Then every arrival contributes the centered kick $1-U$; every service start contributes the centered kick $V-1$. A departure to idle alone does not change $X$. An arrival to idle contributes its two kicks in order, through the provisional state $1-U$. These identities follow by updating $Q,\alpha,\beta,J$; all kicks are fresh given the state at their respective updates. Thus $X=X_0+M_S-M_A+I-L$, where $M_A$ and $M_S$ sum $U-1$ and $V-1$, respectively. They are orthogonal martingales, with simultaneous draws revealed in the stated order.

A cycle starts just before processing an arrival to an empty system and ends just before the first such later arrival after the cycle has visited $K$. At both endpoints $Q=\alpha=\beta=J=0$, before new draws. The cycles are independent and identically distributed. Write $\tau$ for the cycle length and use $A,D,C,I,L$ without time arguments for cycle totals. Then $A=D+L,\ C=D$, and the residual service equation gives $$D-\tau=-I-M_S. \tag{1}$$

We record uniform clock bounds and cycle estimates. The fresh draws of either type in an interval of length $t$ are bounded in distribution by one plus the corresponding renewal count in time $t$, since after the first start, service gaps are at least the fresh durations. Thus all fixed count moments are $O((1+t)^m)$, by the exponential bound for a sum of many nonnegative durations to be below $t$. Expected starts in any unit interval are uniformly bounded. A fresh clock drawn in $[0,t]$ exceeds $x$ with probability at most $C(1+t)e^{-c x}$ for the maximum of the clocks, by summing the exponential tail at predictable starts. At a deterministic time later than $\alpha_0+\beta_0$, the residuals themselves have uniformly exponential tails: for a contribution from a fresh start $j$ to $j+1$ time units earlier, its duration must exceed $j+x$ to leave residual greater than $x$. Sum $Ce^{-c(j+x)}$ using the unit-interval count bound. No original residual survives past $\alpha_0+\beta_0$.

From residual sum $u=\alpha+\beta$ and either unfinished cycle phase, use an attempt of duration $u+1+C_0K^2$. After $u+1$, residuals are at most $K/10$ except with exponentially small probability. From such a state, the renewal central limit theorem gives a probability bounded away from zero of visiting $K$ within time $c_0K^2$, if required. Indeed before that visit there are no losses, and the queue is bounded below by the initial queue plus the arrival count minus the possible service count run continuously. The worst-case initial delays change the lower arrival bound by a delay of $K/10$, and the upper service bound by at most one extra event before the undelayed fresh renewals. The independent count difference exceeds $K$ with probability bounded below: its centered scale is $K$, with nonzero limiting variance $c_0 s$. Similarly until first empty there are no idle intervals, and losses only reduce the queue; a count difference below $-K$, using the opposite delays, forces empty. During each $c_0K^2$ test the probability any fresh clock exceeds $K/10$ is $O(K^2 e^{-cK})$. Apply the second test at the first visit to $K$ with moderate residuals, and allow time for the next arrival after empty. Thus the attempt succeeds with a fixed positive probability for $C_0$ large enough, uniformly over starting states.

Restart attempts only on failure. Their number has a geometric tail; conditional residual moments at scheduled endpoints are uniformly bounded by the deterministic-time estimate above, even if the process is run past an earlier cycle end for purposes of the bound. For attempt $j\ge2$, the expected $m$-th residual moment times its occurrence indicator is at most $C_m$ times the probability attempt $j-1$ occurred. Combining with the geometric tail and the count moment bounds proves $E\tau^m=O(K^{2m})$ and all fixed count moments $O(K^{2m})$ at a fresh start. Moreover $E\tau\ge cK^2$: before first reaching $K$, $L=0$ and $I$ grows only with $X\le0$, so $X\le2\sup|M_S-M_A|$. At that hit, $X\ge K-\alpha-1$. Up to $\delta K^2$ the probability any fresh residual exceeds $K/4$ is exponentially small, and Doob’s inequality bounds the squared martingale maximum by $C(\delta K^2+1)$. For small fixed $\delta$ the probability of hitting $K$ by this time is below $1/2$ for large $K$. Hence $E\tau\asymp K^2$.

# Boundaries and clock-event layers

Within an attempt stopped at its scheduled time $T$ or earlier at the cycle end, apply $x^2-Kx$ to $X$. Idle drift contributes at most $-K\,dI$; a loss from $x\ge K-1$ changes the polynomial by $-2x+K+1\le-K+3$. A centered kick contributes its variance in conditional expectation, and the terminal polynomial is bounded below by $-K^2/4$. Consequently $$E(I+L)\le C\bigl(K+(T+1)/K+u+u^2/K\bigr).$$ For $h_c(x)=(x-c)^+$, the nonnegative remainder at a kick $\zeta$ is $$J_c(x,\zeta)=h_c(x+\zeta)-h_c(x)-\mathbf1_{\{x>c\}}\zeta .$$ Idle motion is nonnegative for $h_c$, and losses cost at most one. Taking expectations gives $E\sum J_c\le E L+C(K+u+\log(T+2))$, since $h_c$ is 1-Lipschitz and the expected maximum fresh duration before $T$ is $O(\log(T+2))$. For a nonconstant kick type choose $B$ with $E[\zeta^2\mathbf1_{\{|\zeta|\le B\}}]>0$. For pre-kicks in $[h,h+w]$, integrating $J_c$ over $c\in[h-B,h+w+B]$ contributes exactly $\zeta^2/2$ when $|\zeta|\le B$. This is the area of its triangular remainder. Nonnegativity and fresh kicks then bound the expected number of that type in the layer by $$C(w+1)\bigl(K+u+u^2+(T+1)/K+\log(T+2)\bigr).$$ Summing across the geometric attempts shows that the expected remaining $I+L$ from a state of residual sum $u$ is at most $C(K+1+u^2)$. The expected remaining number of a nonconstant kick type in any layer of width $w$ is at most $C(w+1)(K+1+u^2)$.

For every fixed integer $j\ge0$, the expected remaining values of the weighted regulators $$W_I(j)=\int(1+\alpha)^j\,dI,\qquad
 W_L(j)=\sum_{\text{loss}}(1+\beta)^j$$ are bounded by $C_j(K+\operatorname{poly}_j(u))$. For $W_I$, deterministic $U$ is immediate from the bound on $I$. Otherwise consider a fresh interarrival interval. During service, from its pre-kick state $x=Q_\mathrm{new}+\beta-2$, positive idle time before the next arrival requires $U$ to exceed $\beta$ plus the $Q_\mathrm{new}-1$ future service durations. Exponential moments of $U$ and $E e^{-cV}<1$ give conditional expected payoff $U(1+U)^j\mathbf1_{\{\text{idle before next arrival}\}}$ at most $Ce^{-cx}$, also valid at the idle-arrival state $x=0$. Sum over unit arrival-kick layers. The initial incomplete arrival interval contributes at most $\alpha(1+\alpha)^j$.

For $W_L$, deterministic $V$ is immediate from the loss count bound. Otherwise use a fresh service start with pre-kick state $x=Q_\mathrm{new}-\alpha$. Loss requires $V\ge\alpha$ and at least $K-Q_\mathrm{new}+1$ prospective arrivals in this service. Uniformly in initial residual, their count $N_A(V)$ has exponential tail, by splitting at $V=\epsilon l$ and using the lower tail of $l-1$ fresh gaps to bound $P(N_A(V)\ge l)$. Cauchy–Schwarz and the two necessary conditions bound the conditional expected payoff $(1+V)^jN_A(V)\mathbf1_{\{\text{loss in service}\}}$ by $Ce^{-c'(K-Q_\mathrm{new}+\alpha)}$. Sum over unit service-kick layers. The initial incomplete service contributes at most a polynomial in its fixed residual. These estimates also upper bound partial intervals at a stopping time by their full possible rewards.

From the regenerative start both weighted regulators are $O(K)$ in $L^2$. For the idle weight, integrate ordered pairs of times and condition the remaining payoff at the first time on the state, which there has $u=\alpha$. The remaining expected bound is $C(K+\operatorname{poly}(\alpha))$; apply the first moment bounds with the necessary higher powers. For losses use ordered pairs of loss epochs, including the diagonal separately. After the loss the new $\alpha$ is a fresh independent duration; conditional on the old $\beta$, the remaining bound averages to $C(K+\operatorname{poly}(\beta))$. In particular $$E_B=\int\alpha\,dI+\sum_{\text{loss}}(\beta-3/2)
 \quad\text{and}\quad L
 \quad\text{are }O(K)\text{ in }L^2. \tag{2}$$

# Event averages and departure variance

Let $Z=\operatorname{clip}(X/K,[0,1])$, with $Z_A,Z_S$ the clips at the corresponding pre-kicks. For a fixed Lipschitz function $f:[0,1]\to\mathbb R$, write $F(x)=f(\operatorname{clip}(x/K,[0,1]))$. First, $$E\sum_A f(Z_A)=E\int_0^\tau f(Z)\,dt+O(E\tau/K),
 \qquad
 E\sum_S f(Z_S)=E\int_0^\tau f(Z)\,dt+O(E\tau/K).
 \tag{3}$$ For the first identity telescope $\alpha F(X)$. At a fresh arrival its increment has main term $UF(X_A)$, and its continuous part has main term $-F(X)dt$. All errors are at most $C/K$ times the residual clock times the absolute corrected-queue increment, using the post-clock at the fresh arrival. Their expected sum is $O(E\tau/K)$. To see the clock moment bound used here, charge a fixed power of residual to the interval in which the duration was sampled: conditional on its length $v$, the expected count of opposite-type events it spans is at most $C(1+v)$ by the renewal count bound after the first such event. Continuous moments are bounded by integrating over those intervals. Fresh kick moments are independent of opposite residuals just before drawing them. The number of draws in expectation is $O(K^2)=O(E\tau)$, so the light tails give the required total moment bound. The endpoints vanish and $E U=1$. For $\beta F(X)$, telescope analogously with main terms $VF(X_S)$ and $-JF(X)dt$. The omitted idle part is at most $\|f\|_\infty E I=O(K)$. This proves (3).

Put $\bar f=\int_0^1 f$, and choose $\Phi$ with $\Phi''(z)=f(\operatorname{clip}(z,[0,1]))-\bar f$, $\Phi'(0)=\Phi'(1)=0$. Apply $K^2\Phi(X/K)$ to the split process on a full cycle. Idle and loss contributions in expectation are $O(K)$, by the vanishing derivatives at the two boundaries and the marked-regulator bounds. A stochastic kick gives its mean-zero linear term, quadratic term $\tfrac12(f(Z_\mathrm{pre})-\bar f)\zeta^2$, and error $O(|\zeta|^3/K)$. The expected total error is $O(K)$. Endpoints cancel, so $$aE\sum_A(f(Z_A)-\bar f)+bE\sum_S(f(Z_S)-\bar f)=O(K).$$ By (3) and $a+b>0$, the expected time average of $f(Z)$ is $\bar f+O(K^{-1})$. For $f(z)=z^2$ and $f(z)=(1-z)^2$ this gives $1/3+O(K^{-1})$.

Now apply $g(x)=x-x^2/(2K)$ over the cycle. Let $M_g$ be the linear kick sum and $Q_V=\sum_A(U-1)^2+\sum_S(V-1)^2$. The exact identity is $0=M_g-Q_V/(2K)+I+E_B/K$. Therefore (1), $A=D+L$, and $C=D$ give $$(1+s/(2K))D-\tau=M_*+E_*,
 \quad
 M_*=-M_S+M_g,\qquad
 E_*=E_B/K-aL/(2K)-W/(2K),
 \tag{4}$$ where $W=Q_V-aA-bC$. By (2) and the fourth-moment martingale bound $E W^2=O(K^2)$, $E_*=O(1)$ in $L^2$. The martingale $M_*$ has coefficients $1-X_A/K$ at arrival kicks $1-U$ and $-X_S/K$ at service kicks $V-1$. The isometry and the squared coefficient averages yield $$\frac{E M_*^2}{E\tau}=
 \frac{a E\sum_A(1-X_A/K)^2+b E\sum_S(X_S/K)^2}{E\tau}
 =\frac{s}{3}+O(K^{-1}).$$ Clipping the coefficients for this calculation costs $O(K^{-1})$ by the event-residual moments. Hence $M_*=O(K)$ in $L^2$. Let $v=ED/E\tau$. Equation (4) gives $v=1+O(K^{-1})$. Replacing $E_*$ by $E_*-\tau E E_*/E\tau$ centers the same equation at $v\tau$ and preserves its $O(1)$ $L^2$ bound. Cauchy–Schwarz gives $$\frac{E(D-v\tau)^2}{E\tau}=\frac{s}{3}+O(K^{-1}).$$ The left side is the regenerative reward variance per unit time. Indeed stop the i.i.d. centered cycle sums at the first cycle ending strictly after $t$ and use martingale isometry and the renewal theorem. The difference from the centered time-$t$ count is bounded by the duration and full reward of the containing cycle, uniformly in $L^2$ for fixed $K$, by the third moments of these cycle variables and the bound on renewal starts per unit interval. The rate of the mean count is $v$. Stationary initialization amounts to a length-biased initial cycle, with finite length-biased duration and reward moments, and does not change the rates. Dividing by $v$ and undoing the clock rescaling proves the theorem.

# Related Work

Finite birth–death queues were studied in (Nazarathy and Weiss 2008). The renewal-input problem was posed in (Nazarathy 2011), which suggested a Brownian approximation or regeneration. The infinite-buffer results (Al Hanbali et al. 2011; Nazarathy and Palmowski 2022) give a different coefficient, and the finite-buffer later work (Daley, Leeuwaarden, and Nazarathy 2015; Daley, Nazarathy, and Wang 2026) concerns Markovian many-server scaling or birth–death counts. The proof here uses regeneration with a quantitative layer estimate and does not take a stationary diffusion limit. A targeted search through 2026 did not find an earlier proof of the stated renewal-input bound.

# AI Usage

OpenAI Dot developed the corrected-queue and layer estimates, the departure martingale calculation on regenerative cycles, and the proof text.

# AI Reviewers

Two independent OpenAI research agents checked the clock updates and cycle endpoints, predictable inclusion and the renewal overshoot, the layer and regulator estimates, the exact $O(K^{-1})$ variance calculation, and the published conjecture’s scope.



9 Y. Nazarathy. The variance of departure processes: puzzling behavior and open problems. *Queueing Systems*, 68:385–394, 2011. [2009 report](https://www.eurandom.tue.nl/reports/2009/045-report.pdf); [version of record](https://doi.org/10.1007/s11134-011-9249-7). Y. Nazarathy and G. Weiss. The asymptotic variance rate of the output process of finite capacity birth–death queues. *Queueing Systems*, 59:135–156, 2008. [DOI](https://doi.org/10.1007/s11134-008-9079-4). A. Al Hanbali, M. Mandjes, Y. Nazarathy, and W. Whitt. The asymptotic variance of departures in critically loaded queues. *Adv. Appl. Probab.*, 43:243–263, 2011. [DOI](https://doi.org/10.1239/aap/1300198521). Y. Nazarathy and Z. Palmowski. On busy periods of the critical GI/G/1 queue and BRAVO. *Queueing Systems*, 102:219–225, 2022. [DOI](https://doi.org/10.1007/s11134-022-09858-4). D. J. Daley, J. S. H. van Leeuwaarden, and Y. Nazarathy. BRAVO for many-server QED systems with finite buffers. *Adv. Appl. Probab.*, 47:231–250, 2015. [Preprint](https://arxiv.org/abs/1308.0933). D. J. Daley, Y. Nazarathy, and J. Wang. Second order properties of thinned counts in finite birth–death processes. *Queueing Systems*, 110:17, 2026. [DOI](https://doi.org/10.1007/s11134-026-09974-5).







Al Hanbali, Ahmad, Michel Mandjes, Yoni Nazarathy, and Ward Whitt. 2011. “The Asymptotic Variance of Departures in Critically Loaded Queues.” *Advances in Applied Probability* 43: 243–63. <https://doi.org/10.1239/aap/1300198521>.





Daley, Daryl J., Johan S. H. van Leeuwaarden, and Yoni Nazarathy. 2015. “BRAVO for Many-Server QED Systems with Finite Buffers.” *Advances in Applied Probability* 47: 231–50. <https://arxiv.org/abs/1308.0933>.





Daley, Daryl J., Yoni Nazarathy, and Jiesen Wang. 2026. “Second Order Properties of Thinned Counts in Finite Birth–Death Processes.” *Queueing Systems* 110: 17. <https://doi.org/10.1007/s11134-026-09974-5>.





Nazarathy, Yoni. 2011. “The Variance of Departure Processes: Puzzling Behavior and Open Problems.” *Queueing Systems* 68: 385–94. <https://doi.org/10.1007/s11134-011-9249-7>.





Nazarathy, Yoni, and Zbigniew Palmowski. 2022. “On Busy Periods of the Critical GI/G/1 Queue and BRAVO.” *Queueing Systems* 102: 219–25. <https://doi.org/10.1007/s11134-022-09858-4>.





Nazarathy, Yoni, and Gideon Weiss. 2008. “The Asymptotic Variance Rate of the Output Process of Finite Capacity Birth–Death Queues.” *Queueing Systems* 59: 135–56. <https://doi.org/10.1007/s11134-008-9079-4>.




