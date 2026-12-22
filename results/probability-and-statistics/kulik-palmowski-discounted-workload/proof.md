# Original conjecture

Let $W(u)$ be the workload in a stable single-server queue, with load $\rho<1$. Let $\tau$ be the time to the next empty state. For $\theta>0$ the authors discounted the running cost $f(W(u))$ by $e^{-\theta u}$. Writing $\mathcal S$ for the class of subexponential service distributions, they proposed:

> “Assume that $F\in\mathcal S$ and $f(x)=x^k$. Then, $$\mathbb P\!\left(\int_0^\tau e^{-\theta u}f(W(u))\,du>x\right)
>  \sim\mathbb P\!\left(\tau>\sqrt[k]{\frac{\theta x}{(1-\rho)^k}}\right).$$ ” *[Conjecture 4.2, 2011 preprint p. 6](https://arxiv.org/pdf/1102.1095v1#page=6) (Kulik and Palmowski 2011, 280)*

Section 2 describes the queue as stationary, while the heuristic and its busy-period tail formula refer to the busy period from its first arrival. The counterexample holds under either convention. It concerns the subexponential Conjecture 4.2, not the light-tailed Open Problem 4.2.

# The counterexample



**Theorem 1**. *Fix $1/2<\beta<1$. Let service times have tail $\mathbb P(S>s)=e^{-s^\beta}$ in an $M/G/1$ queue with Poisson rate $\lambda>0$, mean service $m=\mathbb ES$, and $c=1-\lambda m>0$. Let $X=W(0)$ be either a fresh service requirement or the stationary workload. Put $\tau=0$ if $X=0$, and otherwise let $\tau$ be the time when the workload first hits zero. For $\theta,k>0$ define $$R_k=\left(\theta\int_0^\tau e^{-\theta u}W(u)^k\,du\right)^{1/k}.$$ Then $\mathbb P(R_k>y)\sim\mathbb P(X>y)$. For some $d>0$ and all sufficiently large $t$, $$\mathbb P(\tau>t)\ge
 e^{d t^{2\beta-1}}\mathbb P(X>ct).$$ In either convention $\mathbb P(R_k>y)/\mathbb P(\tau>y/c)\to0$.*



#### The two initial distributions.

At a busy-period start $X$ has the distribution of $S$. At a stationary time, the Pollaczek–Khinchine representation is a geometric sum of equilibrium service requirements. The geometric count has mean $\lambda m/c$ and the equilibrium service tail is $m^{-1}\int_y^\infty e^{-s^\beta}ds$. This tail is subexponential, so the geometric-sum tail equivalence (Embrechts, Goldie, and Veraverbeke 1979, Corollary 3) yields $$\mathbb P(X>y)\sim\frac{\lambda}{c}\int_y^\infty e^{-s^\beta}ds
 \sim \frac{\lambda}{c\beta}y^{1-\beta}e^{-y^\beta}.$$ In both models $X$ is independent of future Poisson arrivals and their service marks. We use that tails asymptotic to a power of $y$ times $e^{-y^\beta}$ are subexponential and long-tailed. For the middle region of a convolution, one can use $u^\beta+(y-u)^\beta-y^\beta\ge(1-\beta)u^\beta$ for $u\le y/2$; shifts of at most $y^\varepsilon$, $0<\varepsilon<1-\beta$, leave the tail asymptotically unchanged.

#### The discounted tail.

Write $A_j>0$ for future arrival times and $S_j$ for their marks. Extend the workload by zero after $\tau$. Since the workload cannot decrease faster than rate one, it dominates $(X-u)_+$. It is bounded above by $X+\sum_{A_j\le u}S_j$. With the probability measure $\theta e^{-\theta u}du$ and $p=\max(1,k)$, monotonicity of $L^p$ norms and the triangle inequality show that $$R_k\le X+Z,\qquad
 Z=\sum_j e^{-(\theta/p)A_j}S_j.$$ For $k\ge1$, the $L^1$ norm of $(X-u)_+$ is at least $X-1/\theta$. For $0<k<1$, the inequality $(1-v)^k\ge1-v$ on $[0,1]$ gives $R_k^k\ge X^k(1-1/(\theta X))$ when $X\ge1/\theta$. The tangent inequality for the convex power $1/k$ then gives $R_k\ge X-1/(k\theta)$, which also holds for $X<1/\theta$. Thus $R_k\ge X-C$ for a constant $C$.

The Poisson integral $Z$ has finite mean and Lévy measure tail $$\nu(y,\infty)=\frac{\lambda p}{\theta}
 \int_y^\infty \frac{e^{-s^\beta}}s\,ds
 \sim\frac{\lambda p}{\theta\beta}y^{-\beta}e^{-y^\beta}.$$ The normalized Lévy measure on $(1,\infty)$ has a subexponential tail. By Embrechts, Goldie and Veraverbeke (Embrechts, Goldie, and Veraverbeke 1979, Theorem 1), $\mathbb P(Z>y)\sim\nu(y,\infty)=o(\mathbb P(X>y))$. For any $0<\epsilon<1$, choose $b$ so that beyond $b$ the tail of $Z$ is at most $\epsilon$ times that of $X$. Then $Z$ is stochastically dominated by $b+BX'$, with $B$ an independent Bernoulli variable of mean $\epsilon$ and $X'$ an independent copy of $X$. Independence and the subexponential convolution property give $$\limsup_{y\to\infty}\frac{\mathbb P(X+Z>y)}{\mathbb P(X>y)}
 \le (1-\epsilon)+2\epsilon.$$ Sending $\epsilon$ to zero and using the lower bound $X-C$ proves the discounted-tail equivalence.

#### A moderate fluctuation of arrivals.

Let $V(u)=\sum_{A_j\le u}S_j$, and $N_t$ be the number of arrivals in $(0,t]$. For small fixed $a>0$, change only the arrival rate on $[0,t]$ to $\lambda_t=\lambda+(2a/m)t^{\beta-1}$. Under this law the event $$E_t=\left\{
   \sup_{u\le t}|V(u)-\lambda_t m u|\le \tfrac a2 t^\beta,\
   N_t\le\lambda_t t+(a/m)t^\beta
 \right\}$$ has probability $1-o(1)$. Indeed the compensated compound Poisson martingale has variance $\lambda_t t\mathbb ES^2$ at time $t$, and Doob’s inequality and the Poisson variance bound both give error $O(t^{1-2\beta})$. If $X>ct-a t^\beta$, the tilted mean workload $X+(\lambda_t m-1)u$ is decreasing for large $t$ and is larger than $a t^\beta$ throughout $[0,t]$. Thus $E_t$ ensures the unreflected path $X+V(u)-u$ is positive throughout and $\tau>t$.

Put $\delta=\lambda_t-\lambda$. The likelihood of the original law relative to the tilted law on $[0,t]$ is $\exp(\delta t)(\lambda/\lambda_t)^{N_t}$. Using $\log(1+\delta/\lambda)\le\delta/\lambda$ on $E_t$ bounds its logarithm below by $-6a^2 t^{2\beta-1}/(\lambda m^2)$. Since $X$ is independent of the arrivals, this gives $$\mathbb P(\tau>t)\ge (1-o(1))
 e^{-6a^2 t^{2\beta-1}/(\lambda m^2)}
 \mathbb P(X>ct-a t^\beta).$$ In either model the logarithm of the ratio of this last initial-work tail to $\mathbb P(X>ct)$ is $(\beta c^{\beta-1}a+o(1))t^{2\beta-1}$. For sufficiently small $a>0$, this linear gain exceeds the quadratic likelihood cost. This proves Theorem 1. The variable in the conjectured left side is $R_k^k/\theta$, so take $y=(\theta x)^{1/k}$.

# Regularly varying service times

The distinction between initial conditions already matters when the service tail $\overline F(y)$ is regularly varying of index $-\alpha$, $\alpha>1$. If the queue starts a fresh busy period, then $$\tag{1}
 \mathbb P(R_k>y)\sim
 \left[1+\lambda\int_0^\infty
 e^{-\alpha\theta a/k}\mathbb P(\tau>a)\,da\right]\overline F(y).$$ This coefficient is smaller than $1+\lambda\mathbb E\tau=1/c$, the coefficient of $\mathbb P(\tau>y/c)$ by the ordinary busy-period tail theorem (De Meyer and Teugels 1980; Zwart 2001). At a stationary time, in contrast, the conjectured equivalence holds in this regularly varying regime.

To prove (1), set $r=\min(1,k)$, $q=\theta r/k$, and count the initial service as arrival $A_0=0$. Call an arrival eligible if it belongs to the first busy period. The norm argument above for $k\ge1$, or subadditivity of the power $k$ for $k<1$, gives $$R_k^r\le\sum_{\text{eligible }j}e^{-qA_j}S_j^r.$$ At an eligible jump the remaining workload dominates $(S_j-u)_+$ at lag $u$, so $R_k^r\ge e^{-qA_j}(S_j-C)_+^r$ for each eligible $j$. There are almost surely no arrival-completion ties, and eligibility is determined before seeing the service mark. At a fixed horizon $T$, Poisson compensation and regular variation give the mean count of eligible jumps satisfying $e^{-qA_j}(S_j-C)_+^r>y^r$, divided by $\overline F(y)$, tending to $$H_T=1+\lambda\int_0^T e^{-\alpha\theta a/k}\mathbb P(\tau>a)\,da.$$ The same is true with $C=0$. The chance of two such jumps is $O(\overline F(y)^2)$, by ignoring eligibility and using the second factorial moment of the thinned Poisson process and the independent initial service. This proves the lower bound with $H_T$.

For the upper bound, a sum of the eligible terms up to $T$ exceeding $u$, with no single term larger than $(1-\epsilon)u$, requires two terms larger than $\epsilon u/(n+1)$ if there are $n$ arrivals after the initial one. Given $n$, ignore eligibility and discounts and use independent marks to see this is $o(\overline F(u^{1/r}))$. The conditional error is bounded by $(n+1)\overline F((u/(n+1))^{1/r})$, whose ratio to $\overline F(u^{1/r})$ is bounded by a polynomial in $n+1$ by Potter bounds, also when the smaller argument stays bounded. The Poisson count has all these moments. Consequently the finite-horizon sum has the same tail coefficient $H_T$ as its maximum, by letting $\epsilon$ decrease to zero.

For the part after $T$, drop eligibility. The resulting Poisson integral has Lévy tail $$\frac{\lambda}{q}\int_{u e^{qT}}^\infty
     \overline F(v^{1/r})\,\frac{dv}{v}
 \sim\frac{\lambda k}{\alpha\theta}
       e^{-\alpha\theta T/k}\overline F(u^{1/r}).$$ Its distribution has the same tail by (Embrechts, Goldie, and Veraverbeke 1979, Theorem 1). Splitting a threshold $u$ into $(1-\epsilon)u$ and $\epsilon u$, then letting $T\to\infty$ before $\epsilon\downarrow0$, proves (1).

In the stationary model the preceding $X-C$ and $X+Z$ comparison instead gives tail $\mathbb P(X>y)$: the shot-noise tail is $O(\overline F(y))$, while the stationary workload tail is asymptotic to $(\lambda/c)\int_y^\infty\overline F(s)\,ds$. The rate of busy-cycle starts is $\lambda c$, so the stationary residual has tail $\lambda c\int_t^\infty \mathbb P(\tau_{\mathrm{busy}}>s)\,ds$. At $t=y/c$, the ordinary busy-period tail formula makes this asymptotic to the same integrated service tail.

# Related Work

Borovkov, Boxma and Palmowski (Borovkov, Boxma, and Palmowski 2003) found workload-area tail asymptotics over an ordinary busy period without discounting. Baltrūnas, Daley and Klüppelberg (Baltrūnas, Daley, and Klüppelberg 2004) and Denisov and Shneer (Denisov and Shneer 2010) studied ordinary busy-period tails and the restrictions on replacing a busy period by one rescaled service time. The time-discounted area in Conjecture 4.2 is different. We bound it by initial work and independent discounted future work, and compare it with a busy-period event under a tilted arrival rate. This also covers the stationary residual interpretation. The regularly varying calculation uses the standard single-large-jump mechanism for stochastic integrals (compare Hult and Lindskog (Hult and Lindskog 2007)), with the eligibility and time weighting of arrivals made explicit.

# AI Usage

OpenAI Dot developed the discounted Poisson-integral comparison and the arrival-rate change of measure, and checked that the counterexample applies to both initial-state conventions. Dot also computed the regularly varying tail coefficients by separating eligible large jumps from the discounted late arrivals.

# AI Reviewers

A separate OpenAI research agent checked the source statement, the workload bounds, the discounted tail equivalence and the moderate-deviation likelihood calculation. An independent OpenAI research agent also checked the regularly varying coefficient and stationary comparison.





Baltrūnas, A., D. J. Daley, and C. Klüppelberg. 2004. “Tail Behaviour of the Busy Period of a GI/GI/1 Queue with Subexponential Service Times.” *Stochastic Processes and Their Applications* 111: 237–58. <https://doi.org/10.1016/j.spa.2004.01.005>.





Borovkov, A. A., O. J. Boxma, and Z. Palmowski. 2003. “On the Integral of the Workload Process of the Single Server Queue.” *Journal of Applied Probability* 40: 200–225. <https://doi.org/10.1239/jap/1044476835>.





De Meyer, A., and J. L. Teugels. 1980. “On the Asymptotic Behaviour of the Distributions of the Busy Period and Service Time in M/G/1.” *Journal of Applied Probability* 17: 802–13. <https://doi.org/10.2307/3212973>.





Denisov, Denis, and Seva Shneer. 2010. “Global and Local Asymptotics for the Busy Period of an M/G/1 Queue.” *Queueing Systems* 64: 383–93. <https://doi.org/10.1007/s11134-010-9167-0>.





Embrechts, Paul, Charles M. Goldie, and Noël Veraverbeke. 1979. “Subexponentiality and Infinite Divisibility.” *Zeitschrift für Wahrscheinlichkeitstheorie Und Verwandte Gebiete* 49: 335–47. <https://doi.org/10.1007/BF00535504>.





Hult, Henrik, and Filip Lindskog. 2007. “Extremal Behavior of Stochastic Integrals Driven by Regularly Varying Lévy Processes.” *Annals of Probability* 35: 309–39. <https://doi.org/10.1214/009117906000000548>.





Kulik, Rafał, and Zbigniew Palmowski. 2011. “Tail Behaviour of the Area Under a Random Process, with Applications to Queueing Systems, Insurance and Percolations.” *Queueing Systems* 68: 275–84. <https://doi.org/10.1007/s11134-011-9242-1>.





Zwart, A. P. 2001. “Tail Asymptotics for the Busy Period in the GI/G/1 Queue.” *Mathematics of Operations Research* 26: 485–93. <https://doi.org/10.1287/moor.26.3.485.10584>.




