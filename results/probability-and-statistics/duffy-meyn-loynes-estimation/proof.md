# Original question

For a stationary ergodic increment process $X$ of negative mean, Lindley’s recursion $W_j=(W_{j-1}+X_j)_+$ has a stationary waiting time. Under the conditions of Glynn and Whitt (Glynn and Whitt 1994), its logarithmic tail exponent $\theta_*$ is the positive crossing of zero by $$\lambda(\theta)=\lim_{n\to\infty}
       n^{-1}\log\mathbb E e^{\theta\sum_{j=1}^n X_j}.$$ Suppose the observations are $X_1,\ldots,X_n$, without a specified parametric model. Duffy and Meyn (K. R. Duffy and Meyn 2011, sec. 2) ask for a common estimator as follows:

> Does there exist, in broad generality, one sequence of estimators satisfying the speed-$n$ LDP (3), with a good rate function $J$ such that $J(x)=0$ exactly at $x=\theta_*$? *[Duffy and Meyn, Conjecture 1 (2009; published 2011)](https://mural.maynoothuniversity.ie/id/eprint/6216/1/KD-loynes-exponent.pdf#page=2)*

Their §3 explicitly envisages both unbounded and dependent increments, beyond the bounded i.i.d. block and finite-state Markov settings they treat. Their §4 tests the $D/M/1$ model. We use the root conditions of their Theorem 1: the limiting log-mgf is finite near its positive root, differentiable there with positive derivative, and finite-block exponential moments are finite there. An LDP with the specified unique zero implies weak consistency, by applying its upper bound to closed sets away from the root.



**Theorem 1**. *Let $P$ be the increment law $\operatorname{Exp}(2)-1$, and write $\eta=\theta_*(P)$. For any estimator weakly consistent across the i.i.d. class just described, every speed-$n$ LDP rate function at $P$ is zero throughout $[0,\eta]$.*

*There also exist two strictly stationary ergodic bounded regenerative increment laws with distinct exponents satisfying the same root conditions. For any estimator, the sum of its error probabilities in disjoint fixed accuracy neighborhoods is bounded below by $c/n$ for all large $n$, for some $c>0$.*

*Both conclusions hold for increments, stationary waits, or joint observations of these.*



# The i.i.d. obstruction

Here $M_P(\theta)=2e^{-\theta}/(2-\theta)$ for $\theta<2$, and $\eta\in(1,2)$. Fix $0<\beta<\eta$, put $E_k=[k,k+1)$, and set $$Q_k=(1-\delta_k)P+\delta_k P(\,\cdot\,\mid E_k),
 \qquad \delta_k=e^{-\beta k}.$$ For large $k$ the mean is still negative, since its change is $O(k\delta_k)$. The mgf has the same domain and a unique positive simple unit crossing. At fixed $0<\theta<\beta$ the added mgf contribution tends to zero, while at fixed $\beta<\theta<\eta$ it is at least $e^{(\theta-\beta)k}$. Thus $\theta_*(Q_k)\to\beta$. Convexity of relative entropy in its first argument gives $$D(Q_k\Vert P)\le
 \delta_k\log[1/P(E_k)]
 =\delta_k\{2(k+1)-\log(1-e^{-2})\}\longrightarrow0.$$

Let $I$ be a closed interval with $\beta$ in its interior and $\eta\notin I$. Under $Q_k$, for each sufficiently large fixed $k$, weak consistency puts the estimate in $I$ with probability tending to one. The log likelihood divided by $n$ converges under $Q_k^n$ to $D(Q_k\Vert P)$. On its intersection with the event that the log likelihood is at most $n(D(Q_k\Vert P)+\varepsilon)$, change measure to obtain $$P^n(\widehat\theta_n\in I)\ \ge\
 e^{-n(D(Q_k\Vert P)+\varepsilon)}(1-o(1)).$$ An independent randomization seed cancels from the likelihood. Taking $n\to\infty$ at fixed $k$, then $\varepsilon\downarrow0$ and $k\to\infty$, gives logarithmic rate zero at the fixed base law $P$. The closed-set LDP upper bound forces $\inf_I J_P=0$. Shrinking $I$, lower semicontinuity gives $J_P(\beta)=0$, and then also the endpoints.

For stationary waits or joint observations, consider the complete record, consisting of the initial wait and the next $n$ increments. Its law is $\nu_R\times R^n$ under $R=P,Q_k$, where $\nu_R$ is the stationary workload law, independent of future increments. Its restriction to $(0,\infty)$ has a density by the one-step recursion. Under $P$, there is an atom at zero: for some integer $m$, $\Pr_P(W_0\le m/2)>0$, and the next $m$ increments can all be at most $-1/2$, independently. From zero the next increment has strictly positive density on $(0,\infty)$, so stationarity gives a strictly positive workload density there. In particular $\nu_{Q_k}\ll\nu_P$. The initial log likelihood is finite $Q_k$-almost surely; after division by $n$ it vanishes in probability. The same lower bound thus holds for every estimator on the observable data.

#### A general zero interval.

The same proof for increments applies to an i.i.d. base $P$ with finite negative mean, unbounded positive support, and a positive simple mgf crossing $\eta$ in the interior of its domain. Let $$b(P)=\sup\{\beta>0:
      \mathbb E_P\exp(c e^{\beta X})<\infty
      \text{ for some }c>0\},\qquad \sup\varnothing=0.$$ If $b(P)<\eta$, then every such rate function vanishes on $[b(P),\eta]$. Indeed, for any $b(P)<\beta<\eta$ there are arbitrarily large $k$ with $P(E_k)>0$ on which $e^{-\beta k}\log[1/P(E_k)]$ tends to zero. Otherwise $P(E_k)\le \exp(-c_0 e^{\beta k})$ eventually, including the empty intervals, and summing over them would give a finite double-exponential moment for $0<c<c_0e^{-\beta}$. Use these $k$ in the construction above. The workload argument is asserted only for the shifted exponential base.

# A bounded regenerative pair

For $h=1,2$, use i.i.d. blocks $(h,-1,\ldots,-1)$ with $L$ negative positions. In both models $L=0$ with probability $1/2$; otherwise $L=8+H$, where $\Pr(H\ge j)=(j+1)^{-2}$ for integers $j\ge0$. Use the stationary version: length bias the block at the origin and choose a uniform position in it, with ordinary independent blocks on either side. An invariant event restricts at the marker cross-section to an invariant event of the i.i.d. block shift, so the stationary process is ergodic. Write $m=\mathbb E(L+1)$. The mean $(h-\mathbb E L)/m$ is negative.

For $\theta>0$ define $r=r_h(\theta)>-\theta$ by $$\mathbb E e^{\theta(h-L)-r(L+1)}=1.$$ The left side decreases continuously from $e^{\theta(h+1)}>1$ at $r=-\theta$ to zero. The function $\mathbb E e^{\theta(h-L)}$ starts at one, has negative initial derivative, is strictly convex, and diverges at infinity. It has a unique positive unit crossing $\theta_h$, where $r_h(\theta_h)=0$. Since the function strictly increases in $h$ at positive $\theta$, $\theta_2<\theta_1$. The tilted block law in the display has exponential tails; implicit differentiation gives $$r_h'(\theta_h)=
 \frac{\mathbb E_{\mathrm{tilt}}(h-L)}{\mathbb E_{\mathrm{tilt}}(L+1)}>0.$$ The numerator is the positive derivative at the cycle crossing.

For completeness, $r_h$ is the actual limiting log-mgf for $\theta>0$. Start observations on a marker and let $a_n$ be the mgf of the first $n$ increments. Conditioning on the completed first block gives a renewal equation with kernel $\Pr(L=\ell)e^{\theta(h-\ell)}$ at length $\ell+1$ and remainder $z_0=1$, $z_n=\Pr(L+1>n)e^{\theta(h-n+1)}$ for $n>0$. Dividing by $e^{rn}$ gives a probability renewal kernel of span one and finite mean, and a summable remainder. Its renewal sequence $u_n$ satisfies $u_n\le1$ and converges to the positive reciprocal mean. The convolution formula, using $z_0=1$, therefore bounds $a_ne^{-rn}$ above and away from zero for large $n$.

At stationarity let $D$ count the negatives before the first marker. Conditional on $D<n$, the mgf contribution is $e^{-\theta D}a_{n-D}$; for $D\ge n$ it is $e^{-\theta n}$. Since $r>-\theta$ and $\Pr(D=0)=1/m$, the same exponential rate holds. For $\theta<0$, the rate is $-\theta$: all increments are at least $-1$, and the all-negative record has polynomial probability as computed below. At zero the rate is zero. In particular, both processes meet the root conditions, with different Loynes exponents.

Each model assigns exactly $$m^{-1}\mathbb E (L-n+1)_+\asymp n^{-1}$$ to the same all-negative length-$n$ record, by counting starting positions in the stationary block. To include waits, choose an integer $B$ for which the stationary wait just after a marker is at most $B$ with positive marker-Palm probability $q_h$ in both models. It is determined by the past and the marker value $h$, independent of the current $L$. After $B$ negatives the wait is zero until the next marker. Starting strictly after those $B$ negatives gives a common all-negative, all-zero record of probability at least $q_h m^{-1}\mathbb E(L-n-B+1)_+\asymp n^{-1}$, even if the initial wait is included. Given this common record, one output cannot lie in two disjoint accuracy neighborhoods. The sum of error probabilities is therefore $\gtrsim n^{-1}$. Two good rate functions with unique zeros would instead make both fixed closed error sets exponentially unlikely. This proves the second assertion.

# Related Work

Glynn and Whitt (Glynn and Whitt 1994) give the tail-exponent identification. Duffy and Metcalfe (K. Duffy and Metcalfe 2005) derive estimator LDPs under boundedness and mixing. Duffy and Williamson (K. R. Duffy and Williamson 2015, sec. 7) give an i.i.d. LDP for a specific empirical-mgf estimator and show that its rate may have multiple zeros. The first obstruction above applies to every estimator consistent on the class, even at Duffy and Meyn’s $D/M/1$ base. The regenerative pair does not satisfy the bounded-i.i.d.-block or finite-state Markov assumptions of their positive results. We do not rule out ordinary weak consistency or LDPs with multiple rate-zero points.

# AI Usage

OpenAI Dot developed the vanishing-entropy contamination argument and the bounded regenerative example, derived the exact stationary log-mgf and observation lower bounds, and compared these conclusions with the original conjecture and the estimator-specific prior result.

# AI Reviewers

An independent OpenAI research agent checked the fixed-law change of measure and the zero interval, the regenerative log-mgf and shared-record lower bound, and the original source scope. The proof is analytic and uses no computer certificate.





Duffy, Ken R., and Sean P. Meyn. 2011. “Estimating Loynes’ Exponent.” *Queueing Systems* 68 (3–4): 285–93. <https://doi.org/10.1007/s11134-011-9245-y>.





Duffy, Ken R., and Brendan D. Williamson. 2015. “Estimating Large Deviation Rate Functions.” <https://arxiv.org/abs/1511.02295>.





Duffy, Ken, and Anthony P. Metcalfe. 2005. “The Large Deviations of Estimating Rate-Functions.” *Journal of Applied Probability* 42 (1): 267–74. <https://mural.maynoothuniversity.ie/id/eprint/6222/>.





Glynn, Peter W., and Ward Whitt. 1994. “Logarithmic Asymptotics for Steady-State Tail Probabilities in a Single-Server Queue.” *Journal of Applied Probability* 31A: 131–56. <https://web.stanford.edu/~glynn/papers/1994/GW94b.pdf>.




