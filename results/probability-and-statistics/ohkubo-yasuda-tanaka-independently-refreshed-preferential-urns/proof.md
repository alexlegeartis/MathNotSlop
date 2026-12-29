# Stationary Laws of Quenched and Independently Refreshed Preferential Urns (2006)

## Question and model

Ohkubo, Yasuda and Tanaka ([arXiv:cond-mat/0601193v4](https://arxiv.org/pdf/cond-mat/0601193v4#page=5), §6.3, p. 5, 2006) asked why the apparent agreement between quenched and annealed preferential urn distributions contradicted experiments in which inverse local temperatures varied at every step. Their [2007 erratum](https://doi.org/10.1143/JPSJ.76.048001) already corrected the quenched saddle; [Inoue's June 2006 preprint](https://arxiv.org/pdf/physics/0606068v1#page=9), §V.A, Eqs. 47, 53–54 gives the prior static comparison. The residual question concerns the refreshed dynamics. We consider explicit independent uniform full refresh before every placement, a natural interpretation rather than verification of the unspecified simulation implementation.

There are $N$ urns containing $M$ distinguishable balls. Remove a uniformly chosen ball, leaving counts $n_i$, and place it in urn $i$ with probability proportional to $(n_i+1)^{\beta_i}$. In $Q$ the $\beta_i$ are iid uniform on $[0,1]$ and fixed; in $A$ the factorial weights are integrated before normalization; in $D$ all $\beta_i$ are independently resampled at every placement, independently of the state and earlier placements.

## Theorem

Let $N,M\to\infty$ with $M/N\to\rho\in(0,\infty)$. Put
$$
w_b(k)=(k!)^{b-1},\quad H_b(z)=\sum_{k\ge0}w_b(k)z^k,\quad m_b(z)=zH_b'(z)/H_b(z),
$$
$$
H_A(z)=\int_0^1H_b(z)\,db,\quad D_Q(z)=\int_0^1m_b(z)\,db,\quad D_A(z)=zH_A'(z)/H_A(z).
$$
The unique roots of $D_Q(z_Q)=D_A(z_A)=\rho$ satisfy $0<z_A<z_Q<1$.
The quenched empirical and tagged occupation law converges to
$$
P_Q(k)=\int_0^1\frac{w_b(k)z_Q^k}{H_b(z_Q)}\,db.
$$
The ratio of averages with fixed tag $b$ instead tends to $w_b(k)z_A^k/H_b(z_A)$, which when integrated uniformly over $b$ gives mean $D_Q(z_A)<\rho$. The fully integrated static law has mean $\rho$ and probabilities
$$
P_A(k)=\frac{z_A^k\int_0^1w_b(k)\,db}{H_A(z_A)}.
$$
At finite density, $P_Q(k)\sim (1-z_Q)z_Q^k/(k\log k)$ and $P_A(k)\sim z_A^k/[H_A(z_A)k\log k]$. As $\rho\to\infty$ after the thermodynamic limit, $P_Q$ tends pointwise to a probability law with tail $1/(k^2\log k)$.

The independently refreshed chain has a unique stationary probability on finite count vectors. Its stationary empirical and tagged occupation laws converge to
$$
q_k=\frac{a_k z_D^k}{H_D(z_D)},\quad H_D(z)=\sum_{k\ge0} a_kz^k,\quad a_0=1,\quad
a_k=\frac{1}{k\prod_{r=2}^{k}\log r}\quad(k\ge1)
$$
with empty product $1$ and unique $z_D>0$ satisfying $z_D H'_D(z_D)/H_D(z_D)=\rho$. The function $H_D$ is entire.

## Quenched and static laws

On labeled placements the fixed-disorder Gibbs weight is $\prod_i(n_i!)^{\beta_i}$. Updating one label by its conditional distribution is exactly the heat bath. Multinomial multiplicity gives the unique occupation law proportional to $\prod_iw_{\beta_i}(n_i)$, $\sum_i n_i=M$. For any $0<z<1$ it is also the law of independent $X_i$ with probabilities $w_{\beta_i}(k)z^k/H_{\beta_i}(z)$ conditioned on their sum.

The variance derivative gives $m_b'(z)=\operatorname{Var}(X_i)/z>0$. Moments are uniformly bounded in $b$ on compact $z$-intervals in $(0,1)$, since $w_b(k)\le1$. Both $H_b$ and $m_b$ strictly increase in $b$, the latter by strict positive covariance of $k,\log(k!)$. As shown below, $D_Q(1)=\infty$. Also $\overline w(k)=\int_0^1w_b(k)\,db=(1-1/k!)/\log(k!)\sim1/(k\log k)$ for $k\ge2$; $H_A(1)=\infty$ and all fixed finite ranges have mass tending to zero as $z\uparrow1$. Thus $D_A(z)\to\infty$, and its variance derivative is positive. Both means start at zero.

For almost every disorder sequence the strong law on a countable dense set and monotone bracketing give $z_N\to z_Q$ with $\sum_i m_{\beta_i}(z_N)=M$ and $z_N$ confined to a compact interval in $(0,1)$. At these parameters uniform third moments and probabilities of 0 and 1 bounded below by $c>0$ imply total variance $V_N\asymp N$. For the characteristic functions,
$$
|\phi_i(t)|^2\le 1-2c^2(1-\cos t),\qquad |t|\le\pi.
$$
Their centered log characteristic functions are $-\operatorname{Var}(X_i)t^2/2+O(|t|^3)$ uniformly near zero. Fourier inversion, scaling $s=t\sqrt{V_N}$, gives $\Pr(\sum X_i=M)\sim(2\pi V_N)^{-1/2}$ by domination by $e^{-c' s^2}$. The same equivalent holds uniformly when omitting one or two terms and decreasing the target by fixed counts: the mean displacement is bounded and variance differs by $O(1)$. Conditional one- and two-tag probabilities therefore approach the independent values uniformly. The strong law and the variance formula for empirical proportions give the stated quenched conditional convergence in probability; boundedness gives the averaged tagged limit.

For the ratio of averages with fixed tag, integrated weights are $\overline w$ at every other site. Integrating all disorder uses them everywhere. The same conditioned-independent argument with root tending to $z_A$ gives both asserted static limits. The strict comparison is
$$
D_A-D_Q=\operatorname{Cov}_b(H_b,m_b)/\mathbb E_bH_b>0,
$$
since both factors strictly increase in $b$. Thus $z_A<z_Q$, and uniform averaging of the fixed-tag ratio has mean less than $\rho$. Integrating the tagged partition weight instead reweights the environments by their partition functions. Even at $N=M=2$ with $\beta_1=b$, the quenched probability of zero at urn 1 is $\mathbb E[X/(c_0+X)]$ rather than $\mathbb EX/(c_0+\mathbb EX)$ for $X=2^{\beta_2-1}$, $c_0=1+2^{b-1}$, by strict concavity.

Let $L_k=\log(k!)$. At fixed $z_Q<1$ the continuous function $1/H_{1-\varepsilon}(z_Q)$ has value $1-z_Q$ at zero. The elementary Laplace integral yields
$$
\int_0^1 e^{-\varepsilon L_k}/H_{1-\varepsilon}(z_Q)\,d\varepsilon\sim(1-z_Q)/L_k.
$$
Together with $\overline w(k)\sim1/L_k$ and $L_k\sim k\log k$ this gives both finite-density equivalents.

## High density

Put $B=1/(\varepsilon\log(1/\varepsilon))$. For each $x>0$, Stirling gives $\varepsilon\log(\lfloor Bx\rfloor!)\to x$. For $x\ge1$, the inequality $\log(k!)\ge(k/2)\log(k/2)$ and $k=\lfloor Bx\rfloor$ give a uniform lower bound $cx$ for small $\varepsilon$; for $x<1$ the exponential is bounded by one. Dominated convergence for rescaled step-function sums, also with a factor $x$, gives
$$
H_{1-\varepsilon}(1)\sim B,\qquad \sum_j j(j!)^{-\varepsilon}\sim B^2,\qquad m_{1-\varepsilon}(1)\sim B.
$$
Monotone convergence and divergence of $\int_0^\eta B\,d\varepsilon$ give $D_Q(1)=\infty$. The critical mean with density proportional to $\varepsilon^\alpha$, $\alpha>-1$, is finite iff $\alpha>0$; this is just an integral criterion, not a macroscopic condensation theorem.

As $\rho\to\infty$, $z_Q\uparrow1$, and dominated convergence/Tonelli give the probability law $P_{Q,\infty}(k)=\int_0^1e^{-\varepsilon L_k}/H_{1-\varepsilon}(1)\,d\varepsilon$. Since $1/H_{1-\varepsilon}(1)\sim\varepsilon\log(1/\varepsilon)$, split at small $\eta$, where the upper tail is exponentially small, and bound the integrand below $\eta$ between $1\pm\delta$ times its equivalent. Substitution $y=\varepsilon L_k$ gives the comparison integral
$$
L_k^{-2}\int_0^{\eta L_k}e^{-y}y(\log L_k-\log y)\,dy\sim(\log L_k)/L_k^2.
$$
Integrability of $ye^{-y}|\log y|$ and $\delta\downarrow0$ yield $P_{Q,\infty}(k)\sim1/(k^2\log k)$.

## Refreshed stationary tail

For residual counts $n$, put $R_i=(n_i+1)^{\beta_i}$,
$$
r_i(n)=\mathbb E[R_i/\sum_jR_j],\qquad f(k)=\mathbb E(k+1)^\beta=
\begin{cases}1&k=0,\\k/\log(k+1)&k\ge1.\end{cases}
$$
The count chain is irreducible, with a self-loop; its unique stationary law is exchangeable. Since $\sum_jR_j\ge N$, $r_i(n)\le f(n_i)/N$. If a ball is removed from the tagged urn of initial count $k+1$, its probability of being placed elsewhere is at least $(N-1)/(N+k)$. Stationary level crossings therefore give
$$
\pi_N(k+1)\le\pi_N(k)\frac{(M-k)f(k)(N+k)}{N(N-1)(k+1)}.
$$
The upward probability from count $k$ is at most $(M-k)f(k)/(MN)$, downward from $k+1$ at least $(k+1)(N-1)/(M(N+k))$. For $N\ge2,M/N\le R$, iteration from $\pi_N(0)\le1$ shows $\pi_N(k)\le C_R^k/\prod_{r=2}^{k}\log r$. The successive factor tends to zero, giving uniform bounds on every exponential moment.

## Refreshed stationary limit

Let $F_n=\sum_i f(n_i)$. Using independence,
$$
\sum_i|r_i(n)-f(n_i)/F_n|
\le\mathbb E|\sum_iR_i-F_n|/F_n
\le\sqrt{\sum_i(n_i+1)^2}/N.
$$
Its expected value at stationarity is $O(N^{-1/2})$ by the preceding bound, also for residual counts.

Poissonize at rate $M$ and write $p_{N,k}(t)$ for the stationary empirical proportions, $\rho_N=M/N$, $F(p)=\sum_j f(j)p_j$. Removal chooses count $j$ with probability $jp_{N,j}/\rho_N$. The residual changes just one urn; $f'(x)=\int_0^1b(x+1)^{b-1}db\le1/2$ implies the mean-weight placement distribution's fixed-coordinate change is $O_k(1/N)$. Counting removal before and addition after removal handles a possible return to the donor. Thus the drift of coordinate $k$ equals $B_{\rho_N,k}(p_N)+e_{N,k}$, with $\mathbb E|e_{N,k}|\to0$ at stationarity, where
$$
B_{\rho,k}(p)=(k+1)p_{k+1}-kp_k+
\frac{\rho}{F(p)}(f(k-1)p_{k-1}-f(k)p_k),
$$
with negative-index terms zero. The jumps have size at most $2/N$; the compensated coordinate martingale has quadratic variation in expectation $O(T/N)$, so its supremum tends to zero in probability, as does the integrated absolute error. Fixed-coordinate drifts are bounded. Hence coordinate paths are tight in the countable product of Skorokhod spaces with continuous limits.

For $L_a(p)=\sum_k e^{ak}p_k$, removal decreases $L_a$, while expected positive reinsertion increment is bounded by
$$
(e^a-1) N^{-2}\sum_i(n_i+1)e^{an_i}.
$$
The rate $M$, stationarity and uniform exponential moments imply $\mathbb E\sup_{t\le T}L_a(p_N(t))\le C_{a,R,T}$. Joint tightness with this scalar supremum and a Skorokhod representation give uniform coordinate convergence and almost surely bounded exponential suprema along each extracted subsequence. The tails of the weighted $\ell^1$ norm with weight $1+k$ are therefore uniformly small, implying its uniform convergence. Mass and mean $\rho$ are conserved, and $F$ and the drift integrals pass to the limit. Every limit solves $p'_k=B_{\rho,k}(p)$ and is stationary in law, with bounded exponential moments on compact times, also in expectation.

Define $a_0=1$, $a_{k+1}/a_k=f(k)/(k+1)$, giving the stated weights. The ratio tends to zero, so $H_D$ is entire. The mean $zH_D'/H_D$ strictly increases by the variance formula, starts at zero and tends to infinity (a fixed finite polynomial divided by a higher-degree positive term bounds its mass on any finite range). This gives $z_D$ and $q$, with $(k+1)q_{k+1}=z_D f(k)q_k$ and $z_D F(q)=\rho$.

For any limiting path put $\lambda=\rho/F(p)$, $J_k=\lambda f(k)p_k-(k+1)p_{k+1}$, $J_{-1}=0$. Then $p'_k=J_{k-1}-J_k$ and $\sum_kJ_k=0$ absolutely by mean conservation. The relative entropy $E(p)=\sum_kp_k\log(p_k/q_k)$ is nonnegative, finite and integrable, since $a_k\ge1/k!$ gives $-\log q_k\le C(1+k\log(k+1))$.

For $t\ge\tau>0$, at time $t-\tau$ some count $j\le K$ has mass at least $1/[2(K+1)]$ by the mean bound. The monotone nearest-neighbor path to $k$ has directional rates at least $d=\min(1,\rho/(1+\rho))>0$, since $1\le F(p)\le1+\rho$. Exit rates on it are at most $C(k+K+1)$. Iterating scalar variation-of-constants lower bounds yields
$$
p_k(t)\ge [2(K+1)]^{-1} e^{-C(k+K+1)\tau}(d\tau)^{|k-j|}/|k-j|!.
$$
Thus $-\log p_k(t)\le C_\tau(1+k\log(k+1))$. The exponential bounds and $|p'_k|\le C(k+1)(p_{k-1}+p_k+p_{k+1})$ justify termwise entropy differentiation away from zero time. Telescoping and the recurrence for $q$ give
$$
\begin{aligned}
E'(p(t))&=\sum_{k\ge0}J_k\log\frac{(k+1)p_{k+1}}{z_D f(k)p_k}\\
&=-\sum_{k\ge0}(\lambda f(k)p_k-(k+1)p_{k+1})
\log\frac{\lambda f(k)p_k}{(k+1)p_{k+1}}\le0,
\end{aligned}
$$
since the constant log times $\sum J_k$ vanishes. Stationarity in law makes entropy's finite expectation constant; its monotonicity implies it is constant almost surely, first at rational times and then by continuity. Any nonzero current would persist on an interval and give strict dissipation. All currents therefore vanish, the recurrence gives the $a_k$ law at parameter $\lambda$, and its fixed mean forces $\lambda=z_D$. Continuity gives $p(0)=q$ as well. Every subsequential stationary limit is the same deterministic vector; hence full convergence of the empirical proportions in probability and, by exchangeability, of the tagged law follows. This proves the theorem without assuming independence of the finite-system occupancies.

## Prior work and scope

The earlier corrected quenched saddle and static comparison are credited to [Inoue (2006), §V.A](https://arxiv.org/pdf/physics/0606068v1#page=9) and the [original authors' 2007 erratum](https://doi.org/10.1143/JPSJ.76.048001), whose [official public one-page preview](https://www.jstage.jst.go.jp/pub/pdfpreview/jpsj/76/4_76_4_048001.jpg) shows the replicated-disorder averaging correction. [Ohkubo (2007), Free energy](https://arxiv.org/abs/0705.2104v2), [Ohkubo (2007), Condensation phenomena](https://arxiv.org/abs/0707.4519v2), and [Inoue–Ohkubo (2008)](https://doi.org/10.1088/1751-8113/41/32/324020) also give corrected formal equations or critical-mean statements. Inoue's earlier high-density squared-log prediction was repeated in [Inoue–Ohkubo (2010)](https://doi.org/10.1007/978-88-470-1501-2_7). The general mean-field framework is established, e.g. [Grosskinsky–Jatuviriyapornchai (2019)](https://doi.org/10.1016/j.spa.2018.05.006). The new residual contribution is the stationary limit for normalized independently refreshed placement probabilities, not an earlier static saddle equation or an arbitrary time-dependent disorder theorem.

## AI Usage and AI Reviewers

OpenAI Dot developed the proof and prepared the note. A separate OpenAI Dot researcher independently reviewed the mathematics, the primary source and the prior work, and identified the earlier author correction and static comparison. One explanatory question is counted; no additional question is claimed for the logarithmic correction or critical-mean criterion.
