# Small-time Lévy Excursion Entrance Laws and Supremum Measures (2019)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

For a real Lévy process in the non-compound-Poisson, nonmonotone class of Chaumont and Małecki (2019), the normalized excursion entrance measures $q_t^*/(d^*+N^*(t))$ and normalized laws of the past supremum $t^{-1}\mathbb P(\overline X_t\in dx)$ converge to the Lévy jump measure as $t\downarrow0$, against bounded continuous tests vanishing near zero. No density or ordinary moment assumption is required. The main estimate bounds $\int (1\wedge x)^2q_t^*(dx)$ by $K(1+\pi)(d^*+N^*(t))$ using two applications of the fluctuation convolution. Both finite restrictions converge weakly at continuity thresholds of the jump measure. The literal finite-restriction version of both limits can fail at an atomic threshold, even for Brownian motion with independent Poisson jumps.

## Original question and statement

Let $X$ be a real Lévy process, started at zero under $\mathbb P$, with Lévy measure $\nu$ and past supremum $\overline X_t=\sup_{0\le s\le t}X_s$. Let $n^*$ denote the excursion measure of $X$ reflected at its past infimum, $\zeta$ its excursion lifetime, and
$$
 q_t^*(dx)=n^*(X_t\in dx,\ t<\zeta),\qquad
 N^*(t)=\int_0^t n^*(s<\zeta)\,ds.
$$
We use the local-time normalization of [Chaumont and Małecki (2021), Section 2](https://arxiv.org/abs/1912.04193v1): $d$ and $d^*$ are the nonnegative ladder-time drifts. Throughout, $X$ is not compound Poisson and $|X|$ is not a subordinator, as required in their Theorem 2.1 and opening of Section 3. At least one open half-line is regular, so $dd^*=0$. No absolute-continuity assumption is imposed.

After their theorems on density convergence, [Chaumont and Małecki (2021)](https://arxiv.org/abs/1912.04193v1) ask in [Section 3.1, p. 6 of arXiv v1 (2019)](https://arxiv.org/pdf/1912.04193v1#page=6):
> For any Lévy process $(X,\mathbb P)$ and every $\varepsilon>0$,
> $$
>  \frac{\mathbb P(\overline X_t\in dx)}{t}\Rightarrow\nu(dx),
>  \qquad
>  \frac{q_t^*(dx)}{d^*+N^*(t)}\Rightarrow\nu(dx)
> $$
> on $\{x>\varepsilon\}$, as $t\to0^+$.
> [Chaumont and Małecki (2019), Conjecture, p. 6.](https://arxiv.org/pdf/1912.04193v1#page=6)

The meaning of the convergence requires care. The natural weak-away-from-zero statement uses bounded continuous tests on $(0,\infty)$ that vanish near zero. It implies vague convergence on $(0,\infty)$ and on every $(\varepsilon,\infty)$, and weak convergence of finite restrictions whenever $\nu\{\varepsilon\}=0$. At an atom of $\nu$, weak convergence of finite restrictions is a stronger assertion. We prove the first two interpretations and give a counterexample to the literal unrestricted finite-restriction interpretation of both displayed limits.

**Theorem.**
Let $X$ satisfy the ambient conditions above, and put
$$
 D(t)=d^*+N^*(t),\qquad
 \rho(t)=q_t^*([0,\infty))=n^*(t<\zeta).
$$
Then $0<D(t)<\infty$ for $t>0$. For every bounded continuous $\phi:(0,\infty)\to\mathbb R$ vanishing on some $(0,a)$, $a>0$, with $\phi(0)=0$,
$$
\begin{aligned}
 \lim_{t\downarrow0}\frac{\int\phi(x)q_t^*(dx)}{D(t)}
 &=\int\phi(x)\nu(dx),\\
 \lim_{t\downarrow0}\frac{\mathbb E[\phi(\overline X_t)]}{t}
 &=\int\phi(x)\nu(dx).
\end{aligned}
$$
Both normalized finite restrictions to $(\varepsilon,\infty)$ converge weakly if $\nu\{\varepsilon\}=0$. Without this qualification they need not converge, even when the process has smooth positive-time marginal densities.

## Fluctuation identities and marginal estimates

For a measure $\mu$ and an integrable function $f$, write $\mu(f)=\int f\,d\mu$. Let $p_r(dy)=\mathbb P(X_r\in dy)$, and put $m_r(dy)=p_r(dy)/r$ on $(0,\infty)$. Set $w(x)=1\wedge x$ for $x\ge0$. There is a finite constant $K$, depending on the process, such that for every $0<r\le1$,
$$
 m_r(w^2)\le K,\qquad m_r(w)\le \sqrt{K}\,r^{-1/2}.
 \tag{1}
$$
Indeed, split $X$ into an independent compound Poisson process of jumps of magnitude greater than 1, plus the Gaussian and compensated small-jump martingale and a deterministic drift. The probability of at least one big jump in time $r$ is at most $r\nu(\{|y|>1\})$; on its complement, the truncated second moment is bounded by the ordinary second moment of the remaining process, $O(r+r^2)$. Thus $\mathbb E(1\wedge |X_r|^2)\le Kr$. The bound $m_r(1)\le1/r$ and Cauchy–Schwarz give the second inequality. This holds irrespective of the existence of an ordinary moment of $X_1$.

Also, the standard small-time Lévy-measure identity ([Bertoin (1996), Chapter I, Exercise 1](https://books.google.com/books?id=HX7svAEACAAJ), quoted in [Chaumont–Małecki (2021), p. 6 of arXiv v1](https://arxiv.org/abs/1912.04193v1)) gives $m_r(\phi)\to\nu(\phi)$ for every continuous compactly supported $\phi$ in $(0,\infty)$. This identity is valid without jump measure densities. To ensure tight tails, split at $R/4$ for $R\ge4$. The big-jump probability divided by $r$ is at most $\nu(|y|>R/4)$. With $\sigma^2$ the Gaussian variance coefficient, the bounded-jump residual has variance $r[\sigma^2+\int_{|y|\le R/4}y^2\nu(dy)]$ and mean $b_Rr$, with $b_R$ depending on the cutoff. For each fixed $R$, its mean is at most $R/2$ in absolute value for sufficiently small $r$. Chebyshev gives, in the limit $t\downarrow0$ uniformly for $0<r\le t$, an upper bound of the variance coefficient times $4/R^2$, plus the big-jump bound. Its limit as $R\to\infty$ is zero by $\int(1\wedge y^2)\nu(dy)<\infty$. Thus
$$
 \lim_{R\to\infty}\limsup_{t\downarrow0}\sup_{0<r\le t}m_r((R,\infty))=0.
 \tag{2}
$$

We use the classical fluctuation identity: Theorem 2.1 and Eqs. (2.12)–(2.15) of [Chaumont–Małecki (2021)](https://arxiv.org/abs/1912.04193v1) state the ladder renewal measure identity and its disintegration. Write $q_t=q_t^*$ for this proof only. For $x>0$, as measures in $dt\,dx$,
$$
 xq_t(dx)\,dt=d^*x\,m_t(dx)\,dt+
 dt\int_0^t\int_{[0,x]}\frac{x-z}{t-s}
        \mathbb P_z(X_{t-s}\in dx)\,q_s(dz)\,ds .
$$
Equivalently, for a bounded nonnegative Borel test $f$ with $f(0)=0$, for almost every $t$,
$$
 q_t(f)=d^*m_t(f)+
 \int_0^t ds\int_{[0,\infty)} q_s(dz)\int_{(0,\infty)}
 f(z+y)\frac{y}{z+y}m_{t-s}(dy).
 \tag{3}
$$
The term $y=0$ contributes zero; division is only on $x=z+y>0$. These identities build on [Alili and Chaumont (2001), Eq. (4.9)](https://doi.org/10.2307/3318502) and on the excursion–ladder relation of [Chaumont (2013), Lemma 1](https://doi.org/10.1214/11-AOP708). Nothing here assumes marginal densities.

The lifetime tail $\rho$ is finite for $t>0$, nonincreasing, and integrable on finite time intervals (the Lévy measure of the inverse local time, possibly killed, integrates $1\wedge\zeta$). Thus $D$ is finite, continuous and nondecreasing. To see positivity, write $a(s)=n(s<\zeta)$, the other excursion lifetime tail. Integrating the total-mass identity from Eq. (2.16) of [Chaumont–Małecki (2021)](https://arxiv.org/abs/1912.04193v1) in time gives Eq. (5.53) there. With $dd^*=0$, its form here is
$$
 \int_0^t a(t-s)D(s)\,ds+dD(t)=t.\tag{3a}
$$ Since $D$ is nonnegative and nondecreasing, $D(t)=0$ would force the left side to be zero. Killing is represented by lifetime $+\infty$; it does not affect the integral or the argument.

## The uniform truncated entrance-law moment

We prove there is a constant $C$ such that
$$
 A(t):=q_t(w^2)\le C D(t),\qquad 0<t<1.
 \tag{4}
$$


For $z\ge0$, $y>0$,
$$
 w(z+y)\frac{y}{z+y}\le w(y),
 \qquad
 w(z+y)^2\frac{y}{z+y}\le (w(z)+w(y))w(y).
 \tag{5}
$$
For the first inequality, the left-hand side is at most $y$ and at most $1$. Multiply it by $w(z+y)\le w(z)+w(y)$ to obtain the second. Let $B(t)=q_t(w)$, and let $k(r)=r^{-1/2}$ for $r>0$. Applying (3), (5) and (1), first with $w$ and then $w^2$, gives for almost every $0<t<1$
$$
 \begin{aligned}
 B(t)&\le \sqrt K\,d^* k(t)+\sqrt K\int_0^t\rho(s) k(t-s)\,ds,\\
 A(t)&\le K D(t)+\sqrt K\int_0^t B(s) k(t-s)\,ds .
 \end{aligned}
 \tag{6}
$$
By Tonelli and the exact beta integral $\int_0^t k(s)k(t-s)\,ds=\pi$, the last integral is at most $\sqrt K\,\pi[d^*+\int_0^t\rho(s)\,ds]$. Hence (4) holds with $C=K(1+\pi)$ for almost every $t$.

We extend the estimate to all $0<t<1$. For any bounded continuous $f:[0,\infty)\to\mathbb R$, $q_t(f)=n^*(f(X_t),t<\zeta)$ is right-continuous in $t>0$. For $t_j\downarrow t>0$ the killed excursion paths are right-continuous on $\{t<\zeta\}$; if $\zeta=t$ both the limiting integrand and all future integrands are zero. The absolute bound $\|f\|_\infty 1_{\{\zeta>t/2\}}$ is integrable under $n^*$. Dominated convergence proves right-continuity. Since $D$ is continuous and all inequalities are almost everywhere in time, taking a sequence of good $t_j\downarrow t$ gives (4) for all $t\in(0,1)$. In particular, for any $0<\delta\le1$,
$$
 q_s((\delta,\infty))\le C \delta^{-2}D(s),\qquad
 \int_0^t q_s((\delta,\infty))\,ds\le C\delta^{-2} tD(t).
 \tag{7}
$$
For $\delta\ge1$ replace $\delta^{-2}$ by 1. These estimates control the singular time end of the convolution.

## Entrance-law convergence and control at infinity

Let $\phi$ be continuous with compact support in $[a,b]$, $0<a<b<\infty$, extended by zero to $[0,\infty)$. Let $0<\delta<a/2$, $\delta\le1$. Define the shifted test
$$
 T_z\phi(y)=\phi(z+y)\frac{y}{z+y},\quad y>0.
$$
Uniformly for $z\in[0,\delta]$, it is supported in $[a/2,b]$. Uniform continuity of $\phi$ and the multiplier bound on this region imply
$$
 \sup_{0\le z\le\delta}\|T_z\phi-\phi\|_\infty\to0\quad(\delta\downarrow0).
$$
The measures $m_r$ have uniformly bounded mass on $[a/2,b]$ by (1). Therefore, for $0<r\le t$, $0\le z\le\delta$,
$$
 |m_r(T_z\phi)-\nu(\phi)|\le e_\phi(t)+\eta_\phi(\delta),
 \tag{8}
$$
where $e_\phi(t)=\sup_{0<r\le t}|m_r(\phi)-\nu(\phi)|\to0$ as $t\downarrow0$, and $\eta_\phi(\delta)\to0$ as $\delta\downarrow0$.

Use (3) and divide by $D(t)$. The coefficient belonging to its atom term $d^*$ and its small-$z$ convolution is
$$
 \frac{d^*+\int_0^t q_s([0,\delta])\,ds}{D(t)}
 =1-\frac{\int_0^t q_s((\delta,\infty))\,ds}{D(t)}
 =1+O_\delta(t)
$$
by (7). Thus the first two pieces give $\nu(\phi)$, apart from errors in (8) and $O_\delta(t)$. For $z>\delta$, all $y>0$ satisfy
$$
 |T_z\phi(y)|\le\|\phi\|_\infty\max(1,\delta^{-1})w(y).
$$
The remaining convolution, in absolute value after normalization, is at most
$$
 C_\delta\|\phi\|_\infty
 D(t)^{-1}\int_0^t D(s)(t-s)^{-1/2}\,ds
 \le 2C_\delta\|\phi\|_\infty\sqrt t .
$$
Here (7), (1), and monotonicity $D(s)\le D(t)$ apply. First let $t\downarrow0$ at fixed $\delta$, then $\delta\downarrow0$. This gives $q_t(\phi)/D(t)\to\nu(\phi)$ along the full-measure set of times for (3). The bound is uniform at small good times. Right-continuity of $q_t(\phi)$ and continuity of $D$ extend it to all $t\downarrow0$ by approaching each time from above through good times. Signed tests follow by linearity.

To extend from compactly supported tests to tests supported away from zero without an upper bound, prove tightness at infinity. Fix $R\ge2$. In (3) applied to any continuous $0\le\phi_R\le1$ which vanishes on $[0,R]$ and equals 1 on $[2R,\infty)$, a nonzero integrand has $z+y>R$. Split at $z=R/2$.
- For $z\le R/2$, $y>R/2$ whenever the test is nonzero, and $y/(z+y)\le1$.
- For $z>R/2\ge1$, $y/(z+y)\le w(y)$; (4) gives $q_s((R/2,\infty))\le C D(s)$, independent of $R$.

The $d^*$ term is bounded similarly by a large-$y$ marginal. Consequently, for almost every $0<t<1$,
$$
 D(t)^{-1}q_t(\phi_R)
 \le \sup_{0<r\le t}m_r((R/2,\infty))
       +2C\sqrt K\,\sqrt t.
 \tag{9}
$$
Right-continuity extends the limiting bound to all times. Now (2), and $\phi_R=1$ on $[2R,\infty)$, show
$$
 \lim_{R\to\infty}\limsup_{t\downarrow0}
 D(t)^{-1}q_t([2R,\infty))=0 .
$$
Since $\nu$ is finite outside every neighborhood of zero and has tight tails, an ordinary continuous cutoff at large $R$ extends the convergence just proved to every bounded continuous $\phi$ vanishing near zero.

The supremum assertion follows with the precise constants from Eq. (2.16) of [Chaumont–Małecki (2021)](https://arxiv.org/abs/1912.04193v1), originally established in [Chaumont (2013), Corollary 3](https://doi.org/10.1214/11-AOP708). For $\phi(0)=0$,
$$
 \mathbb E\phi(\overline X_t)
 =\int_0^t a(t-s)q_s(\phi)\,ds + d\,q_t(\phi).
$$
The coefficients satisfy (3a), as follows by substituting $D(s)=d^*+\int_0^s\rho(u)\,du$ and expanding Eq. (5.53) of [Chaumont–Małecki (2021)](https://arxiv.org/abs/1912.04193v1). All weights are nonnegative. Hence
$$
 \left|\frac{\mathbb E\phi(\overline X_t)}t-\nu(\phi)\right|
 \le\sup_{0<s\le t}
       \left|\frac{q_s(\phi)}{D(s)}-\nu(\phi)\right|\to0 .
$$
The supremum limit is also a classical one-large-jump consequence of the Lévy–Itô decomposition [Bertoin (1996)](https://books.google.com/books?id=HX7svAEACAAJ) and the maximal $L^2$ inequality for the truncated small-jump martingale. The substantive issue is the general normalized excursion entrance measure.

Finally, if $\nu\{\varepsilon\}=0$, approximate the discontinuity of the indicator of $(\varepsilon,\infty)$ by continuous cutoffs vanishing near zero; the limiting mass of a shrinking band around $\varepsilon$ is zero. Then bounded continuous tests on $(\varepsilon,\infty)$ can be multiplied by such cutoffs and extended by zero, and approximated uniformly in the integrals using the band's small mass. This proves weak convergence of finite restricted measures.

## Failure at an atomic lower threshold

Let $X_t=B_t+J_t$, where $B$ is standard Brownian motion and $J$ is an independent rate-one Poisson process with unit jumps. This is not a compound Poisson process; both half-lines are regular, $d=d^*=0$, and all positive-time marginal laws have smooth densities. Its Lévy measure is $\delta_1$. Fix the literal cutoff $\varepsilon=1$.

On the event $\{J_t=1,B_t>0\}$, $X_t>1$ and hence $\overline X_t>1$. Independence and Brownian symmetry yield
$$
 \frac{\mathbb P(\overline X_t>1)}t
 \ge \frac12e^{-t}\longrightarrow\frac12>0
 =\nu((1,\infty)).
$$
Thus the first restricted-measure weak limit to zero cannot hold under this interpretation.

For the entrance law, $D(t)=N^*(t)$. Apply (3) at its almost-everywhere valid times to $f=1_{(1,\infty)}$ (bounded, Borel, zero at zero). For any fixed $0<\delta<1$, retain just terms $0\le z\le\delta$, $y>1$. They satisfy $z+y>1$, $y/(z+y)\ge1/(1+\delta)$, and for all $0<r\le t$,
$$
 m_r((1,\infty))\ge \tfrac12e^{-r}\ge\tfrac12e^{-t}.
$$
It follows from (7) that
$$
 \frac{q_t((1,\infty))}{D(t)}
 \ge \frac{e^{-t}}{2(1+\delta)}
      \frac{\int_0^t q_s([0,\delta])\,ds}{D(t)}
 \ge \frac{e^{-t}}{2(1+\delta)}(1-C\delta^{-2}t).
$$
For any sequence of good times tending to zero, take the lower limit then $\delta\downarrow0$ to obtain at least $1/2$. The subsequence suffices to refute convergence. In this example the killed entrance-law Markov property gives, for every $t>0$,
$$
 q_t(\{1\})\le\int q_{t/2}(dz)\,\mathbb P_z(X_{t/2}=1)=0,
$$
since the transition law is a mixture of Gaussian laws. Thus the indicator of $(1,\infty)$ is right-continuous along killed excursion paths at time $t$ outside a null set. The same dominated convergence argument used for (4) makes $q_t((1,\infty))$ right-continuous in $t>0$; the lower bound extends from good times to all times. The intended vague limit remains true: the extra mass can escape to the excluded endpoint 1. Weak convergence of finite restrictions requires convergence of total masses.

## Related Work

Alili and Chaumont [Alili–Chaumont (2001), Eq. (4.9)](https://doi.org/10.2307/3318502) gave the earlier convolution equation under two-sided regularity. [Chaumont (2013), Lemma 1 and Corollaries 3–4](https://doi.org/10.1214/11-AOP708) established the excursion–ladder correspondence and the representation of the supremum law. These identities and their normalization are used here, not claimed as new. The conditional-expectation identification question in Eq. (5.14) of [Alili–Chaumont (2001)](https://doi.org/10.2307/3318502) is distinct.

Theorems 3.1–3.2 of [Chaumont and Małecki (2021)](https://arxiv.org/abs/1912.04193v1) assume uniform convergence of the marginal densities on a half-line and uniform continuity of the Lévy density on a sufficiently distant half-line; their Proposition 3.1 bounds the entrance-law tail relative to the lifetime tail $\rho(t)$. Their proof of Theorem 3.1 already splits the convolution according to the size of the excursion entrance point, using a density bound. Our additional step is the two-stage truncated moment bound (4), which provides the required $O(D(t))$ control without density assumptions. The ordinary marginal small-time Lévy-measure limit is classical [Bertoin (1996)](https://books.google.com/books?id=HX7svAEACAAJ); higher-order transition-density expansions under additional smoothness appear in [Figueroa-López–Houdré (2009)](https://doi.org/10.1016/j.spa.2009.09.002). The supremum limit is likewise classical and is included to address both clauses with the exact source normalization.

Earlier asymptotic density results of [Chaumont and Małecki (2016)](https://doi.org/10.1214/15-AIHP674) concern bounded transition densities and different time or space regimes, while their explicit entrance laws in [Chaumont–Małecki (2020)](https://doi.org/10.1007/s10440-019-00288-8) treat special process classes. Subsequent heat-kernel estimates by [Grzywny and Szczypkowski (2021)](https://doi.org/10.1515/forum-2020-0364) concern ordinary transition densities; [González Cázares, Kohatsu-Higa and Mijatović (2023)](https://doi.org/10.3150/23-BEJ1590) obtain joint-density estimates for strictly stable processes. Recent work on local asymptotics of reflected Lévy excursions by [Cui, Wu and Xu (2026)](https://arxiv.org/abs/2610.03449v1) considers negative drift, regularly varying jumps and large-space or large-time regimes. These results do not give the present general small-time normalized entrance-measure limit.

We do not claim density convergence, an answer to Remark 3.1 on the joint law in [Chaumont–Małecki (2021)](https://arxiv.org/abs/1912.04193v1), or a result for the degenerate processes excluded by the source.

## AI Usage
OpenAI Dot developed the proof, searched the related literature and prepared this note.

## AI Reviewers
An independent OpenAI Dot reviewer checked the exact original question, the mathematical arguments, the relevant prior work and the stated scope.
