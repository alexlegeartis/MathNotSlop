# Question and result

Write $W_u(t)=W(u,t)$ for a standard Brownian sheet and $L_1^0(W_u)$ for the time-1 local time at zero of its $u$-slice, in the continuous version in $u$. In (Khoshnevisan, Révész, and Shi 2004, sec. 5, item 2), Khoshnevisan, Révész, and Shi ask whether the following limit exists as a positive, finite constant, and ask for its value: $$\Lambda=\lim_{h\downarrow0}
 \frac{\log\mathbb P\{\inf_{1\le u\le2}L_1^0(W_u)\le h\}}{\log h}.$$ The exact question appears in their manuscript dated April 4, 2002 and the 2004 article. Their lower bound is of order $h$ by using one slice; their Theorem 3.3 gives an upper bound of stretched-logarithmic form.



**Theorem 1**. *The limit exists and equals $1$. More precisely, for every $\eta>0$ and sufficiently small $h>0$, $$ch\le \mathbb P\{\inf_{1\le u\le2}L_1^0(W_u)\le h\}
      \le C_\eta h^{1-\eta}.$$*



This determines the exponent, not an asymptotic prefactor.

# A fine mesh for local time

Let $B_u(t)=W_u(t)/\sqrt u$ and $L(u)=L_1^0(B_u)$. Each $B_u$ is standard Brownian motion, and $L_1^0(W_u)=L(u)/\sqrt u$, so a fixed factor in $h$ accounts for this normalization. For $u,v\in[1,2]$ put $d=|u-v|$ and $r=\sqrt{\min(u,v)/\max(u,v)}$. The path difference is a scalar $O(\sqrt d)$ times Brownian motion, so for every $p\ge2$, $$\mathbb E\|B_u-B_v\|_\infty^p\le C_p d^{p/2}.$$ We also need a moment bound for the local-time difference. Write $B_v=rB_u+\sqrt{1-r^2}C$ with an independent Brownian motion $C$, and use Tanaka’s formula for the pair. The difference is an endpoint term and a martingale whose quadratic variation is at most $C'(d+A)$, where $A$ is the time in $[0,1]$ on which the signs of $B_u,B_v$ disagree. Except on an event of probability $O(e^{-c d^{-1/3}})$, the path difference is at most $d^{1/3}$. On that event $A$ is bounded by the time $B_u$ spends in the interval of radius $d^{1/3}$ about zero. The $k$-th moment of the time spent by Brownian motion in an interval $[-R,R]$ is $O_k(R^k)$: order the $k$ times, use the transition density bound $C(t_i-t_{i-1})^{-1/2}$, and integrate $k$ spatial variables over the interval and the times over the simplex. The complementary event costs only its probability since $A\le1$. Burkholder–Davis–Gundy and the endpoint bound give, for even $p$, $$\mathbb E|L(u)-L(v)|^p\le C_p d^{p/6}.$$ Thus both $u\mapsto B_u$, in the path sup norm, and $u\mapsto L(u)$ have $1/8$-Hölder seminorms with finite high moments. This follows by dyadic chaining: the $L^p$ norm of the largest increment at mesh $2^{-k}$ is at most $C_p 2^{-k(1/6-1/p)}$ for local time, and the sum after multiplication by $2^{k/8}$ converges for $p>24$. The path map has the stronger increment exponent $1/2$. The resulting local-time version agrees on a countable dense set with the continuous version used in (Khoshnevisan, Révész, and Shi 2004).

Fix $\varepsilon\in(0,1)$ and $\delta\in(0,1/4)$. Set $$T=2(1-\varepsilon)\log(1/h),\qquad a=\delta e^{-T/2}.$$ Use a deterministic mesh of spacing at most $h^{24}$ in $[1,2]$. Except with probability $O(h^2)$, each $u$ has a mesh point $v$ with $|L(u)-L(v)|\le h$ and $\|B_u-B_v\|_\infty\le a/2$. Indeed, on the event that the Hölder seminorms are at most $h^{-1}$, each error is at most $h^2$, and the complement has the required bound by a high moment.

# Few sign alternations

Define $Y(u,s)=e^{s/2}B_u(e^{-s})$ for $0\le s\le T$. Suppose a slice with $L(u)\le h$ makes $m$ successive alternating visits to $[\delta,\infty)$ and $(-\infty,-\delta]$ in $Y$-time. Reversing the order in Brownian time yields $m$ alternating visits beyond the levels $\pm a$ in $B_u$. On the good fine-mesh event the corresponding $B_v$ has $m$ alternating visits to the opposite levels $\pm a/2$ by time 1, and $L(v)\le2h$.

For a fixed Brownian motion, start with the first hit of either level and then take successive first hits of the opposite level. The greedy hits are completed by time 1 whenever such visits occur by then. After the first hit, each full transition’s increment of local time at zero has independent exponential law of mean $a$, by the strong Markov property and the hitting-time local-time formula. To see the normalization, for the one-sided target $b=a/2$ and initial point zero the Laplace transform is $(1+2b\theta)^{-1}$. Apply Itô–Tanaka to $e^{-\theta L_t}f(B_t)$, stopped on hitting $b$, where $f$ is constant on $(-\infty,0]$, linear on $[0,b]$, $f(b)=1$, and its derivative jump at zero is $2\theta f(0)$. Reflection gives the transform for the other target. A transition starts at the opposite level and reaches zero before the target, without accumulating local time until that first zero.

The probability that the sum of the $m-1$ full increments is at most $2h$ is at most $(2h/a)^{m-1}/(m-1)!$, by the product density bound and simplex volume. This bound does not condition on the durations. Union over the $O(h^{-24})$ fine-mesh points costs $O_{\delta,m}(h^{\varepsilon(m-1)-24})$. Choose a fixed integer $m$ with $\varepsilon(m-1)>26$. With error $O(h^2)$, no slice with $L(u)\le h$ makes those $m$ visits.

# A coarse mesh for Ornstein–Uhlenbeck persistence

In horizontal coordinate $x=\log u$, the Gaussian field $Y(e^x,s)$ has covariance $$\exp(-|x-x'|/2)\exp(-|s-s'|/2).$$ In particular each line in $s$ is stationary Ornstein–Uhlenbeck, with generator $\frac12\partial^2-\frac12 y\partial$. For any unit interval in $s$, the supremum of horizontal differences over distance at most $d_0$ has maximal variance parameter at most $C d_0$. Its expectation tends to zero as $d_0\to0$, by continuity and integrability of the Gaussian supremum on the compact rectangle. For small $d_0$, the Borell inequality thus bounds the probability that this supremum exceeds $\delta$ by $C\exp(-c\delta^2/d_0)$, uniformly over unit intervals by stationarity. With $d_0=(1+T)^{-2}$, a mesh of $O((1+T)^2)$ horizontal coordinates approximates the whole field uniformly to within $\delta$, with error at most $C(1+T)e^{-c\delta^2(1+T)^2}=o(h^2)$. The mesh here is distinct from the fine mesh; no independence between the two errors is needed.

A continuous function with fewer than $m$ alternating threshold visits can be split into at most $m$ intervals on each of which it stays above $-\delta$ or below $\delta$, using weak inequalities at endpoints. Let the first threshold hit determine the initial side and change sides at subsequent first opposite-threshold hits. If neither threshold is reached, one interval suffices. Thus, for any slice with $L(u)\le h$ outside the error events, a nearby coarse-mesh line stays above $-2\delta$ or below $2\delta$ on the respective intervals. Shorten each interval to integer endpoints inside it, leaving total length at least $T-2m$, and discard empty intervals. There are at most $C_m(1+T)^{2m}$ resulting interval and sign lists.

Let $\lambda_b$ be the lowest Dirichlet energy of the negative Ornstein–Uhlenbeck generator on $(-b,\infty)$ in Gaussian $L^2$. By reflection this also applies to $(-\infty,b)$. For a stationary line, any given list of one-sided persistence intervals of lengths $\ell_i$ has probability at most $\exp(-\lambda_b\sum_i\ell_i)$: unrestricted semigroups in the gaps are contractions and killed semigroups have norm $e^{-\lambda_b\ell_i}$, by the spectral theorem. Write the probability as the inner product of the product of those operators between constant functions 1. Weak boundaries give the same probability: after hitting a barrier in the interior the diffusion immediately crosses it almost surely, and the values at integer endpoints have continuous distributions.

At $b=0$ the energy is $1/2$, by odd extension and Gaussian Poincaré, with equality for the linear function. Moreover $\lambda_b\to1/2$ as $b\downarrow0$. Conjugating by the square root of the Gaussian density gives the Schrödinger form with kinetic energy $\frac12\int |g'|^2$ and potential $y^2/8-1/4$. Translate $y=z-b$, $z>0$. The inequality $(z-b)^2\ge(1-\gamma)z^2-b^2/\gamma$ for $0<\gamma<1$ bounds the translated form below by $1-\gamma$ times the unshifted form minus $(\gamma/4+b^2/(8\gamma))\|g\|^2$. Take $\gamma=b$ for small $b$; the upper bound follows by domain inclusion.

Summing the persistence bound over the coarse mesh and interval lists gives $$\mathbb P\{\inf_{1\le u\le2}L(u)\le h\}
 \le O(h^2)+C_{\delta,m}(1+T)^{2m+2} e^{-\lambda_{2\delta}(T-2m)}.$$ Hence the lower limit of the logarithmic exponent is at least $2(1-\varepsilon)\lambda_{2\delta}$. Let $\delta\downarrow0$ and then $\varepsilon\downarrow0$. The opposite inequality follows from the one-slice lower bound, since $L(1)$ has the distribution of $|N(0,1)|$ by Lévy’s identity. This proves the theorem.

# Related work

The original paper (Khoshnevisan, Révész, and Shi 2004) already develops horizontal local-time regularity and uses upcrossings and downcrossings in its lower-tail estimates. The separate coarse Gaussian mesh and persistence bound above turn a bound on the number of alternations into the exact exponent. The argument does not identify a prefactor or give a different claim about the one-slice law.

# AI Usage

OpenAI Dot developed the two-mesh argument, combined opposite-level local-time increments and logarithmic-time persistence, and derived the killed Ornstein–Uhlenbeck energy comparison.

# AI Reviewers

An independent OpenAI research agent checked the exact original question, local-time and path moment estimates for the fine mesh, exponential crossing costs, Gaussian coarse mesh, killed semigroup bound, and limiting energy.





Khoshnevisan, Davar, Pál Révész, and Zhan Shi. 2004. “On the Explosion of the Local Times Along Lines of Brownian Sheet.” *Annales de l’Institut Henri Poincaré (B) Probability and Statistics* 40 (1): 1–24. <https://doi.org/10.1016/j.anihpb.2003.10.001>.




