# The Fixed-Threshold Jump Gaps of the q-Ornstein–Uhlenbeck Process (2009)

Alexey Kravatskiy

Research led by OpenAI Dot

For a stationary $(\alpha,q)$-Ornstein–Uhlenbeck process with $\alpha>0$ and $-1<q<1$, consider jumps whose absolute size exceeds a fixed positive threshold smaller than the diameter of the state space. We obtain a convergent integral series for the exact inter-jump distribution and all finite joint gap distributions. The typical gap is a nontrivial mixture of exponential distributions, and the gap sequence is not independent for any such threshold. A killed semigroup yields the laws; a triple-gap identity and the $q$-Hermite spectrum rule out renewal.



## Original question
Szabłowski [Szabłowski (2012)](https://doi.org/10.1137/S0040585X97985674) asks about the distribution and independence of inter-jump intervals in [Section 5(1), p. 11, of the October 2009 preprint](https://arxiv.org/pdf/math/0507303v5#page=11). The [October 2011 revision, Section 5(3), p. 16](https://arxiv.org/pdf/math/0507303v7#page=16), specifies a fixed positive minimum jump size; the English journal version (2012) repeats the question on pp. 649–650. After asking for the length distribution and suggesting an exponential law, the author asks:
> Do they form a renewal process i.e. are those intervals independent?
We answer all parts of the fixed-threshold question, distinguishing the interval from a typical jump from the forward waiting time at a stationary deterministic clock time.

## Transition and jump kernels
Fix $\alpha>0$, $-1<q<1$, let $L=2/\sqrt{1-q}$, and write $E=[-L,L]$. We use the stationary reversible Markov semigroup $P_t$ of [Szabłowski (2012)](https://doi.org/10.1137/S0040585X97985674), and its càdlàg strong Markov version (Theorems 2–3). Write $(a;q)_\infty=\prod_{k\geq0}(1-aq^k)$ and $(q)_\infty=(q;q)_\infty$. The stationary probability $\pi(dy)=p(y)\,dy$ has density
$$
p(y)=\frac{\sqrt{1-q}(q)_\infty}{2\pi}
\sqrt{4-(1-q)y^2}
\prod_{k\geq1}\big[(1+q^k)^2-(1-q)q^k y^2\big].
$$
The transition density with respect to $\pi$ for $t>0$ is
$$
\begin{aligned}
K_t(x,y)&=(e^{-2\alpha t};q)_\infty
\prod_{k\geq0}\Phi_k(t,x,y)^{-1},\\
\Phi_k(t,x,y)&=(1-a^2)^2-(1-q)a(1+a^2)xy\\
&\qquad +(1-q)a^2(x^2+y^2),\qquad a=e^{-\alpha t}q^k.
\end{aligned}
$$
The continuous $q$-Hermite polynomials $H_n$ form a complete orthogonal basis in $L^2(\pi)$ with $P_tH_n=e^{-\alpha nt}H_n$ and $H_0=1$, by the same source. Completeness also follows from density of polynomials. Let $A$ be the selfadjoint generator of $P_t$.

Wang [Wang (2016)](https://arxiv.org/abs/1603.09685), Proposition 2.1 and Eqs. (2.4)–(2.5), already uses the off-diagonal small-time kernel and grid detection for extreme jumps. For an arbitrary fixed $h\in(0,2L)$ we use the off-diagonal kernel
$$
k(x,y)=\frac{2\alpha(q)_\infty}{(1-q)(x-y)^2}
\prod_{k\geq1}\Phi_k(0,x,y)^{-1},\qquad x\ne y.
$$
Indeed $K_t(x,y)/t\to k(x,y)$ uniformly on $|x-y|\geq h_0$ for every $h_0>0$. The $k=0$ denominator at $t=0$ is $(1-q)(x-y)^2$, and the numerator divided by $t$ tends to $2\alpha(q)_\infty$. For the other factors, set $x=L\cos\theta$ and $y=L\cos\varphi$; then
$$
\Phi_k(t,x,y)=|1-ae^{i(\theta+\varphi)}|^2
              |1-ae^{i(\theta-\varphi)}|^2.
$$
Since $|a|\leq |q|^k$ for $k\geq1$, the products converge uniformly and are bounded above and below by positive constants. Their reciprocals and first two $x,y$ derivatives converge uniformly as well, by polynomial differentiation and geometric summability. Thus $k$ is positive and smooth up to second derivatives away from the diagonal. The displayed stationary product also gives
$$
p(y)=c_+\sqrt{L-y}\,(1+O(L-y)),\qquad y\uparrow L,
$$
with $c_+>0$, and the analogous behaviour at $-L$. These statements hold for negative $q$ and for $q=0$.

On $L^2(\pi)$ define
$$
(Jg)(x)=\int_{|y-x|\geq h}k(x,y)g(y)\pi(dy),
\qquad \lambda=J1,\qquad R=\langle1,\lambda\rangle_\pi.
$$
The bounded symmetric kernel gives a selfadjoint bounded operator $J$ that preserves nonnegativity. The function $\lambda$ is continuous by dominated convergence at the moving boundary, and $R>0$ since qualifying interior pairs have positive measure. We do not require $J$ to be positive semidefinite.

**Theorem.**
The stationary point process of jumps of absolute size at least $h$ has intensity $R$. Define
$$
T_t=e^{t(A-J)},\qquad V(t)=\langle1,T_t1\rangle_\pi.
$$
The forward waiting time from a stationary deterministic time has survival $V$. From a typical qualifying jump, the next gap has survival and density
$$
S(t)=\frac{\langle\lambda,T_t1\rangle_\pi}{R},
\qquad -S'(t)=\frac{\langle\lambda,T_t\lambda\rangle_\pi}{R}.
$$
It has mean $1/R$ and is a nontrivial mixture of positive-rate exponential laws. The joint density of $m$ successive typical-jump gaps is
$$
\frac1R\langle\lambda,T_{t_1}JT_{t_2}J\cdots JT_{t_m}\lambda\rangle_\pi
\quad(t_1,\ldots,t_m>0).
$$
They are not independent. For $h\geq2L$ there are almost surely no qualifying jumps, and for $q=1$ the classical OU process has continuous paths; these cases have no such inter-jump distribution.


## Killed semigroup and its explicit series
The bounded perturbation of $A$ gives the selfadjoint semigroup
$$
\begin{aligned}
T_t=P_t+\sum_{m=1}^\infty (-1)^m
\int_{0<s_1<\cdots<s_m<t}
&P_{s_1}JP_{s_2-s_1}J\cdots JP_{t-s_m}\,
 ds_1\cdots ds_m. \tag{1}
\end{aligned}
$$
If $C\geq\|J\|$, the $m$th term has norm at most $(Ct)^m/m!$; truncation after order $M$ has error at most $e^{Ct}(Ct)^{M+1}/(M+1)!$. All entries of this series are explicit kernels already given above. It satisfies Duhamel's formula
$$
T_t=P_t-\int_0^t P_{t-u}JT_u\,du.
$$

For completeness we identify it with killing at the first qualifying jump. On a mesh of width $\Delta$ let $M_\Delta(x,dy)=1_{\{|y-x|\geq h\}}P_\Delta(x,dy)$ and $Q_\Delta=P_\Delta-M_\Delta$. The uniform kernel limit yields $M_\Delta/\Delta\to J$ in operator norm. The positive sub-Markov operator $Q_\Delta$ is an $L^2(\pi)$ contraction by Cauchy–Schwarz and stationarity of $P_\Delta$.

On each finite interval, there are almost surely no jumps with size exactly $h$. Indeed such jumps would be detected in the band $(h-\eta,h+\eta)$ on sufficiently fine meshes, by the left and right limits and finiteness of jumps of size at least $h/2$. Fatou's lemma bounds their expected number by the interval length times $\iint_{h-\eta<|x-y|<h+\eta}k(x,y)\pi(dx)\pi(dy)$, which tends to zero as $\eta\downarrow0$. This also applies at $h=2L$. There are no jumps at deterministic times by stochastic continuity and the càdlàg property.

Mesh-mark counts, ordered times and pre/post states converge almost surely to the qualifying jump records on each finite deterministic interval. For if shrinking mesh intervals have increments bounded away from zero, a subsequence of both endpoints converges to a common time. The left and right limits show that a nonvanishing increment must cross a jump at that time. There are finitely many jumps of size at least $h/2$, and none exactly at threshold. Their mesh intervals eventually isolate them, with convergent pre/post values, and no spurious marked interval can persist. The counts are uniformly integrable: conditional on the preceding mesh history each mark has probability at most $C'\Delta$, by the uniform kernel limit. The expected count is at most $C't$ and the sum of expected indicators of distinct ordered pairs at most $(C't)^2$. Convergence of bounded continuous mark tests and then a monotone-class argument gives the stationary intensity measure
$$
dt\,\pi(dx)J(x,dy).
$$
In particular its total intensity is $R$.

Duhamel's formula and strong continuity give $(T_\Delta-Q_\Delta)g=o(\Delta)$ for every $g\in L^2(\pi)$. The estimate is uniform for $g$ on the compact orbit $\{T_sg_0:0\leq s\leq t\}$, since $\|(T_\Delta-Q_\Delta)/\Delta\|$ is uniformly bounded. Telescoping the product, using contractivity of $Q_\Delta$, thus gives $Q_\Delta^j g\to T_{j\Delta}g$ uniformly for $j\Delta\leq t$ in norm. The record limit identifies, for $\pi$-almost every $x$,
$$
T_tg(x)=\mathbb E_x[g(X_t)1_{\{\text{no qualifying jump in }(0,t]\}}],
$$
first for continuous bounded $g$ and then by a monotone class. This also proves positivity and contractivity of $T_t$.

Write $\tau$ for the next qualifying jump time. The analogous grid kernel for the first mark at step $j$ is $Q_\Delta^{j-1}M_\Delta$. Testing against an initial bounded function and summing over durations in a finite interval, the operator-norm limit for $M_\Delta/\Delta$ and the strong grid-product limit give the Riemann integral of $T_tJ$ over that interval. The almost sure record limit gives the first-mark law. Consequently
$$
\mathbb E_x[1_{\{\tau\in dt\}}g(X_\tau)]=(T_tJg)(x)\,dt. \tag{2}
$$
Here the identity is a kernel identity for $\pi$-almost every initial state, extended from bounded continuous tests by a monotone class. It holds under any $\pi$-absolutely-continuous initial distribution. The post-mark law is again absolutely continuous since $J$ has a bounded density relative to $\pi$ and $T_t$ is a killed stationary semigroup. Successive qualifying jump times are stopping times of the adapted càdlàg process, so the strong Markov property permits iteration of (2).

There is no mass at $\tau=\infty$ under such initial laws. Put $f_t=T_t1$; it decreases to $f_\infty\geq0$ in $L^2(\pi)$, with $T_sf_\infty=f_\infty$. Since $1\in\operatorname{Dom}(A-J)$ and $A1=0$, $f'_t=-T_t\lambda$. Selfadjointness and invariance imply $\langle f_\infty,\lambda\rangle_\pi=0$ by differentiating $\langle f_\infty,f_t\rangle_\pi$ at zero. Positivity of $Jf_\infty$ and $\langle1,Jf_\infty\rangle_\pi=0$ give $Jf_\infty=0$. Duhamel now gives $P_tf_\infty=f_\infty$, hence $f_\infty$ is constant by the known eigenbasis. Since $\lambda$ has positive mean, this constant is zero. In particular
$$
\int_s^\infty T_u\lambda\,du=f_s \tag{3}
$$
as a strong improper integral, by integrating $-f'_u$.

## The gap laws and their exponential mixture
The intensity measure shows that the Palm law, namely the law seen from a typical qualifying jump, has pre/post distribution $\pi(dx)J(x,dy)/R$. Its post-state marginal is $\lambda(y)\pi(dy)/R$ by symmetry. The Markov future from this state follows by applying the strong Markov property at the jumps in the intensity sum. The survival formula in the theorem follows from this marginal and killing. The density and joint gap formula follow from (2); the last $J$ acting on $1$ becomes $\lambda$. Stationary clock-time survival is $V(t)=\langle1,T_t1\rangle_\pi$, and $V'(t)=-RS(t)$, so the Palm mean is $1/R$ since $V(0)=1$ and $V(\infty)=0$. Stationarity of consecutive Palm gaps also follows from (3): the post-state marginal is invariant under the transition $\int_0^\infty T_uJ\,du$ since $J=J^*$ and $\int_0^\infty T_u\lambda\,du=1$. Substituting (1) gives convergent explicit integral formulas with the stated error bound.

As $T_t$ is a selfadjoint contraction semigroup, $B=-(A-J)$ is nonnegative selfadjoint. Let $\mu$ be the spectral measure of $B$ in the unit vector $1$. Then
$$
V(t)=\int_0^\infty e^{-ut}\mu(du),\qquad
S(t)=\int_0^\infty e^{-ut}\frac{u}{R}\,\mu(du).
$$
Indeed $\mu(\{0\})=0$ since $V(\infty)=0$, and $\int u\,\mu(du)=\langle1,B1\rangle_\pi=R$. Thus the second integral is a probability mixture of exponential survivals. If it were a single exponential, uniqueness of the Laplace transform and absence of an atom at zero would force $\mu$ to be a point mass. This would give $B1=\lambda$ constant.

In fact $\lambda$ is nonconstant for every admissible $h$. If $h\geq L$, then $\lambda(0)=0$ while $\lambda$ is positive near the endpoints. If $h<L$, set $x_0=L-h$. The lower-destination integral with $y\leq x-h$ is $C^2$ near $x_0$, because its moving endpoint $L-2h$ is strictly interior. The upper-destination integral over $y\geq x+h$ is zero for $x>x_0$, and for $x\uparrow x_0$ equals
$$
c_0(x_0-x)^{3/2}+O((x_0-x)^{5/2}),\qquad c_0>0, \tag{4}
$$
by the square-root boundary density and smooth positive kernel. If $\lambda$ were constant, the lower integral would be constant on the right, and therefore differ from that constant by $O((x-x_0)^2)$ on the left. It cannot cancel (4). Hence the exponential mixture is nontrivial.

## Nonrenewal for every threshold
Suppose the successive Palm gaps $G_1,G_2,\ldots$ were independent. By the joint law, selfadjointness, and (3),
$$
\mathbb P(G_1>s,G_2\in dv,G_3>t)
=\frac1R\langle f_s,JT_vJf_t\rangle_\pi\,dv,\quad v>0.
$$
Its density has right limit at $v=0$ equal to $\langle Jf_s,Jf_t\rangle_\pi/R$. Under independence this is $S(s)S(t)\|\lambda\|^2/R$, since the middle-gap density is $\langle\lambda,T_v\lambda\rangle_\pi/R$. Taking $t=0$ and then $t=s$ and expanding the squared norm gives
$$
Jf_s=S(s)\lambda,\qquad s\geq0. \tag{5}
$$
Use Duhamel and $P_s1=1$ to write $f_s=1-\int_0^s S(u)P_{s-u}\lambda\,du$. Apply $J$ and project against any $g\perp\lambda$. By (5),
$$
\int_0^s S(u)\langle g,JP_{s-u}\lambda\rangle_\pi\,du=0.
$$
The Laplace transform on positive arguments of $S$ is strictly positive, since $S$ is continuous and $S(0)=1$. Fubini and uniqueness of Laplace transforms therefore imply $\langle g,JP_t\lambda\rangle_\pi=0$ for all $t\geq0$. Hence $JP_t\lambda\in\operatorname{span}\{\lambda\}$.

Let $e_n=H_n/\|H_n\|$ and write $\lambda=\sum a_ne_n$. For $g\perp\lambda$ we have
$$
\sum_{n\geq0}a_n\langle g,Je_n\rangle_\pi z^n=0,\qquad z=e^{-\alpha t}\in(0,1).
$$
The coefficients are absolutely summable by Cauchy–Schwarz and Parseval. Uniqueness of power series gives $a_n\langle g,Je_n\rangle_\pi=0$ for each $n$. As $\lambda$ is nonconstant, some $a_n\ne0$ for $n\geq1$. For this $n$, $JH_n=c\lambda$ with a real constant $c$. These are continuous functions on $E$, so their equality in $L^2(\pi)$ holds pointwise.

We show this is impossible. Set $x_0=L-h$ again. For $h<L$, the lower-destination portion of $J(H_n-c)$ is $C^2$ near $x_0$. It must vanish just to the right, where there is no upper portion. On the left the upper portion has expansion
$$
c_0(H_n(L)-c)(x_0-x)^{3/2}+O((x_0-x)^{5/2}),
$$
whereas the lower portion is $O((x-x_0)^2)$. Their sum being zero forces $c=H_n(L)$. If $h\geq L$, take $x<x_0$ approaching $x_0$. The lower-destination portion is absent, including the boundary case $h=L$. The upper interval shrinks to $L$, so $JH_n(x)/\lambda(x)\to H_n(L)$, also forcing this value of $c$.

Finally the usual finite Laurent formula for continuous $q$-Hermite polynomials, in the normalization of [Szabłowski (2012)](https://doi.org/10.1137/S0040585X97985674), gives
$$
H_n(L\cos\theta)=(1-q)^{-n/2}
 \sum_{j=0}^n {n\brack j}_q e^{i(n-2j)\theta},
\qquad {n\brack j}_q=\frac{(q)_n}{(q)_j(q)_{n-j}}.
$$
Here $(q)_n=\prod_{k=1}^n(1-q^k)$, with $(q)_0=1$. The formula follows from the $q$-Hermite recurrence (or the $q$-binomial recurrence). For $-1<q<1$ all coefficients are positive. Pairing conjugates gives cosines with positive coefficients, and among their nonzero frequencies is 1 for odd $n$, or 2 for even $n$. On $0<\theta<\pi$ at least one such cosine is strictly less than 1. Therefore $H_n(y)<H_n(L)$ at every interior point $y$ for $n\geq1$. For $\lambda(x)>0$, $JH_n(x)/\lambda(x)$ is a weighted expectation under a positive density supported in that interior, and so is strictly less than $H_n(L)$. This contradicts the preceding conclusion. The assumed independence is impossible.

## Related work and scope
Wang [Wang (2016)](https://arxiv.org/abs/1603.09685), Theorem 1.1, obtains Poisson asymptotics for rare, one-directional extreme jumps as their threshold approaches the maximum. Proposition 2.1 and its proof already employ the discretized jump detection and off-diagonal density estimates extended above. The limit in that paper is not the fixed-threshold Palm law. Bryc and Wang [Bryc and Wang (2016)](https://arxiv.org/abs/1511.06667) study local tangent processes, and Wang [Wang (2018)](https://arxiv.org/abs/1609.00338) studies extreme-process limits. Our conclusion concerns every fixed admissible positive threshold, including all negative and zero values of $q$ in $(-1,1)$. It does not concern a simultaneous ordering of all arbitrarily small jumps, or the original paper's separate jump-size and quadratic-variation questions.

## AI Usage
OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers
An independent OpenAI Dot researcher verified the mathematical proof, the exact original question and the related literature within the stated scope.

## References

- [Szabłowski (2012)](https://doi.org/10.1137/S0040585X97985674)
- [Wang (2016)](https://arxiv.org/abs/1603.09685)
- [Bryc and Wang (2016)](https://arxiv.org/abs/1511.06667)
- [Wang (2018)](https://arxiv.org/abs/1609.00338)
