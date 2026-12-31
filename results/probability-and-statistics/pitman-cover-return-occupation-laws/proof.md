# Original questions

Start a nearest-neighbor walk at $0$ on the cycle $\mathbb Z/r\mathbb Z$ and stop on its first return to $0$ after visiting all vertices. Evans and Pitman asked whether the occupation law is invariant under cyclic shifts. Their December 1995 report raised the question and treated sizes $3,4$. The 1997 article reported unequal marginals for symmetric cycles of sizes $3,4,5$ and explicitly conjectured the general case:

> “We suspect, but are unable to prove, that the conclusion holds for the walk on $\mathbb Z_r$ for any $r$.” *[1997 article, p. 427](https://link.springer.com/content/pdf/10.1007/s004400050138.pdf#page=3); [1995 report, p. 3](https://statistics.berkeley.edu/sites/default/files/tech-reports/444.pdf#page=3)*

The nontrivial cycle range is $r\ge3$; the two-state walk alternates, so its two occupation times have the same law.

The analogous Brownian stopping rule first covers the unit circle, then returns to its starting point. Write $T^*$ for this time and $L^\circ_{T^*}$ for its circular local-time field. Pitman had established rotation invariance of all two-point laws in this case. He asked:

> “Is the process $L^\circ_{T^*}$ stationary?” *[Question 26, printed p. 323](https://link.springer.com/content/pdf/10.1007/s004400050066.pdf#page=25) (Pitman 1996)*

His stronger Conjecture 27 on the next page asked:

> “Formula (88) holds for all finite measures $m$ on $[0,1)$.” *[Conjecture 27, printed p. 324](https://link.springer.com/content/pdf/10.1007/s004400050066.pdf#page=26) (Pitman 1996)*

We prove the finite-cycle nonstationarity conjecture and both Brownian statements for driftless Brownian motion.

# Unequal occupation marginals on every finite cycle

Let $p\in(0,1)$ be the clockwise step probability and $q=1-p$. Let $\sigma$ be the number of steps to the cover-and-return stop, and $C_v$ the number of visits to vertex $v$ at step indices $0,\ldots,\sigma-1$. On the integer interval $[0,r]$ with the same step probabilities, let $T_i$ denote first hit of $i$, and set $$h=\mathbb P_1(T_{r-1}<T_0),\qquad
 g=\mathbb P_{r-1}(T_1<T_r).$$



**Theorem 1**. *For every $r\ge3$, $\mathbb P(C_0=1)=ph+qg$ and $$\mathbb P(C_{-1}=1)-\mathbb P(C_0=1)=phg(1-h)>0.$$ The continuous-time cycle walk with identical exponential holding rates has different marginal occupation laws at $0$ and $-1$.*



The event $C_0=1$ requires the first excursion away from $0$ to cover the cycle. Cut at $0$, with the cut vertex represented by both endpoints of $[0,r]$. A first clockwise step starts at $1$ and requires hitting $r-1$ before $0$; a first counterclockwise step starts at $r-1$ and requires hitting $1$ before $r$. This gives $ph+qg$.

Now cut at the distinct neighbor $-1$, so the root is at coordinate $1$. Before the first visit to the cut, the visited interval is $[1,M]$ for some $M\le r-1$. At the first cut visit the cycle is fully covered if and only if $M=r-1$, an event of probability $h$. We require a return to the root after cover without any further visit to the cut. If cover is complete, the conditional probability is $p+qg$: the next clockwise step reaches the root, while the counterclockwise step must be followed by a hit of $1$ before $r$. If cover is incomplete, a counterclockwise departure to $r-1$ succeeds exactly if it reaches $1$ before $r$, since that trip visits all missing vertices. A clockwise departure to $1$ is too early to stop and must reach $r-1$ before $0$, then $1$ before $r$. This gives conditional probability $qg+phg$. The weighted sum is $ph+qg+phg(1-h)$, with $g>0$ and $0<h<1$.

If the holding rate is $\mu>0$, then, conditional on $C_v$, the occupation $\Lambda_v$ is a sum of $C_v$ independent $\mathrm{Exp}(\mu)$ variables. Its Laplace transform is $\mathbb E(\mu/(\mu+s))^{C_v}$. Multiplication by $s/\mu$ and $s\to\infty$ recovers $\mathbb P(C_v=1)$, so the occupation marginals differ. In the symmetric walk, gambler’s ruin gives $h=g=1/(r-1)$ and a difference $(r-2)/(2(r-1)^3)$.

#### First asymmetric jump count.

The earliest $j$ for which the subprobability $\mathbb P(C\in\cdot,\sigma=j)$ fails cyclic invariance is $j=2(r-1)$. A lifted zero-winding stopped loop must span at least $r-1$ edges and cross each twice. Thus, for $j\le2(r-1)$, the nonzero-winding stopped paths are precisely the paths whose first winding occurs at $j$: a first winding covers the cycle and returns to the root, and a prior return after cover would require a zero-winding loop shorter than $2(r-1)$. Evans and Pitman’s Proposition 1.1 makes the occupation law at first winding cyclically invariant; the multivariate exponential-holding transform gives discrete count invariance too, also at each fixed total count.

At $2(r-1)$ a zero-winding path traverses each edge of an interval of $r-1$ edges once in each direction. For a profile with count one at a chosen adjacent pair and two elsewhere, these vertices are the interval’s endpoints, with a unique lift interval containing the root. There is one doubled traversal if the root is an endpoint and two if it is in the interior, according to which endpoint is visited first. The earlier central return in the latter case does not yet cover the cycle. Every traversal has weight $(pq)^{r-1}$, so the two rotated profiles differ in mass by exactly $(pq)^{r-1}$, while their winding contributions agree.

# The Brownian law is rotation invariant

For the lifted standard Brownian motion $B$ from $0$, let $T_\pm$ be the first hit of $\{-1,1\}$, and for a finite nonnegative measure $m$ on the unit circle put $$b(m)=\mathbb E\exp\!\left(-\int L^\circ_{T_\pm}\,dm\right).$$



**Theorem 2**. *Writing $b=b(m)$, the Laplace functional at first return after cover is $$\mathbb E\exp\!\left(-\int L^\circ_{T^*}\,dm\right)
 =
 \frac{b}{1+b}\left(1+
 \frac{b}{\sqrt{1-b^2}}\operatorname{arctanh}\sqrt{1-b^2}\right),$$ with value $1$ at $b=1$. In particular the field $L^\circ_{T^*}$ is rotation invariant.*



#### The interval solution in Pitman’s formula.

First take $m(dt)=a(t)\,dt$ for a smooth nonnegative periodic density, not identically zero. Let $D(u,v)$ be the value at $v$ of the solution of $y''=2ay$ with $y(u)=0,y'(u)=1$. Pitman’s $\Psi(m)$ from Eq. (30) is $D(0,1)$: iteration of $y(t)=t+\int_0^t2(t-s)a(s)y(s)\,ds$ gives products of the spacings of $0,s_1,\ldots,s_n,1$ integrated against $2^n\prod_i m(ds_i)$, exactly the series in that equation. Bounded $a$ gives absolute convergence.

Under rescaling an interval $[u,v]$ to unit length, the density becomes $(v-u)^2 a(u+(v-u)t)$ and the initialized solution is divided by $v-u$. Thus the numerator terms $x\Psi(xm_{0x})$ and $(1-x)\Psi((1-x)m_{x1})$ in Pitman’s Eq. (87) are $D(0,x)$ and $D(x,1)$. The shifted unit-interval term $\Psi(m_x)$ is $D(x,x+1)$. His identity is therefore $$\tag{1}
 \mathbb E e^{-\int L^\circ_{T^*}\,dm}
 =\frac{1}{D(0,1)}\int_0^1
 \left(\frac{D(0,x)+D(x,1)}{D(x,x+1)}\right)^2dx .$$

#### Positive Floquet solutions.

Let $M$ send $(y(0),y'(0))$ to $(y(1),y'(1))$. Its determinant is one, its off-diagonal entries are positive, and its diagonal entries exceed one by the integral equations for the solutions initialized at $(1,0)$ and $(0,1)$. Its multipliers are $\rho>1$ and $\rho^{-1}$. Choose corresponding solutions $f_\pm$ with positive values at zero. Periodicity gives $f_\pm(x+1)=\rho^{\pm1}f_\pm(x)$. Both endpoints on $[0,1]$ are positive. Neither solution can be negative between zeros, since it is concave where it is negative; an interior zero of a nonnegative solution would force zero derivative and the zero solution. Thus $f_\pm>0$. The constant $W=f'_+f_--f_+f'_-$ is positive, since $R=f_+/f_-$ satisfies $R'=W/f_-^2$ and $R(1)=\rho^2R(0)$.

The first-winding transform satisfies $b=2/\operatorname{tr}M$. In fact Feynman–Kac gives $b=u(0)$ for $u''=2au$ on $[-1,1]$ with boundary values 1. Periodicity makes the transfers from the origin to the two endpoints $M$ and $M^{-1}$. Since $M+M^{-1}=(\operatorname{tr}M)I$, adding the two boundary values gives $2=(\operatorname{tr}M)u(0)$.

#### The three integrals.

The Wronskian formula $$D(u,v)=\frac{f_+(v)f_-(u)-f_-(v)f_+(u)}{W}$$ now turns the quotient in (1) into $$\frac{f_-(0)/f_-(x)+\rho f_+(0)/f_+(x)}{\rho+1}.$$ The three integrals appearing on squaring are boundary terms: $$\int_0^1\frac{dx}{f_-^2(x)}=\frac{(\rho^2-1)R(0)}{W},\qquad
 \int_0^1\frac{dx}{f_+^2(x)}=\frac{1-\rho^{-2}}{W R(0)},$$ $$\int_0^1\frac{dx}{f_+(x)f_-(x)}=\frac{2\log\rho}{W}.$$ Indeed these follow by differentiating $R,R^{-1},\log R$. Using $$D(0,1)=(\rho-\rho^{-1})f_+(0)f_-(0)/W$$ in (1) gives $$\frac{2\rho}{(\rho+1)^2}
     \left(1+\frac{2\rho\log\rho}{\rho^2-1}\right).$$ This is the asserted formula since $b=2/(\rho+\rho^{-1})$. The last of the three integral identities also yields $$\int_0^1\frac{dx}{\Psi(m_x)}
 =\frac{2\log\rho}{\rho-\rho^{-1}}
 =\frac{b}{\sqrt{1-b^2}}\operatorname{arctanh}\sqrt{1-b^2},$$ answering the auxiliary Eq. (84) question in Pitman (Pitman 1996, 324).

#### All finite test measures.

Approximate $m$ weakly by convolution with periodic smooth approximate identities, adding a vanishing uniform density if necessary. Circular local times at these finite stopping times are continuous on the compact circle. Their integrals converge and the Laplace factors are bounded by 1. Dominated convergence therefore extends the identities, including Eq. (84) via its probabilistic representation, to all such $m$. The scalar functions extend continuously at $b=1$. By Pitman’s first-winding theorem (Pitman 1996, Corollary 10), $b(m)$ is unchanged by rotation of $m$. Finite atomic tests give the joint Laplace transforms of all finite marginals; on a countable dense set these determine the law of the continuous field.

# Related Work

Pitman (Pitman 1996) proved rotation invariance at first winding and derived Eq. (87) for first return after cover. His evaluation Eq. (88) applies to measures on at most two points or constant density on one arc. Our proof uses his probabilistic reduction; the new step evaluates Eq. (87) for general measures. Evans and Pitman (Evans and Pitman 1997, sec. 4) computed unequal marginals in three small cycles and conjectured the general result. Their Proposition 1.1, and Marchal’s construction (Marchal 1999), concern other stationarizing times. A 2026 cyclic first-passage symmetry concerns sums of successive passage times rather than occupation at cover-and-return (Busiello, Liang, and Pigolotti 2026). Neither the Brownian argument nor the claim here covers Brownian motion with nonzero drift.

# AI Usage

OpenAI Dot computed the finite-cycle marginal gap by cutting at one vertex, and evaluated the Brownian integral using the positive Floquet solutions and their ratio identities.

# AI Reviewers

A separate OpenAI research agent checked the cycle probabilities, the first asymmetric jump count, and the Brownian transform identities and their extension to finite measures.





Busiello, Daniel Maria, Shiling Liang, and Simone Pigolotti. 2026. “Non-Equilibrium Symmetry of Cyclic First-Passage Times.” *New Journal of Physics* 28: 064602. <https://doi.org/10.1088/1367-2630/ae6fde>.





Evans, Steven N., and Jim Pitman. 1997. “Stopped Markov Chains with Stationary Occupation Times.” *Probability Theory and Related Fields* 109: 425–33. <https://doi.org/10.1007/s004400050138>.





Marchal, Philippe. 1999. “Cycles Hamiltoniens Aléatoires Et Mesures d’occupation Invariantes Par Une Action de Groupe.” *Comptes Rendus de l’Académie des Sciences de Paris, Série I* 329 (10): 883–886. <https://doi.org/10.1016/S0764-4442(00)87493-5>.





Pitman, Jim. 1996. “Cyclically Stationary Brownian Local Time Processes.” *Probability Theory and Related Fields* 106: 299–329. <https://doi.org/10.1007/s004400050066>.




