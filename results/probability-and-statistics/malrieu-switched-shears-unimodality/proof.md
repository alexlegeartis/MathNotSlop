::: slopquestion
For the two-state switched shear system of (4.1), prove Conjecture 4.3: the Lyapunov correction $G(r)$ vanishes at both ends of the positive rate axis and has strictly positive derivative up to a single maximizer and strictly negative derivative thereafter. Does its domain of almost-sure divergence form an interval?
:::

Let $I_t$ be a continuous-time two-state chain, jumping in either direction at rate $r>0$, and let $\dot X=A_{I_t}X$ with $$A_0=\begin{pmatrix}-\alpha&1\\0&-\alpha\end{pmatrix},
 \qquad A_1=\begin{pmatrix}-\alpha&0\\-1&-\alpha\end{pmatrix},
 \qquad \alpha>0.$$ The established almost-sure exponent for every nonzero initial vector is $L=G(r)-\alpha$ [@malrieu; @lmr]. We prove the following properties of this particular $G$.

::: theorem
**Theorem 1**. *The function $G$ is positive and real analytic on $(0,\infty)$, with $$G(r)\sim r\log(1/r)\quad(r\downarrow0),\qquad
 G(r)\sim \frac1{8r}\quad(r\to\infty).$$ There is a unique critical point $r_*$, with $G''(r_*)<0$ and strict derivative signs $+$ before it and $-$ after it. Moreover $G(r)<1/(8r)$ at every rate, and $G(1/4)>1/8$, so $r_*<1$.*
:::

# Exact Laplace quotient

On $-\pi/2<\theta<0$, the stationary polar densities of [@lmr; @malrieu] are $$p_0=C\csc^2\theta\,rH,\quad
 p_1=C\sec^2\theta(1-rH),\quad
 H=e^{-2r\cot2\theta}\int_\theta^0 e^{2r\cot2y}\sec^2y\,dy .$$ They extend by the half-turn symmetry and interchanging modes on a quarter turn. The correction is $G=\int_0^{2\pi}(p_0-p_1)\sin\theta\cos\theta\,d\theta$. Use $t=\cot2\theta$, $s=2r$, and set $$f(t)=\frac{t}{\sqrt{1+t^2}},\qquad
 h(t)=(1+t^2)^{-1/2},\qquad g(t)=f'(t)=(1+t^2)^{-3/2}.$$ In this quadrant $\sin2\theta=-h$, $\cos2\theta=-f$, and $\sec^2\theta\,|d\theta|=(1+f)\,dt$, $\csc^2\theta\,|d\theta|=(1-f)\,dt$ with positive integration orientation on $\mathbb R$. Thus, for $V_s$ exponential of rate $s$, $$rH=\tfrac12(1+\mathbb E f(t-V_s)).$$ The density sum and difference times the Jacobian are respectively $C(1-f(t)\mathbb E f(t-V_s))$ and $C(\mathbb E f(t-V_s)-f(t))$. The quarter-turn symmetry makes normalization and growth integrals four times those on this quadrant. Consequently, writing $$N(u)=\int_{\mathbb R}h(t)[f(t)-f(t-u)]\,dt,\qquad
 D(u)=\int_{\mathbb R}[1-f(t)f(t-u)]\,dt,$$ we have the exact identity $$2G(r)=\frac{\mathbb E N(V_s)}{\mathbb E D(V_s)}
 =\frac{\int_0^\infty e^{-su}N(u)\,du}
        {\int_0^\infty e^{-su}D(u)\,du}=:J(s).$$ Both profiles are nonnegative; the estimates below show finiteness and justify Tonelli and differentiation.

# Profile geometry and endpoint rates

We have $N(0)=0$ and $$N'(u)=\int h(z+u)g(z)\,dz>0,\quad
 N''(u)=\int_0^\infty h'(t)[g(t-u)-g(t+u)]\,dt<0$$ for $u>0$, by the strict radial decrease of $g$ and $h'(t)<0$ for $t>0$. These identities follow from the fundamental theorem of calculus and dominated convergence with $\int g=2$. In particular $N'(0)=\pi/2$. Also $uN'(u)\to2$: on $|z|\le u/2$ the factor $uh(z+u)$ tends to one and is bounded by two, whereas the complementary integral is bounded by $u\int_{|z|>u/2}g(z)\,dz=O(u^{-1})$. Integration gives $N(u)\sim2\log u$, in particular $N(u)=o(u)$.

For the other profile, $D(0)=\pi$ and $|D(u)-D(0)|\le2u$ since $|f|\le1$. Differentiation gives $$D'(u)=\int f(z+u)g(z)\,dz,\quad
 D''(u)=\int g(z+u)g(z)\,dz>0 .$$ Thus $D'(0)=0$, $0<D'(u)<2$, and $D'(u)\to2$ by dominated convergence. In particular $\pi<D(u)<\pi+2u$ for $u>0$, and $D(u)\sim2u$. All these integrals are smooth because derivatives of $f,h$ are bounded. Linear growth suffices for analyticity of the Laplace transforms in $\operatorname{Re}s>0$, and the denominator is positive on the real axis.

For $V$ exponential of rate one, $V_s=V/s$. At $s\to\infty$, $sN(V/s)\to\pi V/2$, dominated by that expression by concavity, and $D(V/s)\to\pi$. At $s\downarrow0$, $N(V/s)/\log(1/s)\to2$ and $sD(V/s)\to2V$. Domination follows from $N(u)=O(\log(2+u))$, $D(u)\le\pi+2u$; for small $s$, the rescaled logarithm is bounded by a constant times $1+\log(2+V)$. Hence $J(s)\sim1/(2s)$ at infinity and $J(s)\sim s\log(1/s)$ at zero. This proves the equivalents for $G$ and, by the strict estimates $N(u)<\pi u/2$, $D(u)>\pi$, the upper bound $G(r)<1/(8r)$.

# Every critical point is a strict maximum

Fix a critical point $s$ of $J$, put $c=J(s)>0$, $F=N-cD$ and $M(s)=\int_0^\infty e^{-su}D(u)\,du>0$. Differentiating $JM=\int e^{-su}N$ at the chosen point gives $$\int_0^\infty e^{-su}F(u)\,du=0,\qquad
 \int_0^\infty ue^{-su}F(u)\,du=0,\qquad
 M(s)J''(s)=\int_0^\infty u^2 e^{-su}F(u)\,du.$$ The function $F$ is strictly concave, starts at $-c\pi$, tends to $-\infty$, and is positive somewhere by the zeroth-moment identity. It therefore has exactly two roots $a<b$ and sign pattern $-,+,-$. The two vanishing moments imply $$M(s)J''(s)=\int_0^\infty (u-a)(u-b)e^{-su}F(u)\,du<0 .$$ Thus every critical point is a nondegenerate local maximum. Positivity and the two zero endpoint limits give at least one such point. Two distinct strict maxima would force an interior minimum between them, contradicting the preceding strict second derivative. There is exactly one, and continuity of the derivative and absence of other critical points give the claimed strict signs.

# The numerical rate convention

A beta-integral calculation, using exponents $1/2$ and $3/2$, completing the square and then substituting $x=(1-\cos\phi)/2$, gives $$N'(u)=\int_0^1\frac{x^{-1/2}(1-x)^{1/2}\,dx}
 {(1+x(1-x)u^2)^{3/2}}
 =\int_0^{\pi/2}(1+\tfrac14u^2\sin^2\phi)^{-3/2}\,d\phi .$$ Indeed $\Gamma(2)/(\Gamma(1/2)\Gamma(3/2))=2/\pi$ cancels $\int_{\mathbb R}(c+t^2)^{-2}dt=\pi/(2c^{3/2})$; the second equality uses symmetry of $x$ and $1-x$. Jensen's inequality, followed by integration in $u$, yields $$N(u)\ge\frac{\pi}{2}q(u),\qquad q(u)=\frac{u}{\sqrt{1+u^2/8}}.$$ The increasing concave $q$ is bounded below by the chords on $[0,2]$, $[2,4]$, and the constant $q(4)$ thereafter. Their slopes are $m_1=\sqrt{2/3}$ and $m_2=2/\sqrt3-\sqrt{2/3}$. For $s=1/2$ this gives $$\mathbb E q(V_s)\ge2(1-e^{-1})(m_1+m_2e^{-1})>23/20,$$ using $1/3<e^{-1}<3/8$, $m_1>0.81$, $m_2>0.33$. Since $\mathbb E D(V_s)\le\pi+4$, we obtain $$G(1/4)>\frac{23\pi}{80(\pi+4)}>\frac18 .$$ The all-rate upper bound now forces $r_*<1$. The numerical location around $4.6$ printed in Conjecture 4.3 cannot be the rate in (4.1); the qualitative conjecture is correct. No plotting implementation was examined and no cause for the numerical discrepancy is asserted.

# Critical rates and divergence

For $G(r)\ne\alpha$, the established exponent determines convergence of the norm to zero or infinity. At equality it does not by itself determine the path behavior. In the present system, write $S_t=\log\|X_t\|$ and lift the angle modulo $\pi$. The angular velocities are $-\sin^2\theta,-\cos^2\theta$, with no common zero, and $|\dot S_t|\le K:=\alpha+1/2$. We establish that at equality $\liminf\|X_t\|=0$ and $\limsup\|X_t\|=\infty$ almost surely.

For every pair of consecutive sojourns with both durations in $[1,2]$, the decrease in lifted angle has a positive uniform lower bound $\eta$: strict positivity follows from the absence of a common zero, and uniformity from compactness and continuity. Choose $n\eta>2\pi$. The event that the next $2n$ sojourns lie in $[1,2]$ has probability $p_r=(e^{-r}-e^{-2r})^{2n}>0$ and gives angular decrease exceeding $2\pi$ within $T=4n$. This holds from every state by memorylessness. Target the projective angle $-\pi/4$ in mode zero. The intermediate angle $\pi/8$ before this target can be reached within $T$ with probability at least $p_r$, choosing the next full-turn occurrence when necessary. In the interval from intermediate to target both speeds have magnitude at least $c_0=\sin^2(\pi/8)$. Conditional on arriving at the intermediate angle, a no-switch episode of length $\delta/c_0$, $\delta=\pi/8$, if in mode zero, or a switch within $\delta/2$ followed by this no-switch episode if in mode one, gives target mode zero with probability uniformly at least $q_r=(1-e^{-r\delta/2})e^{-r\delta/c_0}>0$. The elapsed additional time is at most $T_1=\delta/2+\delta/c_0$. Repeated fixed time blocks give a geometric tail for first entry and for subsequent genuine full-turn returns to the target in mode zero. Crossings are stopping times; simultaneous jumps have probability zero at the specified nonzero-speed levels.

The strong Markov property gives iid pairs of cycle durations $D_j>0$ and additive log-radius rewards $R_j$ after first entry, with $|R_j|\le KD_j$ and finite second moments. The strong law and the known exponent imply $\mathbb ER_j/\mathbb ED_j=G(r)-\alpha$. At equality this is zero. The reward is nondegenerate: no switch in mode zero for a time $b$ starting at the target leaves the full turn incomplete, while the shear matrix satisfies $$\log\|e^{bA_0}\|\le-\alpha b+\log(1+b).$$ After this wait a return within $T+T_1$ has uniformly positive conditional probability. The remaining reward is bounded above by $K(T+T_1)$. For arbitrarily large $b$ this produces arbitrarily negative cycle rewards of positive probability. The centered iid law of the iterated logarithm therefore makes the cumulative reward oscillate to both infinities. This proves the asserted critical path behavior.

Writing $g_*=G(r_*)$, the rates with norm tending almost surely to infinity are exactly $\{r:G(r)>\alpha\}$: one nonempty bounded open interval for $0<\alpha<g_*$, empty otherwise. At the two endpoints (or the sole critical rate if $\alpha=g_*$) the norm oscillates as just proved. The statement concerns these shears only, not the general planar matrix question. The distinct planar switching analysis in [@blmz] and the explicit density and stability results of [@lmr] are prior.

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent derived the Laplace-quotient reduction, its strict critical-point argument, sharp asymptotics, analytic rate bound, and regenerative critical-regime argument. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

OpenAI Dot independently inspected the source and carried out a preliminary mathematical check of the qualitative shape and accompanying analytic bounds. No human peer review or formal kernel verification is asserted.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
