# Original questions

The gap from an arrival to the next arrival, observed under Palm probability, differs from the wait from an ordinary stationary time to the next arrival. Write $T$ for the gap, $W$ for the wait, and $\mathrm{SCV}(X)=\operatorname{Var}(X)/(\mathbb EX)^2$ for squared coefficient of variation. Asanjarani and Nazarathy ask, for a general Cox process on the line, whether

> “whenever $\mathbb E[(T_1^b)^2]$ is finite, it holds that $c^2\ge 1$.” *Asanjarani and Nazarathy, §4, p. 4 (Asanjarani and Nazarathy 2018); also Asanjarani’s thesis, p. 153 (Asanjarani 2018).*

Here $T_1^b=T$ and $c^2=\mathrm{SCV}(T)$. He et al. (He et al. 2021, sec. 4.3) later asked four questions about a Markov-modulated Poisson process: ordinary stochastic orders for $W$, a unit lower bound for $\mathrm{SCV}(W)$, dependence on phase speed, and convexity in the arrival rates.

# Palm gaps of a Cox process



**Theorem 1**. *Let a stationary Cox process on $\mathbb R$ be directed by an atomless, locally finite random measure of finite positive mean intensity. Let $\mu$ be its mean intensity conditional on the directing measure being nonzero. Its Palm gap $T$ has mean $1/\mu$ and dominates $\mathrm{Exp}(\mu)$ in convex order. In particular $\mathrm{SCV}(T)\ge1$. Equality holds if and only if, conditional on being nonzero, the directing measure is almost surely $\mu$ times Lebesgue measure. Conditional on the nonempty component, the ordinary stationary wait $W$ also dominates $\mathrm{Exp}(\mu)$ in ordinary stochastic order.*





*Proof.* Write $\Lambda$ for the directing measure and work on the invariant event $\Lambda\ne0$. Conditioning on this event leaves the Palm law unchanged: the zero-measure component contributes nothing to the Campbell formula, and conditioning rescales the intensity by the same factor as the expected sums in that formula. On the active component each half-line has infinite mass almost surely. Indeed, the event of finite mass on a half-line is invariant under translation. Under its conditional stationary law, unit interval masses in that direction tend to zero almost surely and are identically distributed, so every integer unit interval has zero mass. This would give $\Lambda=0$. Conditional Poisson sampling therefore gives points arbitrarily far in both directions.

For any $t\ge0$, the interval $(0,t]$ is empty precisely when the last point $s\le0$ has its successor to the right of $t$. Apply the Campbell formula to sum this indicator over candidate points $s$, using the Palm gap as the mark. The resulting identity and Jensen’s inequality give $$\tag{1}
 \mu\mathbb E^0(T-t)_+
 =\mathbb P(W>t)
 =\mathbb E\exp\{-\Lambda((0,t])\}
 \ge \exp(-\mu t).$$ The equality at $t=0$ gives the common mean $1/\mu$. For the exponential law itself, the mean excess above $t$ is $e^{-\mu t}/\mu$. Thus (1) is exactly the stop-loss characterization of convex order. Integrating it gives $\mathbb E^0 T^2\ge2/\mu^2$, with an infinite second moment permitted.

If equality holds in variance, the continuous nonnegative Jensen gap in (1) has zero integral and vanishes at all $t$. Continuity follows from atomlessness and bounded convergence. Strict convexity of $z\mapsto e^{-z}$ then gives $\Lambda((0,t])=\mu t$ almost surely for each rational $t>0$. By stationarity this holds for every rational interval on a common probability-one event, identifying $\Lambda=\mu\,dt$ there. The converse follows from the exponential gaps of a homogeneous Poisson process. ◻



Thus an ordinary nonempty Cox process with $\mathrm{SCV}(T)=1$ is homogeneous Poisson. If an empty component is allowed, the exact equality class consists of mixtures of the empty process and a homogeneous Poisson process of a single rate. The conclusion concerns event-stationary gaps; it does not give a unit lower bound for $\mathrm{SCV}(W)$.

# Finite-state Markov modulation

Let $Q$ be an irreducible finite continuous-time generator with invariant law $\pi$, and $D=\operatorname{diag}(d_i)\ge0$ nonzero. Denote by $xQ$ the generator at phase speed $x>0$. Write $W_x,T_x$ for the ordinary wait and Palm gap and $\mu=\pi D\mathbf1$. Conditioning on the path of the phase chain gives $$\tag{2}
 F(x):=\mathbb E W_x=\langle\mathbf1,(D-xQ)^{-1}\mathbf1\rangle_\pi,
 \qquad \mathrm{SCV}(T_x)=2\mu F(x)-1 .$$ The second identity follows by integrating the equality in (1). The formula is also He et al.’s equation (3.1).

## Speed monotonicity

Write $-Q=S+A$, the self-adjoint and skew-adjoint parts in $L^2(\pi)$. By the Dirichlet form $S$ is positive semidefinite and has kernel the constants. Also $A\mathbf1=0$. The matrix $H_x=D+xS$ is positive definite because the kernel of $S$ contains no nonzero vector annihilated by $D$. Symmetrizing the inverse gives $$\operatorname{Sym}(D-xQ)^{-1}=K_x^{-1},
 \qquad K_x=H_x+x^2A^*H_x^{-1}A.$$ Indeed, factor $D-xQ=H_x^{1/2}(I+B_x)H_x^{1/2}$ with $B_x=xH_x^{-1/2}AH_x^{-1/2}$. The symmetric part of $(I+B_x)^{-1}$ is $(I-B_x^2)^{-1}$. This is the finite-dimensional form of the standard symmetrized inverse identity (Duncan, Lelièvre, and Pavliotis 2016, Lemma 3). Differentiating with both parts scaled gives $$K_x'=S+x A^*H_x^{-1}(2D+xS)H_x^{-1}A\succeq 0.$$ Its kernel is the constants, since $S$ has exactly that kernel and $A\mathbf1=0$. Therefore $$F'(x)=-\langle K_x^{-1}\mathbf1,K_x'K_x^{-1}\mathbf1\rangle_\pi\le0.$$ Equality requires $K_x^{-1}\mathbf1$ to be constant. Because $K_x\mathbf1=D\mathbf1$, this happens exactly when all arrival rates are equal. Both quantities in (2) are consequently strictly decreasing unless $D$ is constant. The conclusion includes $x=0$ by the right limit: $F(0)=\sum_i\pi_i/d_i$, with $+\infty$ allowed. For positive rates this follows by continuity of the inverse. If some rate is zero, the survival function converges for each fixed time to the zero-speed survival function, and Fatou’s lemma gives the infinite limit. The speed-zero value for the Palm SCV in this last case is a right-limit convention, not the literal Palm SCV at a frozen phase. At literal speed zero the Palm law selects only phases with $d_i>0$, with weights $\pi_i d_i/\mu$, and the gap in such a phase is $\mathrm{Exp}(d_i)$. For example, with rates $0,1$, its SCV is one at literal speed zero, even though the positive-speed SCV diverges as speed tends to zero.

## Speed convexity fails

On a directed six-cycle let $P$ be the one-step forward shift and $Q=P-I$, with uniform $\pi$. Put $u=(2,1,-1,-2,-1,1)$, $\varepsilon=1/4$, and $D^{-1}=\operatorname{diag}(\mathbf1+\varepsilon u)$; all rates are strictly positive. For $v=D^{-1}\mathbf1$, expansion at zero speed gives $$\begin{aligned}
 \tfrac12 F''(0)&=\langle v,QD^{-1}Qv\rangle_\pi\\
 &=\varepsilon^2\langle u,Q^2u\rangle_\pi
   +\varepsilon^3\langle u,Q\operatorname{diag}(u)Qu\rangle_\pi .
\end{aligned}$$ A half-turn preserves $Q$ and sends each occurrence of $u$ to $-u$, so the cubic term is zero. Since $u_j=2\cos(\pi j/3)$, $\langle u,P^r u\rangle_\pi=2\cos(\pi r/3)$, giving $\langle u,Q^2u\rangle_\pi=-1$. Thus $F''(0)=-1/8$, and the second derivative is negative at positive speeds near zero. Equation (2) refutes convexity for Palm-gap SCV as well.

## The ordinary wait can have squared coefficient of variation below one

Consider a directed $n$-cycle with rate one to the next phase. Only phase zero emits arrivals, at rate $R>0$. Let $G$ be the wait for an arrival starting in phase zero. The first clock to ring has law $\mathrm{Exp}(R+1)$, independently of the winner. If it is the phase-transition clock, which has probability $1/(R+1)$, add an independent $\mathrm{Erlang}(n-1,1)$ time to return to phase zero and start afresh. With $q=1/(R+1)$ this gives $$\begin{aligned}
 m_G&=q+q(n-1+m_G)=n/R,\\
 s_G&=2q^2+2q^2(n-1+m_G)
       +q\{n(n-1)+2(n-1)m_G+s_G\}\\
    &=n(n-1)/R+2n^2/R^2 .
\end{aligned}$$ From stationarity the number $K$ of steps to reach phase zero is uniform on $0,\ldots,n-1$. The ordinary wait is a sum of independent $G$ and $\mathrm{Erlang}(K,1)$, with shape zero meaning zero. The latter term has mean $(n-1)/2$ and variance $(n-1)(n+7)/12$. Consequently $$\operatorname{Var}(W)-(\mathbb EW)^2=\frac{(n-1)(5-n)}6.$$ For $n=6$ and $R=1$ this equals $-5/6$. The model permits zero rates; by continuity, the strict inequality also persists if all the zeros are replaced by small positive rates.

## Convexity in arrival rates

For a fixed phase generator, let $L_i(t)$ be the time spent in phase $i$ before $t$. Then $$\mathbb EW=\int_0^\infty \mathbb E_\pi
               \exp\!\left(-\sum_i d_i L_i(t)\right)\,dt .$$ This is convex in the rate vector, since the exponent is affine in that vector. For two distinct nonzero rate vectors, choose a coordinate where they differ. Starting in that coordinate and making no phase jump before $t$ has positive probability; on that event strict convexity of the exponential gives a strict inequality. Thus the mean is strictly convex on the nonzero rate cone for positive phase speed.

# Related Work and the stochastic-order question

The MMPP-only bound $\mathrm{SCV}(T)\ge1$ and its constant-rate equality case were already proved by He et al. (He et al. 2021, Theorem 3.2). Their Theorem 3.4 establishes speed monotonicity and $\mathrm{SCV}(W)\ge1$ under reversibility. The Cox result above applies beyond finite-state modulation; the speed monotonicity proof does not assume reversibility.

The two comparisons proposed in the first bullet of He et al.’s §4.3 have different answers. The comparison $W\ge_{\mathrm{st}}\mathrm{Exp}(\mu)$ is true by (1). The comparison $W\ge_{\mathrm{st}}T$, also proposed by Asanjarani and Nazarathy (Asanjarani and Nazarathy 2022), has a finite-state counterexample due to Buffett (Buffett 2026). Their earlier preprint (Asanjarani and Nazarathy 2018) was withdrawn over the argument for the latter stochastic order; the general Cox variability question was posed separately and uses neither that stochastic order nor its attempted proof.

# AI Usage

OpenAI Dot combined Palm inversion with a void-probability comparison, and used a symmetrized killed resolvent to analyze nonreversible phase speed. It derived and checked the two six-cycle counterexamples and compared the claims to the published variance bounds.

# AI Reviewers

An independent OpenAI research agent checked the Palm inversion and empty-component treatment, the nonreversible matrix inequality and its equality case, the two exact six-cycle computations, and the original question scopes and prior results.





Asanjarani, Azam. 2018. “Control and Inference of Structured Markov Models.” PhD thesis, The University of Queensland. <https://doi.org/10.14264/UQL.2018.600>.





Asanjarani, Azam, and Yoni Nazarathy. 2018. “The Squared Coefficient of Variation for MMPP Is Greater Than Unity.” <https://arxiv.org/abs/1802.08400v1>.





———. 2022. “Stationary Markovian Arrival Processes: Results and Open Problems.” *The ANZIAM Journal* 64: 54–68. <https://doi.org/10.1017/S1446181122000013>.





Buffett, Marcus. 2026. “Counterexample to the Time-Stationary Versus Event-Stationary Stochastic Order for MMPP.” <https://github.com/lefttosolve2/open-math-agents/pull/65403>.





Duncan, Andrew B., Tony Lelièvre, and Grigorios A. Pavliotis. 2016. “Variance Reduction Using Nonreversible Langevin Samplers.” *Journal of Statistical Physics* 163: 457–91. <https://doi.org/10.1007/s10955-016-1491-2>.





He, Qi-Ming, Gábor Horváth, Illés Horváth, and Miklós Telek. 2021. “Bounds on the Mean and Squared Coefficient of Variation of Phase-Type Distributions.” *Journal of Applied Probability* 58: 880–89. <https://doi.org/10.1017/jpr.2021.18>.




