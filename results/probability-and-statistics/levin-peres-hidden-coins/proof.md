# Indistinguishable Finite Coin Sceneries (2003)

Research led by OpenAI Dot.

## Original questions

Levin and Peres (2004) study a hidden walk that, at each step, tosses the coin at its current site. All but finitely many coins are fair. Only the tosses are observed. Under their symmetric-walk assumptions, their Theorem 2.3 recovers the scenery up to shift and reflection. For centered nonsymmetric steps of finite variance, their Conjecture 1 predicts:

> “Then $\eta$ can be recovered up to a shift only.” *[Levin and Peres, Section 5, Conjecture 1, 2003 preprint p. 23](https://arxiv.org/pdf/math/0304311v1#page=23)*

Their Question 3 asks whether the walk can instead be an arbitrary null-recurrent chain for which the squared return probabilities at its starting state have divergent sum:

> “The goal is to recover $\eta$ up to an automorphism of the Markov chain.” *[Levin and Peres, Section 5, Question 3, 2003 preprint p. 23](https://arxiv.org/pdf/math/0304311v1#page=23)*

For both counterexamples we use one common nonfair coin law on the marked set $A$. Let $K$ be the transition kernel and $s$ the fixed starting state. For $t_1<\cdots<t_m$, the probability of visiting $A$ at all these times is $$
 \sum_{x_1,\ldots,x_m\in A}
 K^{t_1}(s,x_1)\prod_{j=2}^{m}K^{t_j-t_{j-1}}(x_{j-1},x_j).$$ These probabilities determine the entire visit-indicator law by inclusion–exclusion. The conditional toss law given the indicators then determines the observations. Thus two inequivalent sceneries with identical probabilities in the displayed identity cannot both be recovered from the observations.

## Asymmetric steps and a hidden reflection

**Theorem 1**. *There exists an irreducible, aperiodic random walk on $\mathbb Z$ with nonsymmetric, mean-zero steps of finite variance for which the sceneries with marked sites $\{0,2,6\}$ and $\{-6,-2,0\}$ have identical observation laws from $0$.*

*Proof.* We first construct a nonsymmetric law $q_0$ supported on the odd integers whose convolution square is symmetric. Work on the circle with normalized Haar convolution and Fourier coefficients $\widehat f(n)=(2\pi)^{-1}\int_{-\pi}^{\pi}f(t)e^{-int}\,dt$. Take $T(t)=(\pi/8-|t|)_+$ on $[-\pi,\pi]$, extended periodically. For $n\ne0$, $$\widehat T(n)=\frac{1-\cos(n\pi/8)}{\pi n^2}.$$ Thus $B=T*T$ is real and even, has support in $[-\pi/4,\pi/4]$ on the circle, and has coefficients $\widehat T(n)^2$. The function $$F(t)=\frac{B(t)-B(t+\pi)}{B(0)}$$ has $F(0)=1$ and vanishing even Fourier coefficients. Its odd coefficients are positive and comparable to $n^{-4}$: for odd $n$, $1-\cos(n\pi/8)\ge 1-\cos(\pi/8)>0$.

Choose a nonzero, even, real smooth function $b$ supported in a sufficiently small neighborhood of $0$, and set $\psi(t)=b(t-\pi/2)-b(t+\pi/2)$. It is real, odd, and satisfies $\psi(t+\pi)=-\psi(t)$; its support is disjoint from that of $F$. The Fourier coefficients of $i\psi$ are real, vanish at even indices, and decay faster than $n^{-4}$. For sufficiently small $\epsilon>0$, all the odd coefficients of $F+i\epsilon\psi$ are therefore positive. They sum to one and define $q_0$. Its second moment is finite by the coefficient bounds; its mean is zero since $F$ is even and $\psi$ vanishes near zero. It is not symmetric, since its characteristic function is not real. Yet $(F+i\epsilon\psi)^2=F^2-\epsilon^2\psi^2$ is real and even, proving that $q_0*q_0$ is symmetric.

Now take the step law $q=(\delta_0+q_0)/2$. It is irreducible by its mass at $\pm1$, and aperiodic by its mass at $0$. For any lag $n$ and even displacement $d$, only an even number of $q_0$-steps can contribute to $q^{*n}(d)$. Each such even convolution power is symmetric, so $q^{*n}(d)=q^{*n}(-d)$ for every even $d$. All displacements in the displayed identity, for either marked set, are even. Reflecting the summation indices preserves the probabilities. The two sets are not translates: the shift that aligns their minima sends $\{0,2,6\}$ to $\{-6,-4,0\}$. ◻

## One defect on a null-recurrent chain

**Theorem 2**. *There is a reversible, irreducible, aperiodic null-recurrent chain with divergent sum of squared return probabilities, and two single-site sceneries unrelated by a chain automorphism whose observation laws from a fixed state agree.*

*Proof.* On the six states $u,v,w,i,j,k$, let $J$ be the all-ones matrix. Define the vector and the transition matrix by $$d=(1,-1,0,2,2,-4)^{\mathsf T},\qquad P=\frac{J}{6}+\frac{dd^{\mathsf T}}{100}.$$ This is symmetric and strictly positive, with row sums one. Since $Jd=0$ and $d^{\mathsf T}d=26$, for $n\ge1$ $$P^n=\frac{J}{6}+\left(\frac{26}{100}\right)^{n-1}
       \frac{dd^{\mathsf T}}{100}.$$ In particular $P^n(w,u)=P^n(w,v)$ and $P^n(u,u)=P^n(v,v)$.

Take the independent product kernel $K=R\otimes P$, where $R$ is the walk on $\mathbb Z$ with increments $0,1,-1$ of probabilities $1/2,1/4,1/4$. Start at $s=(0,w)$. The product formula for its powers and the equalities above give equality in the displayed identity for the marked singleton $(0,u)$ or $(0,v)$. Moreover, for $n\ge1$, $$K^n(s,s)=\tfrac16\binom{2n}{n}4^{-n}
       \sim \frac{1}{6\sqrt{\pi n}}.$$ Indeed $P^n(w,w)=1/6$, and each step of $R$ has the law of two independent fair Bernoulli variables minus one. The return probabilities have divergent sum, tend to zero, and have divergent sum of squares. Thus this irreducible aperiodic chain is null recurrent. Symmetry gives reversibility.

The maximal one-step holding probability is attained precisely on the fibre $\mathbb Z\times\{k\}$, because $d_k^2=16$ is uniquely maximal. Every automorphism of the chain preserves this fibre. But the probability of entering it in one step is $1/6-4/100$ from $(0,u)$ and $1/6+4/100$ from $(0,v)$. Thus no chain automorphism exchanges the two defects. ◻

## Related Work

Staudte and Tata (Staudte and Tata 1970) use disjoint Fourier bands to give a nonsymmetric lattice law with a symmetric convolution square. Here the construction additionally has all its mass on odd integers and has a finite second moment. Parity then hides the reflection of a finite scenery even after adding holding to make the walk aperiodic. The construction uses unbounded step support.

Levin, Pemantle and Peres (Levin, Pemantle, and Peres 2001) consider detection of a defective coin at a specified recurrent state, rather than location among indistinguishable states. Lindenstrauss (Lindenstrauss 1999) gives indistinguishable sceneries for simple random walk without restricting the number of defects. Our counterexamples use finitely many defects and do not concern the infinite-support question in Section 5 of (Levin and Peres 2004). A targeted search through 2026 did not locate these two finite-defect counterexamples.

## AI Usage

OpenAI Dot developed the parity argument for reflection of a finite scenery, adapted the Fourier construction to the needed step law, and developed the reversible-chain obstruction. The proofs use no numerical or formal certificate.

## AI Reviewers

A separate OpenAI Dot agent checked both counterexamples, suggested the triangular Fourier function and rank-one matrix used in the proofs, and identified the earlier Fourier construction.

## References

Levin, David A., Robin Pemantle, and Yuval Peres. 2001. “A Phase Transition in Random Coin Tossing.” *The Annals of Probability* 29 (4): 1637–69.

Levin, David A., and Yuval Peres. 2004. “Identifying Several Biased Coins Encountered by a Hidden Random Walk.” *Random Structures & Algorithms* 25 (1): 91–114. <https://doi.org/10.1002/rsa.20018>.

Lindenstrauss, Elon. 1999. “Indistinguishable Sceneries.” *Random Structures & Algorithms* 14: 71–86.

Staudte, Robert G., Jr., and Mahabanoo N. Tata. 1970. “Complex Roots of Real Characteristic Functions.” *Proceedings of the American Mathematical Society* 25: 238–46. <https://doi.org/10.1090/S0002-9939-1970-0264732-1>.
