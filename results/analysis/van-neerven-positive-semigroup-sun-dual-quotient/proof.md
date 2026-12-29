# A positive semigroup with a one-dimensional sun-dual quotient (1992)

**Abstract.** Van Neerven asked whether the dual of a Banach lattice, modulo the subspace on which the adjoint of a positive strongly continuous semigroup is strongly continuous, must be either zero or nonseparable. We give a counterexample on the space of convergent sequences using the classical pure death process with entrance at infinity. Its sun-dual consists exactly of the measures assigning zero mass to infinity, so the quotient has dimension one. The semigroup is positive, contractive and preserves constants.

## The question

Let $E$ be a Banach lattice and $T=(T(t))_{t\ge0}$ a positive strongly continuous semigroup of bounded linear operators on $E$. Following van Neerven ([van Neerven (1992)](https://ir.cwi.nl/pub/29008/Thesis_J_van_Neerven.pdf), Section 1.3, p. 11), its sun-dual is the closed subspace
$$
E^\odot=\{\mu\in E^*: \lim_{t\downarrow0}\|T(t)^*\mu-\mu\|=0\}.
$$
It is the space of strong continuity of the adjoint at time zero. In his dissertation, van Neerven asks:

> Is $E^*/E^\odot$ always either zero or nonseparable?

This is Open Problem (3), ([van Neerven (1992)](https://ir.cwi.nl/pub/29008/Thesis_J_van_Neerven.pdf), p. 119), [PDF p. 126](https://ir.cwi.nl/pub/29008/Thesis_J_van_Neerven.pdf#page=126). The first five problems in this section concern positive semigroups on Banach lattices. The author notes the lack of a positive counterexample to the proposed dichotomy.

**Theorem.**
Let $K=\mathbb N\cup\{\infty\}$ be the one-point compactification of the positive integers. There exists a positive, constant-preserving, strongly continuous contraction semigroup on $E=C(K)$ such that, under the canonical isometric identification $E^*=\ell^1(K)$,
$$
 E^\odot=\ell^1(\mathbb N),\qquad E^*/E^\odot\cong\mathbb R.
$$
Here $\ell^1(\mathbb N)$ denotes the measures assigning zero mass to $\infty$. Over the complex scalars the same construction gives quotient $\mathbb C$.


## An entrance process on a compact countable space

The probabilistic ingredient is the block-counting pure death process in Kingman's coalescent ([Kingman (1982)](https://doi.org/10.1016/0304-4149(82)90011-4), pp. 239, 244–246). We use it on the compact state space $K$.

At each finite state $n\ge2$ take the jump rate $\lambda_n=n(n-1)/2$ to $n-1$; state $1$ is absorbing. Let the random variables $H_n$, $n\ge2$, be mutually independent exponential holding times of means $1/\lambda_n$. Since
$$
 \sum_{n=2}^\infty \mathbb E H_n=\sum_{n=2}^\infty\frac{2}{n(n-1)}=2,
$$
the sum of the $H_n$ is finite almost surely, and each $H_n$ is strictly positive almost surely.

Starting at a finite state $m$, let $X_m(t)$ visit the states $m,m-1,\ldots,1$ successively, spending time $H_n$ at state $n\ge2$ and remaining at $1$ thereafter. Its arrival time at $k\le m$ is
$$
 A_{m,k}=\sum_{j=k+1}^{m}H_j.
$$
In particular $A_{m,m}=0$. For the entrance from infinity define
$$
 A_{\infty,k}=\sum_{j=k+1}^{\infty}H_j.
$$
These times decrease strictly to zero as $k$ increases. Set $X_\infty(0)=\infty$. For $t>0$, let $X_\infty(t)=k\ge2$ when $A_{\infty,k}\le t<A_{\infty,k-1}$, and let $X_\infty(t)=1$ when $t\ge A_{\infty,1}$. Thus the state is finite at every positive time, with right-continuous paths; at time zero, right continuity holds in the compactification topology. All random variables used here are defined by measurable comparisons with the arrival times.

For $f\in C(K)$ set
$$
 (T(t)f)(x)=\mathbb E[f(X_x(t))],\qquad x\in K.
$$
These operators are positive, contractive and preserve constants. We check the continuity and semigroup properties directly.

**Continuity in the initial state.**
For a finite $m$ put $d_m=A_{\infty,m}$. The arrival times show, on the same probability space, that
$$
 X_m(t)=X_\infty(t+d_m),\qquad t\ge0.
$$
Since $d_m\to0$ almost surely, right continuity gives $X_m(t)\to X_\infty(t)$ for each fixed $t>0$. Bounded convergence then gives
$T(t)f(m)\to T(t)f(\infty)$. The finite states are isolated; hence $T(t)f$ is continuous on $K$. At $t=0$ this follows from $T(0)=I$.

**The semigroup law.**
From a finite initial state the process is a finite-state Markov chain: memorylessness of a holding time and independence of the subsequent holding times imply its Markov property. In particular
$$
 T(s+t)f(m)=\bigl(T(s)T(t)f\bigr)(m)
 \quad(m\in\mathbb N;\ s,t\ge0).
$$
Both sides are continuous on $K$, and $\mathbb N$ is dense in $K$. The equality therefore holds also at $\infty$.

**Strong continuity.**
Given $f\in C(K)$ and $\varepsilon>0$, choose $N\ge2$ such that $|f(n)-f(\infty)|<\varepsilon$ when $n>N$. For a starting state $m>N$ or $m=\infty$, the process remains in this tail until it reaches $N$. Reaching $N$ by time $t$ requires $H_{N+1}\le t$. On the complementary event, the value of $f$ changes from its initial value by at most $2\varepsilon$. It follows that
$$
 |T(t)f(m)-f(m)|
 \le 2\varepsilon+2\|f\|_\infty(1-e^{-\lambda_{N+1}t})
 \qquad(m>N\text{ or }m=\infty).
$$
For $2\le m\le N$ the first jump occurs by time $t$ with probability $1-e^{-\lambda_m t}$, while $1$ never moves. Accordingly, the supremum of $|T(t)f(m)-f(m)|$ over $1\le m\le N$ tends to zero as $t\downarrow0$. Letting first $t\downarrow0$, and then $\varepsilon\downarrow0$, yields
$$
 \|T(t)f-f\|_\infty\longrightarrow0.
$$
The contraction and semigroup properties extend strong continuity to every $t\ge0$. Thus $T$ is a positive strongly continuous contraction semigroup on $C(K)$.

## The sun-dual

The Riesz representation theorem identifies $C(K)^*$ with the finite regular Borel measures on $K$, equipped with total variation norm. As $K$ is countable, each such measure has a unique representation
$$
 \mu=a_\infty\delta_\infty+\sum_{n=1}^{\infty}a_n\delta_n,
 \qquad
 \|\mu\|=|a_\infty|+\sum_{n=1}^\infty |a_n|.
$$
Here $\delta_x$ is the unit point mass at $x$.

By the definition of $T(t)$, $T(t)^*\delta_x$ is the distribution of $X_x(t)$. For $n\ge2$ the probability of remaining at $n$ until time $t$ is $e^{-\lambda_n t}$, so
$$
 \|T(t)^*\delta_n-\delta_n\|=2(1-e^{-\lambda_n t})\longrightarrow0.
$$
For $n=1$ the difference is zero. Every finitely supported measure on $\mathbb N$ consequently belongs to $E^\odot$. The space $E^\odot$ is norm-closed: for $\mu_j\to\mu$ with $\mu_j\in E^\odot$,
$$
 \|T(t)^*\mu-\mu\|
 \le 2\|\mu-\mu_j\|+\|T(t)^*\mu_j-\mu_j\|.
$$
Finite support is dense in $\ell^1(\mathbb N)$, whence $\ell^1(\mathbb N)\subset E^\odot$.

Conversely, no finite initial state can reach $\infty$, and the entrance process $X_\infty(t)$ is finite for every $t>0$ almost surely. Therefore $T(t)^*\mu$ has zero mass at $\infty$ for every finite signed or complex measure $\mu$ and every $t>0$. In the above representation, if $a_\infty\ne0$, then
$$
 \|T(t)^*\mu-\mu\|\ \ge\ |a_\infty|>0
 \qquad(t>0).
$$
This excludes $\mu$ from $E^\odot$. Hence $E^\odot=\ell^1(\mathbb N)$, and the continuous functional $\mu\mapsto\mu(\{\infty\})$ identifies the quotient isometrically with the scalar field. This proves the theorem and gives a negative answer to Open Problem (3).

## Related results and scope

The pure death process is classical; the conclusion here is the identification of its Feller semigroup's sun-dual, not a new stochastic process. Van Neerven's 1993 dichotomy theorem and survey ([van Neerven (1993)](https://doi.org/10.1090/S0002-9939-1993-1203994-6); [van Neerven (1993, survey)](https://ir.cwi.nl/pub/18228/18228B.pdf)) distinguish strong continuity at zero from strong continuity at positive times. Our example is consistent with those results: $T(t)^*E^*\subset E^\odot$ for every $t>0$. For any $\mu\in E^*$ and $t_0>0$, the orbit near $t_0$ is the strongly continuous orbit obtained from $T(t_0/2)^*\mu\in E^\odot$. The induced quotient operators vanish at all positive times, even though the quotient itself is nonzero.

The Banach lattice $C(K)$ is the space $c$ of convergent sequences, not $c_0$. It is not $\sigma$-Dedekind complete: the indicators of successively larger finite subsets of the even integers form an increasing order-bounded sequence with no supremum in $c$. Thus ([van Neerven–de Pagter (1994)](https://www.numdam.org/article/CM_1994__90_1_99_0.pdf), Corollary 2.2) does not imply that the adjoint is strongly continuous at zero here. Theorems in the same paper about groups or lattice homomorphisms are also consistent with this example. In the general study of continuity in total variation of Markov semigroups, see ([Hille–Worm (2009)](https://doi.org/10.1007/s00233-009-9176-7)) and ([Worm (2010)](https://math.leidenuniv.nl/scripties/WormThesis.pdf), Chapter 4, Theorem 4.4.10). Those results characterize strong-continuity subspaces in a broader setting. The present note addresses the exact quotient dichotomy on a Banach lattice.

The original dissertation is directly available. The corresponding 1992 monograph ([van Neerven (1992, monograph)](https://doi.org/10.1007/BFb0085008)) has different pagination, and its complete chapter on positive semigroups was not accessible for comparison. No absolute priority claim is made.

## AI Usage
OpenAI Dot developed the application of the entrance process and the proof.

## AI Reviewers
A separate OpenAI Dot researcher independently verified the mathematical proof, exact dissertation question, and scoped prior work. No human peer review or proof-assistant verification is claimed.
