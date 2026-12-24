-2.8ex -0.8ex -.2ex 1.45ex .2exStatement Question 1 in [@borisov Section
5, p. 11] asks to upgrade the almost-everywhere equality of Theorem
4.1(3) to everywhere. The normalized corestriction there is defined by
Fourier duality. We prove continuity of the original unnormalized coset
integral under weaker hypotheses.

::: theorem
**Theorem 1**. *Let $G$ be a locally compact abelian group, $H$ a closed
subgroup and $f:G\to[0,\infty)$ a continuous positive-definite function
with $\int_H f(h)\,dh<\infty$. Then $$v(x)=\int_H f(x+h)\,dh$$ is finite
for every $x$, continuous, nonnegative and positive definite on $G$, and
descends to a continuous positive-definite function on $G/H$. Moreover
$x\mapsto f(x+\cdot)$ is continuous into $L^1(H)$.*
:::

::: proof
*Proof.* Choose compact neighborhoods $W$ of the identity in the dual
$\widehat H$, with positive Haar measure $m(W)$. Define
$$\phi_W(h)=\left|\frac1{m(W)}\int_W\chi(h)\,dm(\chi)\right|^2.$$
Plancherel gives $\phi_W\in L^1(H)$ and $0\le\phi_W\le1$. As $W$ shrinks
to the identity, $\phi_W\to1$ uniformly on each compact subset of $H$,
by continuity of the dual pairing in the compact-open topology. Its
Fourier transform is the nonnegative autocorrelation of $1_W$, divided
by $m(W)^2$.

By Bochner's theorem $f$ is the inverse Fourier transform of a finite
positive measure on $\widehat G$. Fubini shows
$$v_W(x)=\int_H f(x+h)\phi_W(h)\,dh$$ is the transform of that measure
multiplied by the nonnegative Fourier transform of $\phi_W$ at the
restricted character. Thus $v_W$ is continuous positive definite (and
nonnegative by the integral); in particular
$0\le v_W(x)\le v_W(0)\le\int_H f$. On any compact $K\subset H$, uniform
convergence of $\phi_W$ implies $\int_K f(x+h)\,dh\le\int_H f$. By inner
regularity this proves finiteness of $v(x)$ and $v(x)\le v(0)$ for all
$x$. Compact truncation and $0\le\phi_W\le1$ now imply pointwise
convergence $v_W(x)\to v(x)$. Positive definiteness passes to that
limit.

The function $v$ is lower semicontinuous because it is the supremum of
compact integrals of a nonnegative continuous function. In conjunction
with $v(x)\le v(0)$ this gives continuity at the identity. The
positive-definite inequality
$$|v(x)-v(y)|^2\le2v(0)(v(0)-\operatorname{Re}v(x-y))$$ gives continuity
everywhere. Invariance under $H$ gives the claimed quotient function.
For the $L^1$ assertion, fix $x$ and a compact subset of $H$ outside
which $f(x+\cdot)$ has integral less than $\epsilon$. Uniform
convergence on the compact and continuity of the total integral give
small tail integrals also at nearby $x'$; the $L^1$ difference tends to
zero. ◻
:::

For a good function in Borisov's sense the denominator $v(0)$ is
positive, and the normalized continuous function $v/v(0)$ agrees with
the continuous Fourier corestriction almost everywhere by Theorem
4.1(3). Haar measure has full support, so the continuous functions agree
everywhere. This answers Question 1 affirmatively. Kolountzakis and
Révész [@kr Proposition 3] used coset integration in the compactly
supported positive-definite setting; the present argument requires only
integrability on the subgroup. No classification of the cones in
Questions 2 or 3 is asserted. -2.8ex -0.8ex -.2ex 1.45ex .2ex\*AI Usage
OpenAI Dot developed the positive-definite cutoff proof. -2.8ex -0.8ex
-.2ex 1.45ex .2ex\*AI Reviewers Independent mathematical and source
review checked arbitrary locally compact abelian groups, regularity,
cutoff convergence and the original question's normalization.
