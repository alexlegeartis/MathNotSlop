# No Markov Realization on a Diamond of Times (2016)

Research led by OpenAI Dot.

## Original questions

Juillet (2016, sec. 4.4) considered real probability laws $(\mu_t)_{t\in T}$ on a partially ordered time set $T$. For a family increasing in stochastic order, he asked for a Markov realization with increasing paths, the first question below. For a family increasing in diatomic convex order he asked for a Markov martingale, the second.

> “Does it exist an associated process $(X_t)_{t\in T}$ that is Markovian?”  
> “does it exist an associated Markovian martingale?” *[Juillet (2016), Section 4.4, first and third bullets, preprint p. 18](https://juillet.perso.math.cnrs.fr/papers/pcoc_2d.pdf#page=18)*

For stochastic order, an associated process is increasing in the sense of Proposition 2 of (Juillet 2016): $X_s\le X_t$ almost surely when $s\le t$. We need only the following consequence of the Markov property: for $r\le s\le t$, the conditional law of $X_t$ given $(X_r,X_s)$ depends only on $X_s$.

## Stochastic order

**Theorem 1**. *There is a family of real laws increasing in stochastic order on a diamond that has an increasing realization but no increasing Markov realization.*

*Proof.* Let $o=(0,0)$, $a=(1,0)$, $b=(0,1)$, and $z=(1,1)$, ordered coordinatewise. Take $$\mu_o=\tfrac12(\delta_0+\delta_1),\qquad
 \mu_a=\delta_{3/2},\qquad
 \mu_b=\tfrac12(\delta_0+\delta_3),\qquad
 \mu_z=\tfrac12(\delta_2+\delta_3).$$ On each comparable pair the lower and upper support values increase, using $3/2$ twice at $a$. Choosing the lower or upper value by one common fair coin realizes increasing paths.

In any increasing realization, $X_b=0$ implies $X_o=0$. The events have equal probability, so they coincide up to null sets. Likewise $X_b=3$ and $X_z=3$ coincide. Hence $X_z=X_o+2$ almost surely. But Markovianity along $o\le a\le z$ would make $X_o$ and $X_z$ independent, since $X_a$ is constant. This is impossible. ◻

## Diatomic convex order

For a centered law $\mu$ on the line, its canonical diatomic decomposition peels off centered two-point laws, from the inner support toward the outside. Juillet’s diatomic convex order compares the associated support intervals by inclusion at each cumulative mass $q$ (Juillet 2016, sec. 4.1 and 4.1.1).

**Theorem 2**. *There is a family of real laws increasing in diatomic convex order on a diamond that has a martingale realization but no Markov martingale realization.*

*Proof.* For $x\ge0$, let $$\theta_x=\frac{x}{1+x}\delta_{-1}+\frac1{1+x}\delta_x.$$ Use the same diamond and put $$\mu_o=\tfrac12(\theta_0+\theta_1),\qquad
 \mu_a=\theta_1,\qquad
 \mu_b=\tfrac12(\theta_0+\theta_4),\qquad
 \mu_z=\tfrac12(\theta_1+\theta_4).$$ For $0\le x\le y$, the canonical intervals of $\tfrac12(\theta_x+\theta_y)$ are those of $\theta_x$ for $0<q\le1/2$, and those of $\theta_y$ for $1/2<q\le1$. Indeed the centered submeasure in Juillet’s equation (3) uses the lower nonnegative atom first and the uniquely determined mass at $-1$ needed to center it. For $x=0$, the first interval is $[0,0]$ rather than $[-1,0]$. Thus both intervals are nested along every comparable pair. Juillet’s Theorem 4 gives a martingale realization.

Suppose $X$ is a Markov martingale with these marginals. Write $\mathcal F_i=\sigma(X_r:r\le i)$, set $h(x)=1+x$, and change probability by $dQ=h(X_z)\,dP$. The density has expectation one, and $\mathbb E_P[h(X_z)\mid\mathcal F_i]=h(X_i)$. In particular $X_i=-1$ has zero probability under $Q$. Put $Z_i=1/h(X_i)$ on $X_i>-1$, and set $Z_i=0$ on the $Q$-null event $X_i=-1$. For $i\le j\le z$, Bayes’ formula gives, $Q$-almost surely, $$
 \mathbb E_Q[Z_j\mid\mathcal F_i]
  =\frac{\mathbb E_P[h(X_j)Z_j\mid\mathcal F_i]}{h(X_i)}
  =\frac{P(X_j>-1\mid\mathcal F_i)}{h(X_i)}
  \le Z_i.$$ The first equality uses the martingale identity for $h(X)$ at time $j$. Under $Q$ a $\theta_x$ component of the law of $X_i$ becomes a point mass at $1/(1+x)$ for $Z_i$. In particular, $$\begin{array}{c|c|c|c|c}
  i & o & a & b & z\\ \hline
  \text{values of } Z_i
    & \{1/2,1\} & 1/2 & \{1/5,1\} & \{1/5,1/2\}
 \end{array}$$ with equal weights wherever there are two values. By the displayed identity, $Z_b=1/5$ forces $Z_z=1/5$, since that is the minimum of $Z_z$. Equal probabilities make these two events coincide. Hence $Z_b$ is a function of $Z_z$.

Markovianity at $a$ makes the conditional law of $X_z$ given $\mathcal F_a$ depend only on $X_a$; under $Q$ that same kernel is multiplied by $h(X_z)$ and divided by $h(X_a)$. Thus under $Q$ the conditional law still depends only on $X_a$, which is constant under $Q$. It follows that $Z_z$ and therefore $Z_b$ are independent of $Z_o$. This gives $\mathbb E_Q[Z_b\mid Z_o]=3/5$, contradicting the displayed identity on $Z_o=1/2$. ◻

## Continuous families of marginals

The obstruction persists for Lipschitz families indexed by $[0,1]^2$. For Theorem 1, take the two equally weighted atoms to be $$L(s,t)=s(3/2+t/2),\qquad
 U(s,t)=1+s/2+2t-st/2.$$ These are the bilinear interpolants of the two ordered support values. They are coordinatewise increasing, and coupling lower to lower and upper to upper gives Lipschitz continuity in $W_\infty$.

For Theorem 2, use $\mu_{s,t}=\tfrac12(\theta_s+\theta_{1+3t})$. Both upper interval endpoints are coordinatewise increasing. The bound $W_1(\theta_x,\theta_y)\le 2|x-y|$ follows by coupling their common negative mass and moving the remaining mass from $x$, for $0\le x\le y$. In both constructions the four marginal laws at the corners are unchanged, so the same contradictions apply.

## Related Work

Juillet’s Proposition 3 and Theorem 5 (Juillet 2016) determine when the canonical quantile processes are Markov. The examples here rule out *every* associated Markov realization. Brückerhoff, Huesmann and Juillet (Brückerhoff, Huesmann, and Juillet 2022, sec. 9.2) describe the diatomic construction in terms of shadows, with no assertion of a Markov realization on a partially ordered set.

For totally ordered real time, Boubel and Juillet’s Theorem A(b) (Boubel and Juillet 2022) gives increasing Markov realizations. Their Theorem B concerns approximation by compositions along finite sets of real times, related to Juillet’s middle bullet. Their Section 5.5.3 instead asks about a partial order on the *state space*, keeping time totally ordered. Neither of these is the obstruction here. The higher-dimensional Kellerer problem (Pammer, Robinson, and Schachermayer 2025) concerns vector-valued martingales in ordinary time. A targeted search through 2026 did not locate these two partially ordered time counterexamples.

## AI Usage

OpenAI Dot constructed the incompatible monotone couplings, derived the terminal change of law and reciprocal-supermartingale argument, and extended both examples to continuous marginal families. The proofs use no numerical or formal certificate.

## AI Reviewers

A separate OpenAI Dot agent checked both counterexamples, including the diatomic intervals, the conditional expectations under the change of law, and the continuous extensions.

## References

Boubel, Charles, and Nicolas Juillet. 2022. “The Markov-Quantile Process Attached to a Family of Marginals.” *Journal de l’École Polytechnique — Mathématiques* 9: 1–62. <https://doi.org/10.5802/jep.177>.

Brückerhoff, Martin, Martin Huesmann, and Nicolas Juillet. 2022. “Shadow Martingales: A Stochastic Mass Transport Approach to the Peacock Problem.” *Electronic Journal of Probability* 27 (127): 1–62. <https://doi.org/10.1214/22-EJP846>.

Juillet, Nicolas. 2016. “Peacocks Parametrised by a Partially Ordered Set.” In *Séminaire de Probabilités XLVIII*, 2168:13–32. Lecture Notes in Mathematics. Springer. <https://doi.org/10.1007/978-3-319-44465-9_2>.

Pammer, Gudmund, Benjamin A. Robinson, and Walter Schachermayer. 2025. “A Regularized Kellerer Theorem in Arbitrary Dimension.” *Annals of Applied Probability* 35 (2): 749–78. <https://arxiv.org/abs/2210.13847>.
