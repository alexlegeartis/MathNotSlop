# Continuous complete sufficient models without generating reverse martingales (1995)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## Abstract

The conjecture of Björk and Johansson that every transitive, sufficient and complete continuous-trajectory model possesses a sufficient generating martingale is false. A two-dimensional Gaussian model with a delayed observation coordinate does not admit such a martingale on the entire positive time axis, even though its future tail is trivial under each model law. We also construct a scalar bounded smooth observation process with a one-real-parameter complete model for which a sufficient generating martingale does not exist on any eventual time interval.

## Original question

Björk and Johansson [1] study a family $\Pi$ of probability laws of an $\mathbb R^k$-valued process $X=(X_t)_{t\ge0}$, equivalent on each finite-time observation field $\mathcal F_t=\sigma(X_s:0\le s\le t)$ for $t>0$. We use their raw natural filtration and write

$$
\mathcal F_\infty=\sigma(X_s:s\ge0),\qquad
\mathcal G_t=\sigma(X_s:s\ge t),\qquad
\mathcal T_\infty=\bigcap_{t\ge0}\mathcal G_t.
$$

Their Definitions 1.3–1.5 require the following.

- **Sufficiency:** for bounded $\mathcal F_t$-measurable $U$, the conditional expectation $E_P[U\mid X_t]$ has a common Borel version as a function of $X_t$, for all $P\in\Pi$.
- **Transitivity:** the past $\mathcal F_t$ and future $\mathcal G_t$ are conditionally independent given $X_t$ under every $P\in\Pi$.
- **Completeness:** if a Borel $g$ satisfies $E_P[g(X_t)]=0$ for every $P\in\Pi$, then $g(X_t)=0$ almost surely under every such $P$.

Definitions 3.1–3.2 specify a maximal family $\mathcal M$ of probability laws on $(\Omega,\mathcal F_\infty)$ having the same conditional past kernels $Q^{t,x}$ given $X_t=x$ as the original family and the same conditional past–future independence. Here conditional kernels are taken in common versions, including at null endpoint values. The finite-time equivalence requirement on $\Pi$ is not imposed on $\mathcal M$. Write $\mathcal E$ for the extreme points of this convex family. Proposition 3.1, citing Lauritzen [2], identifies $P\in\mathcal E$ with the triviality of $\mathcal T_\infty$ under $P\in\mathcal M$.

A sufficient generating martingale (SGM), in Definition 3.3, is a $k$-dimensional optional process $Z$ such that

1. $\sigma(Z_t)=\sigma(X_t)$ for all $t\ge0$;
2. $Z$ is an integrable reverse martingale for every $P\in\mathcal E$;
3. $\sigma(Z_\infty)=\mathcal T_\infty$ modulo $P$-null sets for every $P\in\mathcal M$.

The reverse-martingale identity is $E_P[Z_s\mid\mathcal G_t]=Z_t$ for $s<t$. Condition 1 identifies the one-time information, not merely the full observation filtrations.

In the 1995 working-paper version of [1], immediately after Proposition 3.2 ([author's manuscript p. 10](https://swopec.hhs.se/hastef/papers/hastef0079.pdf#page=10)), the authors write:

> our conjecture is that every transitive sufficient complete model where $X$ has continuous trajectories possesses an SGM.

We give two counterexamples to this conjecture. The first uses a familiar Gaussian process and fails the first two SGM conditions at positive times. The second excludes even a version of the conjecture asking for an SGM only from some sufficiently large time onward.

## A Gaussian model with delayed observations

**Theorem 1.** There is a two-dimensional continuous, transitive, sufficient and complete model whose laws are equivalent on each finite-time observation field, and whose future tail is trivial under each model law, but which has no SGM.

**Proof.** Let $\Omega$ be the space of continuous paths in $\mathbb R^2$ starting at zero, with second coordinate identically zero until time $1$, and equip it with the coordinate sigma-field. Set $a(t)=(t-1)_+$. For $(\alpha,\beta)\in\mathbb R^2$, let $P_{\alpha,\beta}$ give the coordinate process the law

$$
X_t=\bigl(\alpha t+W_t,\ \beta a(t)+B_{a(t)}\bigr),
$$

where $W$ and $B$ are independent standard Brownian motions. Put $\Pi=\{P_{\alpha,\beta}:\alpha,\beta\in\mathbb R\}$ and $P_0=P_{0,0}$.

The two independent constant-drift likelihood ratios give, on the full observation field,

$$
\left.\frac{dP_{\alpha,\beta}}{dP_0}\right|_{\mathcal F_t}
=\exp\left(\alpha X_t^{(1)}-\frac{\alpha^2t}{2}
+\beta X_t^{(2)}-\frac{\beta^2a(t)}2\right).
\tag{1}
$$

This follows from the standard Brownian drift formula, also directly by multiplying the fixed-partition Gaussian increment densities and cancelling intermediate endpoint terms. When $a(t)=0$ the second factor is one. The likelihood is positive and finite, so the finite-time laws are equivalent. Since (1) depends only on $X_t$, the conditional expectation of bounded $U\in\mathcal F_t$ given $X_t$ agrees with its version under $P_0$, proving sufficiency. Under each law the collection of future increments is independent of the past, because both Brownian time horizons are deterministic. Adding these increments to $X_t$ proves transitivity.

For completeness, at $0<t\le1$ the first coordinate is a normal location family, the second is fixed, and for $t>1$ the endpoint is a two-dimensional normal location family with positive definite diagonal covariance. To see the required completeness in either dimension $d$, let $\phi$ be the centered density, let $g$ be integrable under every translate, and suppose all its translated normal expectations vanish. The finite signed measure $g(x)\phi(x)\,dx$ has every real exponential moment in absolute value, and

$$
L(v)=\int_{\mathbb R^d}e^{v\cdot x}g(x)\phi(x)\,dx=0
\qquad(v\in\mathbb R^d).
$$

The real exponential tilts correspond to the translates because the covariance is invertible. The transform is entire in the complex variables (on compact subsets the absolute exponential bound and its derivatives are controlled by finitely many larger real exponential tilts). The identity theorem, applied in the coordinates successively, implies $L(iu)=0$ for all real $u$. Fourier uniqueness gives $g=0$ almost everywhere. At the dormant times apply this argument to $g(x,0)$ and at time zero use determinism. Thus the model is complete.

The preceding sufficiency and transitivity facts imply $P_0\in\mathcal M$. We next show $P_0\in\mathcal E$. Under $P_0$ define the time-inverted motions

$$
U_r=rW_{1/r},\qquad V_r=rB_{1/r}\quad(r>0),\qquad U_0=V_0=0.
$$

They are independent Brownian motions, by their Gaussian covariances $\min(r,s)$ and continuity at zero (the Brownian strong law $W_t/t,B_t/t\to0$). For $t>1$, time inversion gives

$$
\mathcal G_t=\sigma\bigl(U_r:0<r\le1/t,\ V_r:0<r\le1/a(t)\bigr).
$$

Both time horizons shrink to zero. Consequently $\mathcal T_\infty$ is contained in the germ at zero of the independent two-dimensional Brownian motion $(U,V)$ and is trivial by the Brownian zero–one law. The same argument applies under every $P_{\alpha,\beta}$ after subtracting the deterministic drifts. By Proposition 3.1 of [1], $P_0$ is extreme.

Suppose that an SGM $Z$ exists. Take $s=1/2$ and $t=2$. Under $P_0$ the second observation coordinate at $s$ vanishes. Hence $Z_s$ is an integrable function of $W_s$. By the reverse-martingale identity and the one-time sigma-field equality,

$$
Z_t=E_0[Z_s\mid\mathcal G_t]=E_0[Z_s\mid X_t].
$$

Since $B_{a(t)}$ is independent of $(W_s,W_t)$, the right side is a function of $W_t$ alone, up to null sets. But $\sigma(W_t)$ cannot generate $\sigma(W_t,B_{a(t)})$ even modulo null sets: the event $B_{a(t)}>0$ has probability $1/2$ and is independent of $\sigma(W_t)$. This contradicts the first SGM condition at $t>0$. ∎

This model is sufficient to refute the literal conjecture; it only obstructs the SGM across the delayed activation time. The next example has a stronger conclusion.

## A bounded smooth scalar model

**Theorem 2.** There is a one-dimensional observation process with bounded smooth trajectories and a one-real-parameter transitive, sufficient, complete model with finite-time equivalent laws, for which there is no SGM on any interval $[T,\infty)$, $T<\infty$.

**Proof.** Let $\Omega=\{0,1\}^{\mathbb N}$ with its product Borel sigma-field, and write $b_n(\omega)=\omega_n$. Choose a smooth nondecreasing function $h:\mathbb R\to[0,1]$ which is zero for $u\le0$, one for $u\ge1$, and strictly increasing on $(0,1)$. Define

$$
X_t=\sum_{n\ge1}3^{-n} b_nh(t-n+1),\qquad t\ge0.
\tag{2}
$$

Every compact time interval contains only finitely many nonzero terms. Thus the paths are smooth, including the integer transition times, and bounded by $1/2$.

For $\theta\in\mathbb R$, let $P_\theta$ be the law of independent bits with probabilities

$$
P_\theta(b_n=1)=\frac{e^{\theta 2^{n-1}}}{1+e^{\theta 2^{n-1}}},\qquad
\Pi=\{P_\theta:\theta\in\mathbb R\}.
$$

All finite prefixes have positive probability under every member.

For $t>0$ let $m=\lceil t\rceil$. In (2), the first $m-1$ coefficients are $3^{-n}$, the last nonzero coefficient is $\gamma=3^{-m}h(t-m+1)\in(0,3^{-m}]$, and all subsequent coefficients vanish. Distinct sums of the first $m-1$ ternary weights are distinct multiples of $3^{-(m-1)}$; a first differing digit dominates all subsequent weights. Adding either zero or $\gamma$ cannot produce a collision, since $\gamma<3^{-(m-1)}$. For a fixed earlier prefix the two last-bit values also differ. Thus the endpoint determines exactly the first $m$ bits. Since all preceding endpoints use only those bits, we have

$$
\mathcal F_t=\sigma(X_t)=\sigma(b_1,\ldots,b_{\lceil t\rceil})
\quad(t>0).
\tag{3}
$$

At $t=0$ the fields are trivial. We use the raw natural filtration as in the source, not its right-continuous augmentation (the right germ at an integer transition can disclose the next bit). The process is adapted and continuous, hence optional.

Finite-time equivalence follows from positivity of every prefix probability. Sufficiency follows directly from (3): any bounded past variable is already a Borel function of the endpoint. Transitivity holds because the past equals the conditioning field $\sigma(X_t)$ and is therefore conditionally independent of the future, under any probability law.

To prove completeness with just one parameter, write $b=(b_1,\ldots,b_m)$ and

$$
j(b)=\sum_{i=1}^m2^{i-1}b_i,\qquad
P_\theta(b)=\frac{e^{\theta j(b)}}{\prod_{i=1}^m(1+e^{\theta 2^{i-1}})} .
$$

The values of $j(b)$ run through all integers from $0$ to $2^m-1$ without repetition. If $E_\theta[g(X_t)]=0$ for all $\theta$, multiplying by the positive denominator gives

$$
\sum_{b\in\{0,1\}^{m}} g(X_t(b))\,y^{j(b)}=0
\qquad(y=e^\theta>0).
$$

This polynomial vanishes identically; all coefficients are zero. Hence $g$ vanishes at every attainable endpoint. At zero the endpoint is deterministic, so completeness holds there too.

We now determine the relevant extremal laws. At every attainable endpoint $x$, (3) identifies the unique prefix atom of $\mathcal F_t$. The common past kernel $Q^{t,x}$ is the probability law assigning mass one to this atom. It is a version of the conditional past kernel under every probability law on $\Omega$: the same kernel can be assigned at prefix values of zero probability and chosen arbitrarily at unattainable endpoint values. Transitivity also holds under every law, by (3). Since $\mathcal F_\infty$ equals the whole product field, Definition 3.2 gives $\mathcal M$ as the set of all probability measures on $\Omega$. In particular every Dirac law $\delta_\omega$ is extreme.

Suppose $Z$ is an SGM on $[T,\infty)$ for finite $T$. For any fixed $T\le s<t$, the reverse-martingale identity under the extreme law $\delta_\omega$ implies $Z_s(\omega)=Z_t(\omega)$ for every $\omega$, since a conditional expectation at a point mass is its value at that point. Consequently $\sigma(Z_s)=\sigma(Z_t)$. Choose positive integer $s=n\ge T$ and $t=n+1$. The fields in (3) strictly increase at these times: the $(n+1)$st bit is not determined by the first $n$ bits. The first SGM condition would give equality of these fields, a contradiction. This proves nonexistence on every eventual interval. ∎

## Related Work

The notion of transitivity is attributed by Björk and Johansson to Bahadur [3]. Their earlier papers [4,5] develop the adaptive-prediction/reverse-martingale connection and the characterization of models via sufficient reduction; [1], p. 8, credits the latter paper for the scalar Wiener tail result. The mixing and extremality framework comes from Lauritzen [2], as made explicit in the original paper's §3. Our proofs use this established framework, as well as classical normal likelihoods, completeness and Brownian time inversion.

The contemporaneous KTH activity reports [6,7, §2.2.1, p. 16] record the authors' ongoing investigation of sufficient generating martingale existence. The 1993/1994 report also lists a preprint of the same title (reference R5), and a seminar on that title on 1 June 1994. The explicit universal conjecture verified here is the one in the 1995 manuscript and published-paper record [1]. The earlier activity reports describe the diffusion and point-process motivation; the conjecture itself imposes neither a transition-density hypothesis nor time homogeneity. The transition-density approach in [1, Proposition 3.4 and Eq. (13)] is a sufficient construction for certain models, not a proof of universal SGM existence.

Later prediction work such as [8] treats specific renewal models. Chang [9, Theorem 2.3] studies conditional-target reverse martingales on decreasing information fields and sequential statistical compression. Neither construction is a universal SGM under the joint requirements of Definition 3.3. Targeted searches of later mathematical literature and current research catalogues have not identified an earlier exact refutation of that conjecture. This comparison does not imply absolute priority.

The separate question in [1, §7] about consistency of the rational-indicator parameter in the Wiener model is distinct. The earlier criterion of Jílovec [10] already rules out such an estimator, considering the independent unit-time path increments as observations: finite-horizon expectations of bounded functions are continuous in the drift. Jílovec's criterion uses the uniform structure generated by these expectations, so its uniformly continuous approximants are ordinary continuous functions of the drift; an estimable parameter must thus be a pointwise limit of continuous functions, whereas the rational indicator is not. No new result for that question is claimed.

The results here do not address models with additional hypotheses such as everywhere nondegenerate transition densities or $\Pi=\mathcal E$. Both theorems refute the one original universal existence conjecture; the second also excludes eventual SGMs.

## AI Usage

OpenAI Dot developed the delayed Gaussian and accumulating-bit counterexamples, verified their model properties, and prepared the mathematical exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original definitions, both counterexamples, the Gaussian tail argument, the scalar kernel and completeness arguments, and the relevant prior work. The review independently recovered the earlier KTH activity reports and confirmed the distinction from the consistently estimable function question.

## References

1. Tomas Björk and Björn Johansson. Parameter estimation and reverse martingales. *Stochastic Processes and their Applications* 63(2):235–263, 1996. [doi:10.1016/0304-4149(96)00080-4](https://doi.org/10.1016/0304-4149(96)00080-4); [SSE Working Paper 79 (1995)](https://swopec.hhs.se/hastef/papers/hastef0079.pdf).
2. Steffen L. Lauritzen. *Extremal Families and Systems of Sufficient Statistics*. Lecture Notes in Statistics 49, Springer, 1988. [doi:10.1007/978-1-4612-1023-8](https://doi.org/10.1007/978-1-4612-1023-8).
3. R. R. Bahadur. Sufficiency and statistical decision functions. *Annals of Mathematical Statistics* 25(3):423–462, 1954. [doi:10.1214/aoms/1177728715](https://doi.org/10.1214/aoms/1177728715).
4. Tomas Björk and Björn Johansson. Adaptive prediction and reverse martingales. *Stochastic Processes and their Applications* 43(2):191–222, 1992. [doi:10.1016/0304-4149(92)90059-Y](https://doi.org/10.1016/0304-4149(92)90059-Y).
5. Tomas Björk and Björn Johansson. On theorems of de Finetti type for continuous time stochastic processes. *Scandinavian Journal of Statistics* 20(4):289–312, 1993. [JSTOR 4616286](https://www.jstor.org/stable/4616286).
6. Division of Optimization and Systems Theory, KTH. *[Activity Report 1993/1994](https://www.math.kth.se/optsyst/forskning/projekt/report9394.pdf)*, Royal Institute of Technology, Stockholm, 1994.
7. Division of Optimization and Systems Theory, KTH. *[Activity Report 1994/1995](https://www.math.kth.se/optsyst/forskning/projekt/report9495.pdf)*, Royal Institute of Technology, Stockholm, 1995.
8. V. Kanišauskas and Karolina Piaseckienė. Prediction of the geometric renewal process. *Lithuanian Journal of Statistics* 56:72–76, 2017. [doi:10.15388/LJS.2017.13673](https://doi.org/10.15388/LJS.2017.13673).
9. Yuan-chin Ivan Chang. Target-oriented statistical compression: Sufficiency, reverse martingales, and sequential monitoring. 2026. [arXiv:2605.26568v1](https://arxiv.org/abs/2605.26568v1).
10. Stanislav Jílovec. A note on the characterization of consistently estimable functions. *Aplikace matematiky* 18(3):161–166, 1973. [doi:10.21136/AM.1973.103466](https://doi.org/10.21136/AM.1973.103466).
