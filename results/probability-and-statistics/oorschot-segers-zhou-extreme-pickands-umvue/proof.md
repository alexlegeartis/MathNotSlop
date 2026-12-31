# The extreme Pickands estimator is not UMVUE (2022)

Alexey Kravatskiy

Research led by OpenAI Dot.

First published 29 December 2026; revised 31 December 2026.

**Abstract.** We prove that the extreme Pickands estimator of Oorschot, Segers and Zhou (2022) is not uniformly minimum variance unbiased for the shape of the standard generalized Pareto distribution. A degree-two U-statistic is unbiased for every real shape parameter and has strictly smaller variance for sufficiently large positive shape at every fixed sample size $n\geq3$. The variance difference divided by the square of the shape converges to an explicit positive rational function of $n$. For $n=3$ the variance comparison is strict at every shape parameter. The construction uses the known lower endpoint of the standard model.

In Section 6, p. 23 of [Oorschot, Segers and Zhou (2022), *Tail inference using extreme U-statistics*, arXiv:2203.08505v1](https://arxiv.org/pdf/2203.08505v1#page=23), the authors ask whether their order-three extreme Pickands estimator is the uniformly minimum variance unbiased estimator (UMVUE) of the standard generalized Pareto shape parameter. The question also appears on [p. 1131 of the published paper](https://pure.eur.nl/ws/portalfiles/portal/155463217/23-EJS2129.pdf#page=20), [doi:10.1214/23-EJS2129](https://doi.org/10.1214/23-EJS2129).

The standard generalized Pareto distribution, denoted GP(γ), has survival function `(1+γ x)^{-1/γ}` for positive x with `1+γ x>0`, zero beyond the finite upper endpoint when γ<0, and the limit `e^{-x}` at γ=0. Its lower endpoint is known to be zero. In their simulations the order-three estimator had the smallest variance among their estimators of degrees $m\ge3$. They ask whether this optimality extends to every unbiased estimator:

> Is the order-three extreme Pickands estimator uniformly minimum variance unbiased for $\gamma$ in the standard $\operatorname{GP}(\gamma)$ family?
>
> Oorschot, Segers and Zhou, [Section 6, p. 23 (2022 preprint; paraphrased)](https://arxiv.org/pdf/2203.08505v1#page=23); [journal p. 1131](https://pure.eur.nl/ws/portalfiles/portal/155463217/23-EJS2129.pdf#page=20).

The estimator is denoted by $U^3_{n,*}$ in the preprint and by $U^3_{n,P}$ in the journal version. Their symmetric kernel on decreasing observations is
$$
 K(y_1,y_2,y_3)
 =2\log \frac{y_1-y_2}{y_2-y_3}
 -\log \frac{y_1-y_3}{y_2-y_3},
 \qquad y_1>y_2>y_3 .
$$

This is also the sample-three instance of the location- and scale-invariant elemental estimators of [McRobie (2013), arXiv:1304.3918v1](https://arxiv.org/pdf/1304.3918v1#page=1), Eq. (1), with I=1, J=3. The unbiasedness and threshold-stability identity of the source kernel are already known (preprint v1, Lemmas 2.1–2.2, Eq. (4.2), Corollary 4.2), and Eq. (4.2) already implies the mean of the corresponding shifted two-observation expression. The new comparison averages this expression over all pairs; the estimator makes use of the known lower endpoint and is not location invariant.

## Theorem

Fix an integer $n\ge3$, and let $Z_1,\ldots,Z_n$ be independent observations from the standard GP($\gamma$) distribution, where $\gamma$ ranges over all real numbers. For distinct positive numbers $x<y$, put
$$
 h(x,y)=2\log(y-x)-\log x-\log y,
$$
and extend symmetrically to the other ordering. Arbitrary measurable values may be assigned to both kernels on ties, and to $h$ when an argument is zero. These events have probability zero in the sample. We retain the displayed formula for $K$ also on distinct triples containing zero. Define
$$
 V_n=\binom n2^{-1}\sum_{1\le i<j\le n}h(Z_i,Z_j),\qquad
 U_n=\binom n3^{-1}\sum_{1\le i<j<k\le n}K(Z_i,Z_j,Z_k).
$$
Here $U_n$ is exactly the source's $U^3_{n,*}$, and $K$ is evaluated in decreasing order. Both estimators have finite variance and expectation $\gamma$ at every real parameter. Moreover, for every fixed $n\ge3$,
$$
 \lim_{\gamma\to+\infty}
 \frac{\operatorname{Var}_{\gamma}(U_n)-\operatorname{Var}_{\gamma}(V_n)}{\gamma^2}
 =\frac{(n+1)(7n-11)}{15n(n-1)(n-2)}>0.
$$
Consequently $U^3_{n,*}$ is not UMVUE for any $n\ge3$: for each such $n$, there exist GP parameters at which the competing globally unbiased estimator $V_n$ has strictly smaller variance. For $n=3$ one has the stronger strict comparison $\operatorname{Var}_{\gamma}(V_3)<\operatorname{Var}_{\gamma}(U_3)$ for every real $\gamma$. No assertion that $V_n$ is itself UMVUE or dominates for every $\gamma$ when $n>3$.

**Proof.** We first prove global unbiasedness of the competing estimator and then compare variances under a common exponential coupling. This coupling reduces the large positive shape limit to weighted sums of independent spacings.

*Unbiasedness and square integrability.*

Let $E_1,\ldots,E_n$ be independent exponential random variables of rate one. Put
$$
 g_\gamma(s)=\begin{cases}(e^{\gamma s}-1)/\gamma,&\gamma\ne0,\\s,&\gamma=0.\end{cases}
$$
Then $Z_i=g_\gamma(E_i)$ has the standard GP($\gamma$) law. The function $g_\gamma$ is strictly increasing on $[0,\infty)$, and
$$
 g_\gamma(u+v)-g_\gamma(u)=e^{\gamma u}g_\gamma(v)\qquad (u,v\ge0).
$$
All logarithms of positive $g_\gamma(s)$ and differences in this proof are square integrable. Indeed if $\gamma>0$,
$$
 \log g_\gamma(s)=\gamma s-\log\gamma+\log(1-e^{-\gamma s});
$$
if $\gamma<0$, it equals $-\log|\gamma|+\log(1-e^{-|\gamma|s})$; if $\gamma=0$, it equals $\log s$. In each case its absolute value is bounded by a fixed constant depending on $\gamma$ times $1+s+(-\log s)_+$. For $\gamma\ne0$ this follows by bounding $1-e^{-|\gamma|s}$ below by $c_\gamma\min(s,1)$ with $c_\gamma=1-e^{-|\gamma|}>0$. Exponential observations and their positive order gaps have finite second moments: the former are exponential; the gaps are bounded by sums of the observations. They also have square-integrable negative logarithm, since near zero their probabilities of being at most $r$ are bounded by a constant times $r$. For individual observations this follows from $1-e^{-r}\le r$; for gaps between distinct independent observations, a union bound over the finite number of pairs and the bounded density of an exponential give the same bound. The difference identity above reduces the log of a GP order gap to the sum of $\gamma$ times an exponential order statistic and $\log g_\gamma(s)$. Thus $h$ and $K$, and finite averages of them, are square integrable.

For two independent exponentials sorted as $W<W+D$, the minimum $W$ has rate two and the spacing $D$ has rate one independently, by the exponential density or memorylessness. Therefore
$$
 \mathbb{E}\log(Z_{2:2}-Z_{1:2})
 = \gamma/2+\mathbb{E}\log g_\gamma(D)
 = \gamma/2+\mathbb{E}\log Z_1 .
$$
Since $\log Z_{1:2}+\log Z_{2:2}=\log Z_1+\log Z_2$, the expectation of $h(Z_1,Z_2)$ is $\gamma$. This proves unbiasedness of $V_n$ for the entire parameter family.

For a sample of three independent exponentials, subtract the minimum from the two others. By memorylessness the two excesses, with their original surviving labels, are independent rate-one exponentials, independent of the minimum. The identity for $g_\gamma$ shows that the corresponding GP excesses are the same common positive multiple of independent standard GP($\gamma$) observations. Since $K$ is invariant under translation and positive common scale, its value on three observations has the same distribution as its value on these two GP excesses together with zero, namely $h$ on the GP pair. This is the special case of the original paper's threshold-stability identity. In particular every summand of $U_n$ has expectation $\gamma$, as already proved in the source.

For $n=3$, write $H_1,H_2,H_3$ for the three pairwise values of $h$. They all have the same second moment as the three-sample kernel by the distributional identity. The strict pointwise convexity gap
$$
 \frac13\sum_i H_i^2-\left(\frac13\sum_iH_i\right)^2
    =\frac19\sum_{i<j}(H_i-H_j)^2
$$
is positive almost surely: if $0<x<y<z$ are the ordered observations, then $h(x,z)>h(x,y)$ because $h(x,y)=2\log(y/x-1)-\log(y/x)$, and its derivative as a function of the ratio $r>1$ is $(r+1)/(r(r-1))>0$. Taking expectations and subtracting the common squared expectation $\gamma^2$ gives the strict inequality for all real $\gamma$.

*Large positive shape.*

Use the same exponential sample for all positive $\gamma$. For $0<u<v$ put $L_\gamma(s)=\log(1-e^{-\gamma s})$. Then
$$
 \log[g_\gamma(v)-g_\gamma(u)]
       =\gamma v-\log\gamma+L_\gamma(v-u),
 \qquad
 \log g_\gamma(u)=\gamma u-\log\gamma+L_\gamma(u).
$$
For $\gamma\ge1$,
$$
 |L_\gamma(s)|\le -\log(1-e^{-s})
 \le -\log(1-e^{-1})+(-\log s)_+.
$$
The right-hand side is square integrable for the finitely many relevant exponential observations and positive gaps, as established above. Hence, for each pair with sorted exponentials $u<v$,
$$
 \gamma^{-1}h(g_\gamma(u),g_\gamma(v))\longrightarrow v-u
 \quad\text{in }L^2
$$
with error in $L^2$ bounded by a constant divided by $\gamma$. For each triple with $u<v<w$, write its kernel value as
$$
 2\log[g_\gamma(w)-g_\gamma(v)]
  -\log[g_\gamma(v)-g_\gamma(u)]
  -\log[g_\gamma(w)-g_\gamma(u)].
$$
The logarithm identities show that after division by $\gamma$ it converges in $L^2$ to $w-v$, again with uniform $O(\gamma^{-1})$ error. Thus $V_n/\gamma$ and $U_n/\gamma$ converge in $L^2$ to, respectively, the average pair gap $V_\infty$ and the average top-two triple gap $U_\infty$ of the exponential sample. This is a fixed-$n$ parameter limit, not a sample-size asymptotic or a tail-index estimation theorem in a larger domain of attraction. $L^2$ convergence ensures convergence of both variances.

It remains to compare the variances of these two limits.

Let $E_{1:n}<\cdots<E_{n:n}$ be the ordered exponentials, and set
$E_{0:n}=0$, $D_j=E_{j:n}-E_{j-1:n}$, $1\le j\le n$.
The $D_j$'s are independent exponentials with rates $n-j+1$ by [Rényi's spacing representation, p. 194, Eqs. (1.7)–(1.9)](https://static.renyi.hu/renyi_cikkek/1953_on_the_theory_of_order_statistics.pdf#page=4). Indeed the joint order density $n!\exp(-\sum_{j=1}^n E_{j:n})$ on the increasing region transforms, with Jacobian one, into $\prod_{j=1}^n(n-j+1)e^{-(n-j+1)D_j}$. Put $F_j=(n-j+1)D_j$; these are independent unit-rate exponentials, each with variance one.

For every $j\ge2$, exactly $(j-1)(n-j+1)$ unordered observation pairs contain the $j$-th spacing between their endpoints. Exactly $\binom{j-1}{2}(n-j+1)$ triples have this spacing in their top-two gap, because precisely one member lies above or at rank $j$, and the other two have ranks below $j$. It follows that
$$
 V_\infty=\sum_{j=2}^n\frac{j-1}{\binom n2}F_j,\qquad
 U_\infty=\sum_{j=2}^n\frac{\binom{j-1}2}{\binom n3}F_j.
$$
Consequently
$$
 \operatorname{Var}(V_\infty)=\frac{\sum_{r=1}^{n-1}r^2}{\binom n2^2}
       =\frac{2(2n-1)}{3n(n-1)},
$$
$$
 \operatorname{Var}(U_\infty)=
       \frac{\sum_{r=1}^{n-1}\binom r2^2}{\binom n3^2}
       =\frac{3(3n^2-6n+1)}{5n(n-1)(n-2)}.
$$
For the second sum, count ordered pairs of two-subsets of an $r$-element set by their union size: $\binom r2^2=\binom r2+6\binom r3+6\binom r4$. Summing gives $\binom n3+6\binom n4+6\binom n5$ by the usual binomial summation rule; impossible sizes contribute zero, so this is valid even for $n=3,4$. Elementary simplification gives the displayed expression. Their difference is
$$
 \frac{(n+1)(7n-11)}{15n(n-1)(n-2)}>0\qquad(n\ge3).
$$
Combined with the $L^2$ limits this proves the variance gap and the negative answer. The key distinction is between the known two-observation threshold kernel law and actually averaging the degree-two kernel over all available observation pairs. In the large positive shape regime, the two averages are different weighted sums of independent exponential spacings, and the degree-two weights give a strictly smaller variance. □

The comparison also applies when a positive common scale is unknown, because both estimators are scale invariant. It does not treat the model with unknown location.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/0ebf801c2382e77fd2c838085dce389e882ff1bb/results/probability-and-statistics/oorschot-segers-zhou-extreme-pickands-umvue/lean) verifies the theorem, conditional only on classical exponential-law facts, in the actual finite-product probability model, including unbiasedness for every real shape, the exact variance-gap limit, its strict positivity, the uniform minimum variance refutation, the stronger three-observation comparison and the common-scale extension. The formal proof assumes only the following established probability facts about the exponential distribution: its probability normalization, survival function, positivity, moment and logarithmic second-moment integrability; the finite-product coordinate laws, absence of ties and coordinatewise pushforward; the minimum, spacing and ordered excess laws for two and three observations; the independent normalized ordered spacings of Rényi; and the variance formula for arbitrary weighted sums of independent unit-rate exponentials. These inputs are explicit hypotheses of the formal theorems, not additional mathematical restrictions on the generalized Pareto family.

For the rate-$a$ law, integration of $ae^{-as}$ on $s>0$ gives total mass one, survival $e^{-as}$, first moment $1/a$ and second moment $2/a^2$. The logarithmic second moment is finite since $\int_0^1\log^2 s\,ds=2$ and $\log s\leq s$ for $s\geq1$. Product laws follow on measurable rectangles; the absence of ties follows from the density. The spacing density calculation above also gives the two- and three-observation laws, and independence gives the weighted variance formula for every choice of deterministic weights. The kernel identities, finite-sample and limiting variance comparisons, and $L^2$ continuity of variance are proved in Lean. All fourteen modules were independently replayed with Lean 4.33.1 and Mathlib. See [the formalization](lean/README.md).

## AI Usage

OpenAI Dot developed the argument, formalization and exposition.

## AI Reviewers

A separate OpenAI Dot reviewer checked the original question, complete mathematical proof and relevant prior work, and identified McRobie's antecedent kernel. An independent formalization reviewer checked the theorem statements, the external probability facts and the replay of all fourteen modules.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/probability-and-statistics/oorschot-segers-zhou-extreme-pickands-umvue/note.pdf) gave the same mathematical argument and conclusions. This revision adds the formal verification and its explicit classical inputs, and clarifies the source and spacing representation.

## References

- Allan McRobie. *Elemental unbiased estimators for the Generalized Pareto tail*, 2013. [arXiv:1304.3918v1](https://arxiv.org/abs/1304.3918v1)
- Jochem Oorschot, Johan Segers, and Chen Zhou. *Tail inference using extreme U-statistics*. Electronic Journal of Statistics, 17(1):1113–1159, 2023. [doi:10.1214/23-EJS2129](https://doi.org/10.1214/23-EJS2129) · [arXiv:2203.08505v1](https://arxiv.org/abs/2203.08505v1)
- Alfréd Rényi. *On the theory of order statistics*. Acta Mathematica Academiae Scientiarum Hungaricae, 4:191–231, 1953. [doi:10.1007/BF02127580](https://doi.org/10.1007/BF02127580)
