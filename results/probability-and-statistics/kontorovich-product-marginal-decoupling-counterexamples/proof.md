# Failure of Product-Marginal Decoupling for Short-Range Dependent Binary Sequences (2007)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First published 29 December 2026; revised 31 December 2026

## Abstract
Both product-marginal comparisons proposed by Aryeh (Leonid) Kontorovich in 2007 fail even for full-support binary laws formed by independent copies of one fixed pair distribution. The mixing matrix has maximum row sum $3/2$ in every positive even dimension. A nonnegative $1$-Lipschitz function has expectation growing linearly under the dependent law but tending to zero under the product of its marginals. An event with dependent probability tending to one has product probability tending to zero, refuting the lower side of the proposed probability-ratio comparison. Its upper side holds with constant $2$.


## The questions
Let $\mu$ be a probability law on words of length $n$ over a finite alphabet $\Omega$, let $\nu$ be the product of its one-coordinate marginals, and write $\Delta_n$ for the mixing matrix defined below. In Conjecture 4.3.2 of his 2007 thesis, Aryeh Kontorovich ([2007 thesis](https://www.academia.edu/3003469/Measure_Concentration_of_Strongly_Mixing_Processes_with_Applications); p. 51) asks whether
$$
 \mathbb E_\mu\varphi\le 1+\|\Delta_n(\mu)\|_\infty\mathbb E_\nu\varphi
\tag{1}
$$
for every nonnegative $\varphi$ that is $1$-Lipschitz for the Hamming distance (the number of differing coordinates). The source specifies
> “1-Lipschitz with respect to the unnormalized Hamming metric.”
Here the $1$ in (1) is an additive term, not part of the multiplier. Section 6.2 restates this conjecture and also proposes, for every event $A$ with $\mu(A)\ge1/2$,
$$
 (c_0\|\Delta_n(\mu)\|_\infty)^{-1}\le\frac{\nu(A)}{\mu(A)}
 \le c_0\|\Delta_n(\mu)\|_\infty .
\tag{2}
$$
This is Eq. (6.1), p. 68 of [Kontorovich (2007)](https://www.academia.edu/3003469/Measure_Concentration_of_Strongly_Mixing_Processes_with_Applications), with a proposed universal $c_0\approx2$. The finite binary subclass suffices to refute both proposals. The report is listed in the [CMU dissertation catalogue](https://www.ml.cmu.edu/research/phd-dissertations).

## Mixing matrix and result
Let $X=(X_1,\ldots,X_n)$ have law $\mu$, with $X_a^b=(X_a,\ldots,X_b)$. For $i<j$ define
$$
 \bar\eta_{ij}=\max_{y,a,b}
 \left\|\mathcal L(X_j^n\mid X_1^{i-1}=y,X_i=a)
       -\mathcal L(X_j^n\mid X_1^{i-1}=y,X_i=b)\right\|_{\mathrm{TV}},
$$
where the maximum is over a common prefix $y\in\Omega^{i-1}$ and values $a,b\in\Omega$ with positive conditioning probability. Here $\mathcal L$ denotes law and total variation is half the sum of absolute differences of masses. For the full-support laws below every such conditioning event is positive. The mixing matrix $\Delta_n$ has unit diagonal, the entries $\bar\eta_{ij}$ above the diagonal, and zero entries below it. Its $\ell^\infty$ operator norm is the largest row sum:
$$
 \|\Delta_n\|_\infty=\max_{1\le i\le n}\left(1+\sum_{j>i}\bar\eta_{ij}\right).
$$
These are the definitions in Eqs. (3.13)–(3.16), p. 23 of [Kontorovich (2007)](https://www.academia.edu/3003469/Measure_Concentration_of_Strongly_Mixing_Processes_with_Applications). The source omits the last row in the maximum, which makes no difference for $n\ge2$ because every row sum is at least one and the last is one. The independent-block property is already in Lemma 3.2.1(c), p. 24.

**Theorem.**
For each $m\ge1$, there exist a full-support law $\mu_m$ on $\{0,1\}^{2m}$, its product of marginals $\nu_m$, a nonnegative $1$-Lipschitz function $\varphi_m$, and an event $A_m$ such that $\|\Delta_{2m}(\mu_m)\|_\infty=3/2$ and
$$
\begin{aligned}
 \mathbb E_{\mu_m}\varphi_m &\ge m/8,& \mathbb E_{\nu_m}\varphi_m&\le me^{-m/32},\\
 \mu_m(A_m)&\ge1-e^{-m/32},&\nu_m(A_m)&\le e^{-m/32}.
\end{aligned}
$$
The law $\mu_m$ consists of independent copies of the same pair distribution for all $m$. In particular (1) fails even if the additive term and multiplier are replaced by arbitrary finite functions of the mixing norm. No positive universal $c_0$ can satisfy the lower side of (2); its upper side alone holds with $c_0=2$.


*Proof.*
We construct a pair law with unchanged single-coordinate marginals but a different probability of agreement. Independent repetitions preserve a fixed mixing norm, while the agreement count separates the two joint laws.

For $m\ge1$ put $n=2m$ and take $m$ independent binary pairs $(X_{2r-1},X_{2r})$, $1\le r\le m$, with probabilities
$$
 P(00)=P(11)=3/8,\qquad P(01)=P(10)=1/8.
$$
Write $\mu_m$ for their joint law. All word masses are positive and every coordinate is fair, so $\nu_m$ is uniform on the $2^{2m}$ binary words. The pair law is independent of $m$; marginalizing over any additional whole pairs recovers the shorter law.

Conditioning on an odd coordinate $i=2r-1$ and changing its value from $0$ to $1$ changes the conditional probability of its paired even coordinate being $1$ from $1/4$ to $3/4$. Earlier histories and later pairs do not affect these probabilities. For two laws $u,v$ and the same independent probability factor $w$, total variation is preserved:
$$
 \tfrac12\sum_{x,y}|u(x)w(y)-v(x)w(y)|
 =\tfrac12\sum_x|u(x)-v(x)|.
$$
It follows that $\bar\eta_{2r-1,2r}=1/2$, attained by changing the first bit with the preceding prefix fixed. If $j$ lies in a later pair than $i$, the entire suffix is independent of the conditioned prefix, including any partially retained later pair. Thus every other upper-triangular coefficient vanishes. The mixing matrix is the direct sum of $m$ copies of
$$
 \begin{pmatrix}1&1/2\\0&1\end{pmatrix},\qquad
 \|\Delta_{2m}(\mu_m)\|_\infty=3/2.
\tag{3}
$$

Set
$$
 S_m(x)=\sum_{r=1}^m\mathbf 1_{\{x_{2r-1}=x_{2r}\}},\quad
 \varphi_m(x)=(S_m(x)-5m/8)_+,\quad
 A_m=\{x:S_m(x)\ge5m/8\},
$$
where $u_+=\max(u,0)$. Changing one bit changes only its own agreement indicator, by at most one. Taking the positive part after subtracting a constant preserves this bound. Hence $\varphi_m$ is nonnegative, $1$-Lipschitz for the Hamming distance, and $0\le\varphi_m\le m\mathbf 1_{A_m}$.

The agreement indicators are independent Bernoulli variables of parameter $3/4$ under $\mu_m$ and $1/2$ under $\nu_m$. Therefore
$$
 \mathbb E_{\mu_m}\varphi_m\ge\mathbb E_{\mu_m}S_m-5m/8=m/8.
$$
In both cases the independent Bernoulli law with agreement parameter $p$ has moment-generating function
$$
 \mathbb E_p e^{tS_m}=(1-p+pe^t)^m.
$$
To estimate the probabilities we use the elementary inequalities
$$
 \tfrac12+\tfrac12 e^{1/2}\le e^{9/32},\qquad
 \tfrac14+\tfrac34 e^{-1/2}\le e^{-11/32}.
\tag{4}
$$
Indeed let $T(x)=\sum_{k=0}^6x^k/k!$ and $R(x)=8|x|^7/(7!\cdot7)$. For $|x|\le1$ the exponential series gives
$$
 T(x)-R(x)\le e^x\le T(x)+R(x).
$$
The absolute tail from term $7$ is bounded by $|x|^7/7!$ times the geometric series with ratio $1/8$, giving $R(x)$. In each inequality (4), subtract the resulting upper bound for the left side from the lower bound for the right side. The two margins are, respectively,
$$
 \frac{64247780363}{151526446202880}>0,\qquad
 \frac{637281518753}{151526446202880}>0.
$$

Markov's inequality at $t=1/2$ gives
$$
 \nu_m(A_m)\le e^{-5m/16}(\tfrac12+\tfrac12e^{1/2})^m\le e^{-m/32}.
$$
Applying it at $t=-1/2$ to the complementary event $S_m<5m/8$ gives
$$
 1-\mu_m(A_m)\le e^{5m/16}(\tfrac14+\tfrac34e^{-1/2})^m\le e^{-m/32}.
$$
Together these estimates yield
$$
 0\le\mathbb E_{\nu_m}\varphi_m\le m\nu_m(A_m)\le me^{-m/32}\longrightarrow0.
$$
Thus the right side of (1) is at most $1+(3/2)me^{-m/32}$, tending to $1$, while its left side is at least $m/8$, tending to infinity. More generally, replacing its additive term and multiplier by any finite functions of the mixing norm gives two fixed constants $a,b$ by (3). Eventually $\mathbb E_{\nu_m}\varphi_m\le1$, so $a+b\mathbb E_{\nu_m}\varphi_m\le |a|+|b|$, which is still bounded.

Eventually $\mu_m(A_m)\ge1/2$; for every $m>0$ its mass is positive and
$$
 0\le\frac{\nu_m(A_m)}{\mu_m(A_m)}\le\frac{e^{-m/32}}{1-e^{-m/32}}
 \longrightarrow0.
$$
This violates the lower bound in (2) for every positive $c_0$. Conversely, its upper side always holds with $c_0=2$, since $\nu(A)\le1$, $\mu(A)\ge1/2$, and the mixing norm is at least one.
□

The positive-part count is important: an event indicator cannot by itself violate (1), whose additive term already bounds every indicator.

## Related work
Our fixed mixing norm uses the independent-block observation of Kontorovich ([2007 thesis](https://www.academia.edu/3003469/Measure_Concentration_of_Strongly_Mixing_Processes_with_Applications); Lemma 3.2.1(c)). The tail estimates are the classical bounds of Wassily Hoeffding ([1963](https://doi.org/10.1080/01621459.1963.10500830)) for deviations of size $m/8$ in $m$ Bernoulli variables; the direct calculation above gives the same constants. Kontorovich and Kavita Ramanan ([2008](https://doi.org/10.1214/07-AOP384)), and Kontorovich and Maxim Raginsky ([2017](https://doi.org/10.1007/978-1-4939-7005-6_6)), establish concentration about the actual dependent expectation. Those results are not contradicted here. Kontorovich's construction of processes with prescribed mixing coefficients ([Kontorovich (2008)](https://doi.org/10.1016/j.spl.2008.04.016)) treats a different problem.

Later maximal inequalities of Kontorovich ([2023, revised 2024](https://arxiv.org/abs/2302.14150v3); Propositions 1, 2 and 5) concern expectations of maxima of nonnegative random variables, or equivalently union probabilities for Bernoulli variables, rather than arbitrary Hamming-Lipschitz functions and events. The lower comparisons there use pairwise independence or control of positive covariances. Related work by Moïse Blanchard, Doron Cohen and Kontorovich ([2024](https://proceedings.mlr.press/v247/blanchard24a.html); Theorem 1 and Proposition 10) compares empirical binomial processes to their product versions. These are distinct from the universal comparisons refuted here. Our conclusions do not settle the specialized Rademacher comparison (4.52) or the Talagrand-type inequality (6.3) of the thesis.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/25cba76252721b8243328325293b94f5bdbf5760/results/probability-and-statistics/kontorovich-product-marginal-decoupling-counterexamples/lean) verifies the full finite-word construction and both negative answers without external theorem assumptions. The product law is proved to be the product of the dependent law's marginals; positivity of every prefix and every conditioned history, the original total-variation coefficients, the exact row-sum norm, and the Hamming distance on the ordinary consecutively indexed words are all checked. It verifies the exponential estimates and their limiting consequences, the companion with arbitrary finite functions of the mixing norm, the valid upper side of (2), and consistency of the finite laws under removal of whole pairs.

A separate formalization in the [Google DeepMind formal-papers-2023 archive](https://github.com/google-deepmind/formal-papers-2023/blob/b88130070ffb844bc77a5c0ce553e87c8954dea7/arxiv/2302.14150/Papers/arxiv_2302_14150/BernoulliDecoupling.lean) checks the Bernoulli maximal inequalities in [Kontorovich (2023/2024)](https://arxiv.org/abs/2302.14150v3), including the positive-covariance comparison. It is not a formalization of the arbitrary-function and arbitrary-event assertions studied here and is not an input to our proof.

## AI Usage
OpenAI Dot developed the repeated-pair counterexample, thresholded Lipschitz function and probability-ratio bounds. The revised argument uses the explicit exponential estimates above.

## AI Reviewers
A separate AI research reviewer checked the original inequalities, exact norm, full support and tail estimates. A subsequent independent AI reviewer checked the finite-word representation and revised proof, and replayed all fourteen Lean modules. No human expert review is claimed.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/probability-and-statistics/kontorovich-product-marginal-decoupling-counterexamples/note.pdf) used Hoeffding's inequality instead of the direct exponential calculation. The construction, quantitative estimates and original scope are unchanged. The revised wording distinguishes the false lower side of the ratio comparison from its valid upper side.


## References

- Leonid Kontorovich, [*Measure Concentration of Strongly Mixing Processes with Applications*](https://www.academia.edu/3003469/Measure_Concentration_of_Strongly_Mixing_Processes_with_Applications). PhD thesis, Carnegie Mellon University, technical report CMU-ML-07-104, 2007. [Institutional dissertation catalogue](https://www.ml.cmu.edu/research/phd-dissertations).
- Wassily Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*. Journal of the American Statistical Association 58(301), 13–30, 1963. [doi:10.1080/01621459.1963.10500830](https://doi.org/10.1080/01621459.1963.10500830).
- Leonid (Aryeh) Kontorovich and Kavita Ramanan, *Concentration Inequalities for Dependent Random Variables via the Martingale Method*. The Annals of Probability 36(6), 2126–2158, 2008. [doi:10.1214/07-AOP384](https://doi.org/10.1214/07-AOP384), [arXiv:math/0609835v2](https://arxiv.org/abs/math/0609835v2).
- Leonid (Aryeh) Kontorovich, *Constructing Processes with Prescribed Mixing Coefficients*. Statistics & Probability Letters 78, 2910–2915, 2008. [doi:10.1016/j.spl.2008.04.016](https://doi.org/10.1016/j.spl.2008.04.016), [arXiv:0711.0986v1](https://arxiv.org/abs/0711.0986v1).
- Aryeh Kontorovich and Maxim Raginsky, *Concentration of Measure Without Independence: A Unified Approach Via the Martingale Method*. In Convexity and Concentration, IMA Volumes in Mathematics and its Applications 161, Springer, 183–210, 2017. [doi:10.1007/978-1-4939-7005-6_6](https://doi.org/10.1007/978-1-4939-7005-6_6), [arXiv:1602.00721v3](https://arxiv.org/abs/1602.00721v3).
- Aryeh Kontorovich, *Decoupling Maximal Inequalities*. Preprint, 2023, [arXiv:2302.14150v3](https://arxiv.org/abs/2302.14150v3).
- Moïse Blanchard, Doron Cohen and Aryeh Kontorovich, [*Correlated Binomial Process*](https://proceedings.mlr.press/v247/blanchard24a.html). Proceedings of the 37th Conference on Learning Theory, PMLR 247, 551–595, 2024.
