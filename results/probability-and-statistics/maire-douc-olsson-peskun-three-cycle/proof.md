# A three-kernel counterexample to periodic Peskun ordering (2013)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

Maire, Douc and Olsson proved that improving each of two alternating reversible Markov kernels in covariance order cannot increase the asymptotic variance. The same comparison can fail for three kernels, even under the stronger Peskun order and with strictly positive entries and positive semidefinite (PSD) kernels. We give explicit variance values, a positive definite perturbation, and a two-state companion.

## Question and notation

Let $K_{i,1},\ldots,K_{i,k}$ denote the kernels of periodic schedule $i\in\{0,1\}$, applied successively in the displayed order and repeated. All kernels are reversible with respect to the same probability measure $\pi$, and the chains start at $\pi$. For real $g,h\in L^2(\pi)$ write $\langle g,h\rangle_\pi=\int gh\,\mathrm d\pi$. The covariance improvement condition is



$$
\langle g,K_{1,j}g\rangle_\pi\leq
 \langle g,K_{0,j}g\rangle_\pi
 \qquad(g\in L^2(\pi),\ 1\leq j\leq k).
$$



In Theorem 4, Maire, Douc and Olsson prove for two kernels, under their absolute covariance summability assumption, that $v_1(f)\leq v_0(f)$, where



$$
v_i(f)=\lim_{N\to\infty}\frac1N
       \operatorname{Var}_{\pi}
       \left(\sum_{t=0}^{N-1}f(X_t^{(i)})\right).
$$



Their Remark 5 asks whether the comparison holds for more than two kernels:

> we have not been able to find a counterexample rejecting the hypothesis that a similar result would hold true also in that case.

[arXiv:1307.3719v2, 9 December 2013, p. 6, Remark 5](https://arxiv.org/pdf/1307.3719v2#page=6), repeated in the 2014 electronic reprint.

For finite-state chains, Peskun improvement means $K_{1,j}(x,y)\geq K_{0,j}(x,y)$ for $x\ne y$, which implies covariance improvement for reversible kernels. We refute the proposed extension even under this stronger condition.

## Three-state counterexample with strictly positive entries and PSD kernels

Take the state space $\{1,2,3\}$ with uniform $\pi$. Let $I$ be the identity, $J$ the matrix with every entry $1/3$, and $S_{ab}$ the permutation matrix transposing $a,b$ and fixing the third state. Write $H_{ab}=(I+S_{ab})/2$, and define



$$
A=\frac34 H_{13}+\frac14 J,\quad
 B_0=\frac34 I+\frac14 J,\quad
 B_1=\frac34 H_{12}+\frac14 J,\quad R=J.
$$



**Theorem.** The schedules $(A,B_0,R)$ and $(A,B_1,R)$ satisfy phasewise Peskun improvement, with strictly positive entries and PSD kernels. For $f=(3,2,-5)^{\mathsf T}$,



$$
v_0(f)=83/4,\qquad v_1(f)=1001/48,\qquad v_1(f)-v_0(f)=5/48>0.
$$



**Proof.** Each kernel is symmetric and stochastic, and every entry is at least $1/12$. The projections $I,J,H_{13},H_{12}$ are positive semidefinite, so the four kernels are too. The three kernels in each schedule are distinct. Only the middle kernel is changed:



$$
B_1-B_0=\frac38(S_{12}-I)=-\frac38 dd^{\mathsf T},
 \qquad d=(1,-1,0)^{\mathsf T}.
$$



The only changed off-diagonal entries are the transitions $1\leftrightarrow2$, increased by $3/8$. The covariance order holds for all real $g$ because $\langle g,(B_0-B_1)g\rangle_\pi=(g_1-g_2)^2/8\geq0$.

Since $R=J$ draws independently from $\pi$, triples $(X_{3j},X_{3j+1},X_{3j+2})$ within each schedule are independent and identically distributed. Every observation has law $\pi$. The observable $f$ is centered, and the three pairwise covariances within a triple are $\langle f,Af\rangle_\pi$, $\langle f,B_i f\rangle_\pi$ and $\langle f,AB_i f\rangle_\pi$. All covariances at lag at least three, at every phase, vanish. Thus the original absolute summability assumption holds. Adding block variances gives



$$
v_i(f)=\langle f,f\rangle_\pi+\frac23\left(
 \langle f,Af\rangle_\pi+\langle f,B_i f\rangle_\pi+
 \langle f,AB_i f\rangle_\pi\right).
 \tag{1}
$$



An incomplete final block has bounded variance, which vanishes after division by $N$ in the limit. Subtract (1) for the two schedules, using symmetry of $A$:



$$
\begin{aligned}
 v_1(f)-v_0(f)
 &=\frac23\langle(I+A)f,(B_1-B_0)f\rangle_\pi\\
 &=-\frac1{12}\bigl(d^{\mathsf T}(I+A)f\bigr)
                  \bigl(d^{\mathsf T}f\bigr).
\end{aligned}
$$



Since $Jf=0$, $H_{13}f=(-1,2,-1)^{\mathsf T}$ and $Af=(-3/4,3/2,-3/4)^{\mathsf T}$, we have $d^{\mathsf T}f=1$ and $d^{\mathsf T}(I+A)f=-5/4$. The difference is $5/48>0$. Also
$\langle f,f\rangle_\pi=38/3$, $\langle f,Af\rangle_\pi=3/2$, $\langle f,B_0 f\rangle_\pi=19/2$ and $\langle f,AB_0 f\rangle_\pi=9/8$. Equation (1) gives $v_0=83/4$, hence $v_1=1001/48$.

The sign reversal comes from the different arguments in the bilinear form $\langle(I+A)f,(B_1-B_0)f\rangle_\pi$. Covariance order controls the sign only when both arguments coincide.

### Positive definite kernels

For $0<\varepsilon<1/2$, replace each kernel $K$ by $K^\varepsilon=(1-\varepsilon)K+\varepsilon I$, including $R$. The eigenvalues lie in $[\varepsilon,1]$, every entry remains strictly positive, and the phasewise Peskun comparison is preserved. On the centered subspace all original kernels have operator norm at most $3/4$, so the modified norms are bounded by $7/8$. At every phase the lag-$\ell$ centered covariance is bounded in absolute value by $\|f\|_{L^2(\pi)}^2(7/8)^\ell$, uniformly for $0\leq\varepsilon\leq1/2$. Each covariance at fixed lag is a polynomial in $\varepsilon$.

The variance limit is the marginal variance plus twice the sum over positive lags of the average of their three phase covariances. This follows by expanding the finite-sample variance, noting that each phase occurs with limiting frequency $1/3$ at every fixed lag, and using the geometric bound to pass to the infinite series. Dominated convergence therefore makes the variance difference continuous at $\varepsilon=0$. Since it is positive there, it remains positive for all sufficiently small $\varepsilon>0$.

## Two states and the role of the spectrum

For $t\in(-1,1)$ set



$$
K(t)=\frac12\begin{pmatrix}1+t&1-t\\1-t&1+t\end{pmatrix}.
$$



Every such matrix is symmetric, stochastic and strictly positive. Its centered eigenscalar for $f=(1,-1)^{\mathsf T}$ and uniform $\pi$ is $t$, and $\langle f,f\rangle_\pi=1$. Decreasing $t$ increases the off-diagonal transition probabilities.

Let $a,b,c\in(-1,1)$ be the scalars of three successive kernels, and write $r=abc$. For $m\geq0$, the lag covariances, averaged over the three possible starting phases, at lags $3m+1,3m+2,3m+3$, respectively, are



$$
r^m(a+b+c)/3,\qquad r^m(ab+bc+ca)/3,\qquad r^{m+1}.
$$



This is the product of successive centered eigenvalues for each starting phase. All absolute values are bounded by a summable geometric sequence. Counting phases in the finite-sample variance and summing the geometric series gives



$$
v(a,b,c)=1+2\,\frac{(a+b+c+ab+bc+ca)/3+r}{1-r}.
 \tag{2}
$$



Use schedules $(1/2,-3/4,3/4)$ and $(0,-3/4,3/4)$. Only the first phase improves strictly in the Peskun order; the three kernels are distinct in each schedule. Equation (2) gives $v_0=65/123$, $v_1=5/8$ and $v_1-v_0=95/984>0$. The matrices commute, so noncommutativity is not needed if negative eigenvalues are allowed.

In contrast, for any two-state reversible kernels with strictly positive common invariant measure, positive semidefiniteness forces all centered eigenscalars to lie in $[0,1]$. A phasewise covariance improvement decreases each scalar, hence every lag covariance, which is the squared norm of the centered observable times a product of the scalars, cannot increase. Summability then implies that the asymptotic variance cannot increase. Thus the three-state PSD example and the unrestricted two-state example have minimal state space in their respective classes. Three phases are minimal by the classical homogeneous Peskun–Tierney comparison and Maire–Douc–Olsson's two-phase theorem.

## Related Work

The precise question first appears in the December 2013 version of Maire–Douc–Olsson and repeats in the 2014 electronic reprint.

Andrieu's [April 2015 preprint](https://arxiv.org/pdf/1504.03467v1#page=7), Proposition 1 and Remark 9, and [2016 accepted manuscript](https://research-information.bris.ac.uk/ws/portalfiles/portal/72476341/novice_final.pdf#page=9), Proposition 1 and Remark 1, give the periodic covariance-sum representation and identify the distinct forward and backward resolvent arguments in the variance derivative for a change of one kernel. The palindromic cases discussed there admit a positive comparison. These earlier results identify the sign obstruction used here. The present contribution is an explicit strict order reversal with finite reversible kernels, including nonnegative spectra, not a new covariance representation or derivative formula.

Andrieu and Livingstone explicitly discuss the obstruction for three or more kernels in the [2019 preprint, Remark 3.3, p. 8](https://arxiv.org/pdf/1906.06197v1#page=8) and the [2021 article, Remark 6, p. 1964](https://discovery.ucl.ac.uk/id/eprint/10108137/1/Livingstone_20-AOS2008.pdf#page=7), where the extended comparison concerns two alternating kernels. Hu, Ma and Eun (2025) study a history-dependent target; Brown, Rosenthal and Zhou (2026) resolve questions on existence and agreement of Markov-chain central-limit-theorem variance formulas. These distinct works do not supply the phasewise ordering counterexample above. The examples concern the estimator averaging every individual update, not only observations after complete sweeps, and not a comparison of random and systematic scans.

## References

- F. Maire, R. Douc and J. Olsson, *Comparison of asymptotic variances of inhomogeneous Markov chains with application to Markov chain Monte Carlo methods*, Annals of Statistics 42(4) (2014), 1483–1510. [doi:10.1214/14-AOS1209](https://doi.org/10.1214/14-AOS1209); [arXiv:1307.3719v2](https://arxiv.org/abs/1307.3719v2) (2013).
- C. Andrieu, *A note on one of the Markov chain Monte Carlo novice's questions*, [arXiv:1504.03467v1](https://arxiv.org/abs/1504.03467v1) (2015).
- C. Andrieu, *On random- and systematic-scan samplers*, Biometrika 103(3) (2016), 719–726. [doi:10.1093/biomet/asw019](https://doi.org/10.1093/biomet/asw019).
- C. Andrieu and S. Livingstone, *Peskun–Tierney ordering for Markov chain and process Monte Carlo: beyond the reversible scenario*, [arXiv:1906.06197v1](https://arxiv.org/abs/1906.06197v1) (2019).
- C. Andrieu and S. Livingstone, *Peskun–Tierney ordering for Markovian Monte Carlo: beyond the reversible scenario*, Annals of Statistics 49(4) (2021), 1958–1981. [doi:10.1214/20-AOS2008](https://doi.org/10.1214/20-AOS2008).
- P. H. Peskun, *Optimum Monte-Carlo sampling using Markov chains*, Biometrika 60(3) (1973), 607–612. [doi:10.1093/biomet/60.3.607](https://doi.org/10.1093/biomet/60.3.607).
- L. Tierney, *A note on Metropolis–Hastings kernels for general state spaces*, Annals of Applied Probability 8(1) (1998), 1–9. [doi:10.1214/aoap/1027961031](https://doi.org/10.1214/aoap/1027961031).
- J. Hu, Y.-T. Ma and D. Y. Eun, *Beyond Self-Repellent Kernels: History-Driven Target Towards Efficient Nonlinear MCMC on General Graphs*, [arXiv:2505.18300v3](https://arxiv.org/abs/2505.18300v3) (2025).
- A. Brown, J. S. Rosenthal and Q. Zhou, *Markov Chain CLTs: Resolving Open Problems*, [arXiv:2609.07819v2](https://arxiv.org/abs/2609.07819v2) (2026).

## AI Usage

OpenAI Dot developed the counterexamples, checked the exact original question and related literature, and prepared the mathematical exposition.

## AI Reviewers

A separate OpenAI Dot reviewing instance independently verified the source versions, transition kernels and covariance calculations, both strict variance reversals, the positive definite perturbation, and the minimal state-space assertions. It also checked the closest prior results and scoped priority.
