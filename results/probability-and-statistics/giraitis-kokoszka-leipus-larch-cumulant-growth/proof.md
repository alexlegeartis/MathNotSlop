# Failure of the long-memory fourth-cumulant bound for LARCH squares (2001)

Alexey Kravatskiy

Research led by OpenAI Dot

First published 29 December 2026; revised 31 December 2026

## Abstract

We disprove a conjecture of Giraitis, Kokoszka and Leipus (2001) on the fourth cumulants of squared linear ARCH returns. For every memory parameter $0<d<1/2$, Gaussian innovations and arbitrarily small positive lag coefficients give a process with the established long-memory covariance and fractional Brownian functional limit, but its absolute fourth-cumulant sum over two lags is bounded below by a positive multiple of $N^{4d}$, not $O(N^{2d})$. A connected Gaussian pairing yields the two long-memory tails, even for four distinct times.

In the linear ARCH (LARCH) model the stationary causal return process is

$$R_t=\epsilon_t\sigma_t,\qquad \sigma_t=\alpha+\sum_{j\ge1}b_jR_{t-j},\qquad t\in\mathbb Z,$$

where the $\epsilon_t$ are independent, identically distributed, centered and of unit variance, $\alpha\ne0$, and the square-summable lag coefficients satisfy $b_j\sim c j^{d-1}$, $0<d<1/2$, $c\ne0$. Put $Y_t=R_t^2-\mathbb E R_t^2$. The covariance asymptotic and the fractional Brownian functional limit of $Y_t$ hold under a suitable smallness hypothesis. [Giraitis, Kokoszka and Leipus (2001), Assumption 3.1 and Example 3.2, p.1042](https://www.long-memory.com/returns/GiraitisKokoszkaLeipus2001.pdf#page=11) conjectured the additional condition (3.4):

> Does the squared long-memory LARCH process satisfy
>
> $$\sup_{h\in\mathbb Z}\sum_{r,s=-N}^{N}|\operatorname{Cum}(Y_h,Y_r,Y_s,Y_0)|=O(N^{2d})?\tag{Q}$$
>
> Giraitis, Kokoszka and Leipus (2001), Example 3.2 and (3.4), p.1042 (paraphrased).

[Giraitis et al. (2003), (3.7), (3.33), (3.35)–(3.37), pp.272,277–278](https://www.gillesteyssiere.net/papers/gklt_joe.pdf#page=14) posed the same question with the explicit Gaussian hypothesis $7(\mathbb E\epsilon_0^4)^{1/2}\sum_jb_j^2<1$. [Berkes et al. (2006), Assumption 2.2, (2.10), Example 3.3](https://arxiv.org/pdf/math/0607803v1#page=12) reposed it in terms of the Hurst parameter $H=1/2+d$.

**Theorem 1.** Fix $0<d<1/2$ and let $b_j=cj^{d-1}$ ($j\ge1$), where $c>0$ and $b=\sum_{j\ge1}b_j^2<1/100$. Such $c$ may be taken arbitrarily small. There is a stationary causal LARCH process with intercept 1 and independent standard Gaussian innovations for which $\mathbb E|R_t|^8<\infty$ and

$$\operatorname{Cov}(Y_0,Y_k)\sim C_0 k^{2d-1},\qquad N^{-1/2-d}\sum_{j=1}^{\lfloor Nt\rfloor}Y_j\ \Longrightarrow\ c_d W_{1/2+d}(t)$$

in $D[0,1]$, with $C_0,c_d>0$ and standard fractional Brownian motion $W_{1/2+d}$. Nevertheless, with $B(u)=\sum_{i\ge1}b_i b_{u+i}$,

$$\operatorname{Cum}(Y_0,Y_h,Y_r,Y_s)\ge 4b_h^2B(r)B(s)\quad(h\ge1,\ r,s\ge0).\tag{1}$$

For every integer $N\ge8$,

$$\sum_{\substack{-N\le r,s\le N\\0,1,r,s\ \text{distinct}}}|\operatorname{Cum}(Y_1,Y_r,Y_s,Y_0)|\ge\frac{c^2}{16}\big(c^2 2^{d-1}\big)^2N^{4d}.\tag{2}$$

In particular, (Q) fails even at the fixed lag $h=1$.

The square of a return at time $h$ contains a monomial using two past innovations, both reached through time zero. We pair each with one of the two remaining squares. The two past times can then be summed independently, producing the product of convolutions in (1).

**Proof.** *The stationary model and its moments.* The weights are square summable since $2d-2<-1$; their squared sum scales as $c^2$, so every positive upper bound on $c$ allows the required choice. Start with the countable product of standard normal probability measures on $\mathbb R^{\mathbb Z}$. By [Giraitis, Robinson and Surgailis (2000), Theorem 2.1, (2.1), pp.1004–1005](https://doi.org/10.1214/aoap/1019487516), the solution exists, is strictly stationary and causal, and has the orthogonal Volterra expansion

$$R_t=\sum_{m=0}^\infty P_{t,m},\qquad P_{t,m}=\sum_{j_1,\ldots,j_m\ge1}b_{j_1}\cdots b_{j_m}\epsilon_t\epsilon_{t-j_1}\cdots\epsilon_{t-j_1-\cdots-j_m}.\tag{3}$$

Let $R^{[K]}_t$ be (3) restricted to $0\le m\le K$ and $1\le j_1,\ldots,j_m\le K$, a finite polynomial with nonnegative coefficients. It converges in $L^2$: the times in each path strictly decrease, distinct paths have distinct sets of times, and the corresponding square-free monomials are orthonormal. In particular, the squared coefficient norm at fixed order $m$ in the truncated expansion is $\big(\sum_{j=1}^K b_j^2\big)^m\le b^m$. The orthogonal expansion thus exhausts the stationary solution as the cutoff tends to infinity.

For the required moment control, apply [Nelson's Gaussian hypercontractive inequality](https://doi.org/10.1016/0022-1236(73)90025-6), with exponent $p=10$, to the homogeneous Gaussian chaos of order $m+1$ in each truncation. Its $L^{10}$ norm is at most

$$3^{m+1}b^{m/2}\le3\,(1/2)^m,$$

since $b<1/100$. The triangle inequality gives $\|R_t^{[K]}\|_{10}\le6$, uniformly in $K$. Fatou's lemma applied along an almost surely converging subsequence of the $L^2$-convergent truncations gives $\|R_t\|_{10}\le6$. If $U_K=R_t^{[K]}-R_t$ and $M_q=\mathbb E|U_K|^q$, then $M_{10}$ is uniformly bounded and $M_2\to0$. Cauchy–Schwarz twice gives

$$M_6\le M_2^{1/2}M_{10}^{1/2},\qquad M_8\le M_6^{1/2}M_{10}^{1/2}.$$

Hence $R_t^{[K]}\to R_t$ in $L^8$. The squares, and therefore the centered squares, converge in $L^4$ by Hölder's inequality. Stationarity of the centered squares follows from stationarity of $R_t$; the causal recurrence is that of the cited Volterra solution.

The already established covariance and full functional limit for the squared process follow directly from [Giraitis et al. (2000), Theorems 2.2–2.3, (2.8)–(2.12), p.117](https://www.long-memory.com/returns/Giraitis-etal2000.pdf#page=5) with $\alpha=1$ and the given power weights: the required Gaussian threshold is $7\sqrt{3}\,b<1$. Those theorems do not require (Q). In particular $C_0,c_d$ are positive and $H=1/2+d$ as stated.

*Nonnegative connected Gaussian diagrams.* For four variables in $L^4$, the joint fourth cumulant is given by

$$\operatorname{Cum}(X_1,\ldots,X_4)=\sum_{\pi\in\mathcal P(\{1,2,3,4\})}(-1)^{|\pi|-1}(|\pi|-1)!\prod_{A\in\pi}\mathbb E\prod_{a\in A}X_a.\tag{4}$$

This expression is multilinear and jointly continuous for $L^4$ convergence, by Hölder and telescoping the products. It also agrees with the centered fourth moment minus the three products of covariances, so is invariant under adding constants to any variable.

When each $X_a$ is a monomial in independent standard Gaussian variables, label the individual factors, even if they have the same time index. By Wick's formula, each equal-time pairing of these factors contributes one and all other pairings vanish. Link the four groups whenever two factors from different groups are paired. The connected-product cumulant formula of [Leonov and Shiryaev (1959), formula (IV.d)](https://doi.org/10.1137/1104031) selects exactly the pairings whose induced graph is connected. Indeed, if the pairing has component partition $\tau$, its coefficient in (4) is $\sum_{\pi\ge\tau}(-1)^{|\pi|-1}(|\pi|-1)!$. For $j=|\tau|$ this is $\sum_{k=1}^j S(j,k)(-1)^{k-1}(k-1)!$, with $S(j,k)$ the Stirling numbers of the second kind. The exponential generating function is $\log(1+(e^x-1))=x$, so the coefficient is one for a single component and zero otherwise.

Thus each cumulant of four polynomials with nonnegative coefficients is a nonnegative sum of the weighted connected pairings. We keep the individual terms of polynomial products separately indexed, including identical monomials with different origins. This permits us to retain selected contributions without double counting or cancellation.

*The two tails.* Put $Z_t^{[K]}=(R_t^{[K]})^2$. Fix integers $h\ge1$, $r,s\ge0$, and positive integers $i,j$. For large $K$, the following monomials occur in the indicated four labeled groups of the ordered square expansion of (3):

| Group | Monomial | Coefficient |
|---|---|---|
| A (0) | $\epsilon_0^2$ | $1$ |
| B ($h$) | $\epsilon_h^2\epsilon_0^2\epsilon_{-i}\epsilon_{-j}$ | $b_h^2b_i b_j$ |
| C ($r$) | $\epsilon_r^2\epsilon_{-i}$ | $2b_{r+i}$ |
| D ($s$) | $\epsilon_s^2\epsilon_{-j}$ | $2b_{s+j}$ |

Group B uses the ordered paths $h\to0\to-i$ and $h\to0\to-j$. In group C, the zeroth term and one-step path $r\to-i$ can be taken in either order; likewise in D. We exhibit one pairing. Join A's two time-zero factors to B's two time-zero factors; pair B's two time-$h$ factors with each other; join its designated $-i$ factor to C and its designated $-j$ factor to D; and pair the two current-time factors within each of C and D. All pairs have equal time, and the graph contains the edges A–B, B–C and B–D. It is connected even if $i=j$ or some group times coincide, because factor labels remain distinct.

Each ordered choice $(i,j)$ and each of the two orders in C and D gives a different choice of indexed terms: the two separate paths of B recover $i,j$, and the path lengths of C and D recover their orders. This is still true if $i=j$. Consequently these contributions alone give

$$\operatorname{Cum}(Z_0^{[K]},Z_h^{[K]},Z_r^{[K]},Z_s^{[K]})\ge 4b_h^2\left(\sum_{i=1}^{M}b_i b_{r+i}\right)\left(\sum_{j=1}^{M}b_j b_{s+j}\right)$$

whenever the cutoff is large enough to contain these finitely many paths, for any fixed $M$. The limit $K\to\infty$ preserves this inequality by $L^4$ continuity of the cumulants, and centering does not change it. Then let $M\to\infty$; the convolution is finite by Cauchy–Schwarz and its partial sums increase. This proves (1).

*The lag sum.* For $1\le u\le N$, retain just the first $N$ terms of $B(u)$. Since $d-1<0$, each satisfies $b_i b_{u+i}\ge c^2 N^{d-1}(2N)^{d-1}$, giving

$$B(u)\ge c^2 2^{d-1}N^{2d-1}.\tag{5}$$

Put $M=\lfloor N/4\rfloor$ with $N\ge8$, so $M\ge N/8$. Choose $M<r\le2M$ and $2M<s\le3M$. All four times $0,1,r,s$ are distinct, and $r,s\le N$. By (1) and (5), using $b_1=c$, the absolute cumulant at each such pair is at least $4c^2(c^2 2^{d-1})^2N^{4d-2}$. There are $M^2\ge N^2/64$ pairs. This proves (2). Dividing by $N^{2d}$ leaves a lower bound tending to infinity because $d>0$, contradicting (Q). $\square$

## Related Work

The orthogonal Volterra expansion and diagram analysis of moments were developed in [Giraitis–Robinson–Surgailis (2000)](https://doi.org/10.1214/aoap/1019487516). The covariance and fractional Brownian limit in the present model are established in [Giraitis et al. (2000)](https://doi.org/10.1023/A:1009951213271) and [Giraitis–Robinson–Surgailis (2000)](https://doi.org/10.1214/aoap/1019487516); the two separate tails of the connected four-group pairing are the reason the additional fourth-cumulant condition fails.

The [corrigendum (2005)](https://doi.org/10.1016/j.jeconom.2004.08.001) concerns steps of the proof of the covariance estimator, not the LARCH question. The [2006 reprise](https://arxiv.org/pdf/math/0607803v1#page=12) cites subsequent limit theory of [Berkes and Horváth (2003)](https://doi.org/10.1214/aoap/1050689598) and [Giraitis et al. (2004)](https://doi.org/10.1093/jjfinec/nbh008), while still specifying the open cumulant condition. [Berkes et al. (2005), (1.14)](https://www.stat.colostate.edu/~piotr/q8.pdf#page=3) impose a related bound with $|h|\le q(N)$ and $q(N)\to\infty$ in a theorem on the Bartlett estimator; (2) also excludes that particular assumption for our example. No failure of any of these conditional theorems under their stated hypotheses is asserted, and no matching upper exponent is claimed.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/41307edba01c74ba2a4f5ca4311842231616b68b/results/probability-and-statistics/giraitis-kokoszka-leipus-larch-cumulant-growth/lean) verifies the theorem on an actual product probability space, with the specified recurrence, stationarity, eighth moment, two-tail estimate, distinct-time growth and failure of (Q), using five explicit established inputs: countable products of the standard normal law with its ordinary moments; the existence and $L^2$ Volterra expansion [Giraitis–Robinson–Surgailis, Theorem 2.1](https://doi.org/10.1214/aoap/1019487516); the covariance and functional limits [Giraitis et al., Theorems 2.2–2.3](https://doi.org/10.1023/A:1009951213271); [Nelson's homogeneous-chaos bound](https://doi.org/10.1016/0022-1236(73)90025-6) at $p=10$; and the [connected Gaussian polynomial cumulant identity](https://doi.org/10.1137/1104031). Their applicability is described in the proof. The functional limit is represented by weak convergence of the continuous linear interpolations against all bounded continuous functions, together with vanishing maximum jumps in probability. The usual equivalence with the $D[0,1]$ limit to continuous fractional Brownian paths is part of the cited functional-limit input, not a separate formalization of the Skorokhod topology. The causal recurrence and stationarity are represented directly; conditional-variance and martingale-difference identities are standard consequences, not separate verified conclusions. The selected pairing, its multiplicities, convergence and quantitative lower bounds are checked, not assumed. All thirteen modules were independently replayed with Lean 4.33.1 and Mathlib.

## AI Usage

OpenAI Dot identified the question, developed the connected-pairing counterexample and formalized the argument.

## AI Reviewers

Separate AI research and formalization reviewers checked the source, mathematical proof, exact scope and the use of the established inputs. The independent Lean replay checked all thirteen modules and their reported axioms.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/probability-and-statistics/giraitis-kokoszka-leipus-larch-cumulant-growth/note.pdf) used a direct $L^8$ chaos convergence proof and asymptotic lag intervals. This revision uses uniform $L^{10}$ bounds with moment interpolation, the explicit finite lag rectangle and the full prior functional limit, matching the independently checked proof. The counterexample and historical scope are unchanged.

## References

1. István Berkes and Lajos Horváth. Asymptotic results for long memory LARCH sequences. *Annals of Applied Probability*, 13(2):641–668, 2003. [doi:10.1214/aoap/1050689598](https://doi.org/10.1214/aoap/1050689598)
2. István Berkes, Lajos Horváth, Piotr Kokoszka, and Qi-Man Shao. [Almost sure convergence of the Bartlett estimator](https://www.stat.colostate.edu/~piotr/q8.pdf). *Periodica Mathematica Hungarica*, 51(1):11–25, 2005.
3. István Berkes, Lajos Horváth, Piotr Kokoszka, and Qi-Man Shao. On discriminating between long-range dependence and changes in mean. *Annals of Statistics*, 34(3):1140–1165, 2006. [doi:10.1214/009053606000000254](https://doi.org/10.1214/009053606000000254) [arXiv:math/0607803v1](https://arxiv.org/abs/math/0607803v1)
4. Liudas Giraitis, Piotr Kokoszka, and Remigijus Leipus. Testing for long memory in the presence of a general trend. *Journal of Applied Probability*, 38(4):1033–1054, 2001. [doi:10.1239/jap/1011994190](https://doi.org/10.1239/jap/1011994190)
5. Liudas Giraitis, Piotr Kokoszka, Remigijus Leipus, and Gilles Teyssière. Semiparametric estimation of the intensity of long memory in conditional heteroskedasticity. *Statistical Inference for Stochastic Processes*, 3(1):113–128, 2000. [doi:10.1023/A:1009951213271](https://doi.org/10.1023/A:1009951213271)
6. Liudas Giraitis, Piotr Kokoszka, Remigijus Leipus, and Gilles Teyssière. Rescaled variance and related tests for long memory in volatility and levels. *Journal of Econometrics*, 112(2):265–294, 2003. [doi:10.1016/S0304-4076(02)00197-5](https://doi.org/10.1016/S0304-4076(02)00197-5)
7. Liudas Giraitis, Piotr Kokoszka, Remigijus Leipus, and Gilles Teyssière. Corrigendum to Rescaled variance and related tests for long memory in volatility and levels. *Journal of Econometrics*, 126(2):571–572, 2005. [doi:10.1016/j.jeconom.2004.08.001](https://doi.org/10.1016/j.jeconom.2004.08.001)
8. Liudas Giraitis, Remigijus Leipus, Peter M. Robinson, and Donatas Surgailis. LARCH, leverage, and long memory. *Journal of Financial Econometrics*, 2(2):177–210, 2004. [doi:10.1093/jjfinec/nbh008](https://doi.org/10.1093/jjfinec/nbh008)
9. Liudas Giraitis, Peter M. Robinson, and Donatas Surgailis. A model for long memory conditional heteroscedasticity. *Annals of Applied Probability*, 10(3):1002–1024, 2000. [doi:10.1214/aoap/1019487516](https://doi.org/10.1214/aoap/1019487516)
10. V. P. Leonov and A. N. Shiryaev. On a method of calculation of semi-invariants. *Theory of Probability and Its Applications*, 4(3):319–329, 1959. [doi:10.1137/1104031](https://doi.org/10.1137/1104031)
11. Edward Nelson. The free Markoff field. *Journal of Functional Analysis*, 12(2):211–227, 1973. [doi:10.1016/0022-1236(73)90025-6](https://doi.org/10.1016/0022-1236(73)90025-6)
