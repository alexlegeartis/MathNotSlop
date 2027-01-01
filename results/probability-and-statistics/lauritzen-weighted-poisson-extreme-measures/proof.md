# Extreme points of the weighted Poisson sufficient-statistic model (1980)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 30 December 2026; revised 1 January 2027.

## Abstract

We prove that the two families of extreme measures listed by Steffen L. Lauritzen in 1980 exhaust the weighted Poisson sufficient-statistic model: the independent product laws with means $q^j$, $q\ge1$, and the laws conditioned on a fixed finite weighted total. The proof gives a uniform lattice local limit even for unbounded tilt parameters. It answers the question repeated in Example 9.20 of Lauritzen’s 1988 book.

Let $\Omega=\mathbb Z_{\ge0}^{\mathbb N}$ have its product sigma-field, with coordinates $X_j$, indexed from $j=1$. Put $T_n=\sum_{j=1}^n jX_j$. Lauritzen considers the independent product Poisson law $P_q$, with $X_j\sim\mathrm{Pois}(q^j)$, for $q>0$. These countable product laws exist by the product probability-measure theorem, since the Poisson masses sum to one by the exponential series. The finite conditional kernel given $T_n=t$ is

$$\begin{gathered}K_{n,t}(z)=\frac{\mathbf1_{\{\sum_{j=1}^n jz_j=t\}}}{C_n(t)\prod_{j=1}^n z_j!},\qquad C_n(t)=\sum_{\sum_{j=1}^n jz_j=t}\frac1{\prod_j z_j!}.\end{gathered}\tag{1}$$

The factor $q^t$ cancels in conditioning, so this is independent of $q$. The factorial weights follow from the independent Poisson masses in Lauritzen’s 1980 preprint [Lauritzen (1980), pp. 9–10](https://www.math.ku.dk/bibliotek/arkivet/preprints-fra-ims/1980/preprint_1980_-_no._7_lauritzen__steffen_l._-_examles_of_extreme_point_models_in_statistics.pdf); the abbreviated conditional formula on p. 10 omits them, although its multinomial normalization retains them. Write $K_{n,t}[x]$ for the marginal probability of the cylinder $[x]=\{X_1=x_1,\ldots,X_k=x_k\}$, where $k\le n$. Let $\mathcal M$ consist of all probability measures $P$ satisfying

$$P([x]\cap\{T_n=t\})=P(T_n=t)K_{n,t}[x]$$

for every such cylinder. Specifying this for $k=n$ is equivalent: the shorter-prefix event is the union of the finitely many full-prefix atoms of total $t$. If $P(T_n=t)=0$, both sides are zero. The normalization is positive for every $n\ge1,t\ge0$, since $(t,0,\ldots,0)$ lies in the fiber.

For $y\ge0$ an integer, define $E_y=\{\sum_{j\ge1}jX_j=y\}$ and $P^y=P_{1/2}(\,\cdot\mid E_y)$. Lauritzen reports that the $P_q$ for $q\ge1$ and the $P^y$ are extreme in $\mathcal M$, then asks:

> It is an open problem whether these are all the extreme points.
>
> Lauritzen (1980), [p. 10](https://www.math.ku.dk/bibliotek/arkivet/preprints-fra-ims/1980/preprint_1980_-_no._7_lauritzen__steffen_l._-_examles_of_extreme_point_models_in_statistics.pdf#page=13).

He repeats the question in his 1988 book [Lauritzen (1988), Chapter II, Example 9.20, p. 126](https://doi.org/10.1007/978-1-4612-1023-8).

**Theorem.** The list is exhaustive:

$$\operatorname{ext}\mathcal M=\{P_q:1\le q<\infty\}\cup\{P^y:y=0,1,2,\ldots\}.$$

The conditional law defining $P^y$ is independent of the choice of parameter $0<q<1$, and $P^0$ is the all-zero law.

**Proof.** Lauritzen established extremality of the listed measures [Lauritzen (1980), pp. 9–10](https://www.math.ku.dk/bibliotek/arkivet/preprints-fra-ims/1980/preprint_1980_-_no._7_lauritzen__steffen_l._-_examles_of_extreme_point_models_in_statistics.pdf); [Lauritzen (1988), Example 9.20, pp. 121–125](https://doi.org/10.1007/978-1-4612-1023-8). The zero path’s Dirac law is plainly extreme and obeys the kernels. Hence only exhaustion needs a new argument. The established boundary convergence of Lauritzen [Lauritzen (1980), §5, p. 19](https://www.math.ku.dk/bibliotek/arkivet/preprints-fra-ims/1980/preprint_1980_-_no._7_lauritzen__steffen_l._-_examles_of_extreme_point_models_in_statistics.pdf) reduces it to limits of finite conditional kernels. The obstacle is that the tilt parameter fitting a diverging integer total need not remain bounded. We therefore first obtain a local-limit estimate that works even for an arbitrarily rapidly growing positive tilt.

### Finite totals and boundary convergence

For $m\ge\max(1,y,k)$, the marginal $K_{m,y}[x]$ does not change as $m$ increases. In fact every vector of total $y$ has zero coordinates at indices greater than $y$, so extending the fiber simply appends zeros without changing its factorial weights.

For $0<q<1$, the events $\{T_n=y\}$ decrease when $n\ge y+1$, and their intersection is $E_y$. Indeed, an added nonzero coordinate would contribute at least $n+1>y$. Conversely any integer-valued nondecreasing sequence of partial sums with finite total $y$ eventually equals $y$; it is already constant after index $y$. For $n\ge1$,

$$P_q(T_n=y)=\exp\left(-\sum_{j=1}^n q^j\right)q^y C_n(y)\ge \exp\big(-1/(1-q)\big)\,q^y/y!>0.$$

Here the last lower bound just uses the atom $(y,0,\ldots,0)$. Continuity of a probability measure on decreasing measurable events shows $P_q(E_y)>0$. For fixed $[x]$, the exact conditional formula gives $P_q([x]\cap\{T_n=y\})=P_q(T_n=y)K_{n,y}[x]$. Passing to the decreasing-event limit and using stabilization, we obtain

$$P_q([x]\mid E_y)=K_{m,y}[x],\qquad m=\max(1,y,k).\tag{2}$$

Thus all subcritical $q$ give the same conditional measure, since finite cylinders generate the product sigma-field. And $E_0$ contains only the all-zero configuration, giving the assertion about $P^0$.

The conditional kernels satisfy the hypotheses of Lauritzen’s general boundary theorem [Lauritzen (1980), §5, pp. 17–19](https://www.math.ku.dk/bibliotek/arkivet/preprints-fra-ims/1980/preprint_1980_-_no._7_lauritzen__steffen_l._-_examles_of_extreme_point_models_in_statistics.pdf). The prefix and statistic spaces are countable discrete Polish spaces; the coordinate projections and statistic maps are continuous, the statistic maps are surjective because the first coordinate has weight one, and the natural indices form a cofinal sequence. Kernels on the discrete statistic spaces are continuous in the weak topology, and each is supported on its own statistic fiber. If a length-$m$ fiber is conditioned on its last $m-n$ coordinates, the remaining total is determined, and its factorial weight splits into the last-coordinate factor and the weight of the length-$n$ fiber. The remaining law is exactly $K_{n,T_n}$. Averaging over the possible suffixes gives projective consistency. The projective limit is the space $\Omega$ above. The established boundary convergence says that for extreme $P\in\mathcal M$, on a set of full $P$-probability,

$$K_{n,T_n}[x]\longrightarrow P([x])\tag{3}$$

for every fixed finite cylinder; the countably many cylinders may be taken simultaneously. Fix one such path. The nondecreasing integer sequence $T_n$ either becomes constant, or diverges. In the first case (2)–(3) give $P=P^y$. We now deal with the divergent case.

### Uniform local limit

For fixed $h\ge0$, let $Z_j$, $h<j\le n$, be independent Poisson variables of means $q^j$. The tilt $q=q_n>0$ may vary with $n$. Define

$$S_{n,h}=\sum_{j=h+1}^n jZ_j,\qquad M_p=\sum_{j=h+1}^n j^p q^j,\quad M=M_1,\quad V=M_2,\quad\sigma=\sqrt V.$$

When a full sum is intended, write $M_p^0=\sum_{j=1}^n j^p q^j$. We prove that, whenever $n\to\infty$ and $M_1^0\to\infty$,

$$\sup_{t\in\mathbb Z}\left|\sigma\Pr(S_{n,h}=t)-\varphi((t-M)/\sigma)\right|\longrightarrow0,\qquad \varphi(v)=\frac{e^{-v^2/2}}{\sqrt{2\pi}}.\tag{4}$$

**Effective block and moments.** Let $m$ be the largest integer $0\le j\le n$ with $q^j\ge1/2$. This identifies a block of consecutive frequencies carrying a definite amount of Poisson intensity, instead of guessing the size of the tilt. For $q\ge1$ we have $m=n$. For $0<q<1$, $m\to\infty$ along any sequence satisfying our hypothesis: if $m<k\le n$, then $q^k<1/2$, and Bernoulli's inequality $q^k\ge1-k(1-q)$ gives $1-q>1/(2k)$. This bounds $M_1^0$ by $(1-q)^{-2}<4k^2$ for fixed $k$, contradicting divergence.

The effective block controls the moments in both regimes. For $j\le m$, $q^j\ge1/2$; once $m\ge2h$, summing over $m/2<j\le m$ gives $V\ge m^3/16$. For $q\le1$, we have $M_p^0\le n^{p+1}$ directly. If $m<n$, then $(1-q)^{-1}<2(m+1)\le4m$ for $m\ge1$. The finite sums satisfy

$$(1-q)M_0^0\le1,\qquad (1-q)M_{p+1}^0\le(p+1)M_p^0\quad(p=0,1,2).\tag{5}$$

To see the second inequality, shift the sum by one index and include the nonnegative boundary term:

$$(1-q)M_{p+1}^0+n^{p+1}q^{n+1}=\sum_{j=1}^n\big(j^{p+1}-(j-1)^{p+1}\big)q^j\le(p+1)M_p^0.$$

The first follows from the telescoping geometric sum. Consequently, for $q\le1$, $V\le128m^3$ and $M_3\le1536m^4$, whether $m=n$ or $m<n$. For $q\ge1$, $M_3\le nV$ and $V\le n^3q^n$. In either case,

$$\sigma/m\longrightarrow\infty,\qquad M_3/\sigma^3\longrightarrow0.\tag{6}$$

In particular these bounds hold when the sequence alternates between the two regimes: $\sigma/m\ge\sqrt m/4$ and $M_3/\sigma^3\le98304/\sqrt m$ eventually.

**Fourier estimate.** The centered characteristic function is

$$\Psi(u)=\exp\left[\sum_{j=h+1}^n q^j(e^{iju}-1-iju)\right],\qquad |\Psi(u)|=e^{-A(u)},\quad A(u)=\sum_{j=h+1}^n q^j(1-\cos ju).$$

The Taylor remainder bound $|e^{iz}-1-iz+z^2/2|\le C|z|^3$ for real $z$ holds near zero by Taylor's theorem and outside $[-1,1]$ by the triangle inequality. Hence (6) gives $\Psi(v/\sigma)\to e^{-v^2/2}$ at every fixed real $v$. To obtain (4), we need integrated convergence, not only pointwise convergence. For $|u|\le\pi$ use $1-\cos u\ge c_0u^2$, where $c_0=2/\pi^2$.

On $|u|\le1/m$, apply this estimate to the first $m$ frequencies. For $q\le1$ their contribution to the variance is at least $m^3/16\ge V/2048$, and for $q\ge1$ they include the whole sum. Therefore

$$A(u)\ge(c_0/2048)Vu^2\qquad (|u|\le1/m).\tag{7}$$

For outer frequencies $1/m\le|u|\le\pi$ we need a uniform bound without assuming that $u$ stays away from near-periodic peaks. Choose the integer $d=\lceil1/(4|u|)\rceil$. Then $d\le m/4+1$ and $1/4\le d|u|\le\pi$: if $|u|\ge1/4$ then $d=1$, and otherwise $d|u|\le1/4+|u|<1/2$. For every pair of indices $j,j-d$ in the block $h<j\le m$, the triangle inequality on the unit circle implies

$$1-\cos(du)\le2\{(1-\cos(ju))+(1-\cos((j-d)u))\}.$$

There are $m-h-d\ge m/2$ such pairs once $m\ge8(h+1)$, and each summand occurs at most twice. Since $1-\cos(du)\ge c_0/16$ and $q^j\ge1/2$ in the block, summing gives

$$A(u)\ge c m,\qquad c=c_0/256.\tag{8}$$

Thus, for $q\le1$, the scaled integral over outer frequencies is at most $2\pi\sigma e^{-cm}$, which tends to zero by $\sigma\le12m^2$. For unbounded $q\ge1$, this alone is insufficient, because $\sigma$ may be enormous relative to $n$. The last two frequencies are consecutive and give the missing extra suppression. The same triangle inequality for $j=n$ and $j-d=n-1$ yields

$$A(u)\ge(c_0/2)q^{n-1}u^2.$$

Here $m=n$. Together with (8) and $|u|\ge1/n$, this gives $A(u)\ge c\max(n,b)$ with $b=q^{n-1}/n^2$. Since $n\ge2$, the bound $V\le n^3q^n$ gives $\sigma\le n^2q^{n-1}=n^4b$. Consequently

$$\sigma e^{-c\max(n,b)}\le n^4 e^{-cn/2}\,b e^{-cb/2}\le (2/c)n^4e^{-cn/2}\longrightarrow0.$$

The last inequality follows from $s\le e^s$ for $s\ge0$. This estimate is uniform over all $q\ge1$ and eliminates any restriction on its growth.

By (6)–(7), the functions $\Psi(v/\sigma)$ restricted to $|v|\le\sigma/m$ converge in $L^1(\mathbb R)$ to $e^{-v^2/2}$ by domination with $e^{-(c_0/2048)v^2}$. The outer bounds show that extending the interval to $|v|\le\pi\sigma$ changes the $L^1$ norm by a quantity tending to zero. Thus

$$\int_{\mathbb R}|\Psi(v/\sigma)\mathbf1_{\{|v|\le\pi\sigma\}}-e^{-v^2/2}|\,dv\longrightarrow0.\tag{9}$$

Classical integer Fourier inversion [Duke STA 205 (2008), p. 3](https://www2.stat.duke.edu/courses/Spring08/sta205/lec/s06wk09.pdf) applies to the sum of independent integer-valued variables $jZ_j$. Their individual probability masses are $e^{-q^j}(q^j)^a/a!$, summing to one, and their characteristic functions are $\exp(q^j(e^{iju}-1))$ by the exponential series. Multiplication and a change of variable $v=\sigma u$ yield

$$\sigma\Pr(S_{n,h}=t)=\frac1{2\pi}\int_{-\pi\sigma}^{\pi\sigma}\Psi(v/\sigma)e^{-iv(t-M)/\sigma}\,dv.$$

The Gaussian Fourier identity [Duke STA 205 (2008), p. 3, Eqs. (1) and (3)](https://www2.stat.duke.edu/courses/Spring08/sta205/lec/s06wk09.pdf) gives the same integral with $e^{-v^2/2}$ over the whole line for $\varphi((t-M)/\sigma)$. Their difference in absolute value is bounded by $1/(2\pi)$ times (9), independently of the integer $t$. This proves (4).

### Dividing out the tilt

Let $t_n\to\infty$ be a sequence of nonnegative integers. For all sufficiently large $n$, there is a unique $q_n>0$ satisfying $\sum_{j=1}^n jq_n^j=t_n$, by continuity and strict increase from zero to infinity. For a fixed cylinder $[x]$ of length $k$, put $s=\sum_{j=1}^k jx_j$. Splitting the factorial weight between the first $k$ terms and the remaining terms, or simply conditioning the independent tilted product, gives the exact identity

$$K_{n,t_n}[x]=\prod_{j=1}^k\left(e^{-q_n^j}\frac{q_n^{jx_j}}{x_j!}\right)\frac{\Pr(S_{n,k}=t_n-s)}{\Pr(S_{n,0}=t_n)}.\tag{10}$$

Its denominator is positive because the coordinate of weight one can attain any total. We now show that the quotient tends to one. The deleted prefix has mean and variance bounded respectively by constants times $k^2\max(1,q_n^k)$ and $k^3\max(1,q_n^k)$. When $q_n\le1$ these are bounded while $\sigma_{n,0}\to\infty$. When $q_n\ge1$, $\sigma_{n,0}\ge n q_n^{n/2}$; for $n\ge2k$, the deleted mean is negligible relative to $\sigma_{n,0}$ and the deleted variance relative to $\sigma_{n,0}^2$. Hence

$$\sigma_{n,k}/\sigma_{n,0}\to1,\qquad \frac{t_n-s-M_{n,k}}{\sigma_{n,k}}\to0.$$

The full mean equals $t_n$. Applying (4) to both probabilities, both scaled masses tend to $\varphi(0)>0$, so their unscaled ratio tends to one, as required.

Finally apply (10) to the path chosen in (3) with $t_n=T_n\to\infty$. The product Poisson prefix atom at parameter $q_n$ converges to $P([x])$ for every fixed $x$. At least one first-coordinate atom has positive probability under $P$ because the first-coordinate values form a countable partition of $\Omega$. If $q_n$ were unbounded, a subsequence would go to infinity, along which every first-coordinate Poisson atom $e^{-q_n}q_n^a/a!$ would tend to zero. This contradicts the positive atom. Thus the parameters are eventually bounded and have a convergent subsequence $q_{n_i}\to\theta\ge0$. If $\theta<1$, their full means would be bounded by $(1-q_{n_i})^{-2}$ along that subsequence, contradicting $t_{n_i}\to\infty$. So $\theta\ge1$. By continuity of the finite Poisson product probabilities in (10), $P([x])=P_\theta([x])$ for every cylinder. Cylinder uniqueness identifies $P=P_\theta$.

This completes the exhaustion. Together with the established extremality and (2), it proves the theorem. □

## Related work

Lauritzen’s 1988 account [Lauritzen (1988), Example 9.20, pp. 121–126](https://doi.org/10.1007/978-1-4612-1023-8) credits a coupling of J. W. Pitman at $q=1$ and an idea of D. Aldous for $q>1$. Diaconis and Freedman [Diaconis–Freedman (1982), Theorem 1.1 and Examples 2.5–2.6](https://www.stat.berkeley.edu/~aldous/206-Exch/Papers/diaconis_freedman_PES.pdf) give a related boundary framework including an unweighted Poisson example with means proportional to fixed intensities. Jensen’s uniform saddlepoint work [Jensen (1988)](https://doi.org/10.2307/1427038) and the Jensen–Johansson analysis of the Yule pure-birth model [Jensen–Johansson (1990)](https://doi.org/10.1016/0304-4149(90)90042-Q) provide related analytic techniques; Lauritzen suggests the latter approach on p. 126 of his book. The contribution here is the missing exhaustion for weights $j$ and means $q^j$, with a uniform local limit permitting unbounded tilts, not a new general boundary theorem or a classification for arbitrary weights.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/ff051c87806127df164e2061d043a4c2088cedab/results/probability-and-statistics/lauritzen-weighted-poisson-extreme-measures/lean) verifies the classification of actual probability measures on $\Omega$, the uniform local limit for arbitrary positive tilts and diverging full means, the tilt ratio, and the finite-total conditional law. The five explicit established inputs are countable product existence, Lauritzen’s boundary convergence and listed extremality, integer inversion, and the Gaussian Fourier integral. [Mathlib’s product construction](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Probability/ProductMeasure.lean#L358) and [Gaussian integral](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Gaussian/FourierTransform.lean#L200) establish the first and last. [Tau Ceti’s integer-sum Fourier inversion](https://github.com/TauCetiProject/TauCeti/blob/0d9f1dddd74ad52e0e4d1e11e39309eb961f8569/TauCeti/Probability/Independence/IntInversion.lean#L51) (27 November 2026) covers integer inversion; its [i.i.d. lattice local limit](https://github.com/TauCetiProject/TauCeti/blob/b6c2850491d06e718c80425ab2e156d2f2f1d1d8/TauCeti/Probability/LocalLimit/Lattice/Basic.lean#L218) and [conditioned-sum ratio theorem](https://github.com/TauCetiProject/TauCeti/blob/b6c2850491d06e718c80425ab2e156d2f2f1d1d8/TauCeti/Probability/LocalLimit/ConditionedSum.lean#L155) concern identical summand laws, not this weighted triangular array. Those earlier results are not imported. All thirty-one modules were independently replayed; the fourteen reported axiom checks use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the proof, checked source formulations, and prepared the matched formalization.

## AI Reviewers

Separate AI reviewers checked sources, proof and formal coverage, replaying all thirty-one modules. This is not human peer review.

## Revision history

The revision replaces the [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/probability-and-statistics/lauritzen-weighted-poisson-extreme-measures/note.pdf)’s boundary and known-extremality arguments by Lauritzen’s established results, uses an effective block and frequency pairs for the local limit, and records formal coverage. The theorem is unchanged.

## References

- Persi Diaconis and David Freedman. [Partial exchangeability and sufficiency](https://www.stat.berkeley.edu/~aldous/206-Exch/Papers/diaconis_freedman_PES.pdf). Technical Report 190, Department of Statistics, Stanford University, 1982.
- Duke University, STA 205. [Fourier transforms of measures](https://www2.stat.duke.edu/courses/Spring08/sta205/lec/s06wk09.pdf). Week 9 lecture notes, 2008.
- J. L. Jensen. Uniform saddlepoint approximations. *Advances in Applied Probability*, 20(3):622–634, 1988. [doi:10.2307/1427038](https://doi.org/10.2307/1427038).
- Jens L. Jensen and Björn Johansson. The extremal family generated by the Yule process. *Stochastic Processes and their Applications*, 36(1):59–76, 1990. [doi:10.1016/0304-4149(90)90042-Q](https://doi.org/10.1016/0304-4149(90)90042-Q).
- Steffen L. Lauritzen. [Examples of extreme point models in statistics](https://www.math.ku.dk/bibliotek/arkivet/preprints-fra-ims/1980/preprint_1980_-_no._7_lauritzen__steffen_l._-_examles_of_extreme_point_models_in_statistics.pdf). Technical Report 7, Institute of Mathematical Statistics, University of Copenhagen, 1980.
- Steffen L. Lauritzen. *Extremal families and systems of sufficient statistics*, volume 49 of Lecture Notes in Statistics. Springer, New York, 1988. [doi:10.1007/978-1-4612-1023-8](https://doi.org/10.1007/978-1-4612-1023-8).
