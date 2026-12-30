# Extreme points of the weighted Poisson sufficient-statistic model (1980)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

30 December 2026.

## Abstract

Let $X_i$ be independent Poisson variables of means $\theta^i$, and prescribe, for each finite prefix, their conditional distribution given the weighted statistic $T_n=\sum_{i=1}^n iX_i$. We prove that the extreme laws of the resulting convex family are precisely the product Poisson laws with $\theta\geq1$ and the laws obtained by conditioning on any fixed finite value of $\sum_{i\geq1}iX_i$. These families were already proved to consist of extreme points by Lauritzen, who asked whether any additional extreme points exist. A uniform lattice local-limit theorem for weighted Poisson sums, valid even when the exponential-tilt parameter diverges, gives the missing exhaustion.

## The question and the classification
In his 1980 preprint [Lauritzen (1980)](https://www.math.ku.dk/bibliotek/arkivet/preprints-fra-ims/1980/preprint_1980_-_no._7_lauritzen__steffen_l._-_examles_of_extreme_point_models_in_statistics.pdf#page=13) (pp. 9–10), Lauritzen considers independent Poisson variables $X_i$ of means $\theta^i$, with $T_n=\sum_{i=1}^n iX_i$ as sufficient statistic. He identifies two families of extreme points and asks, on p. 10, “It is an open problem whether these are all the extreme points.” The question appears again in his 1988 monograph [Lauritzen (1988)](https://link.springer.com/content/pdf/10.1007/978-1-4612-1023-8_2.pdf#page=105) (Chapter II, Example 9.20, p. 126).

On $\Omega=\mathbb Z_{\geq0}^{\mathbb N}$ with its product sigma-field, put
$$
  K_{n,t}(x)=
   \frac{\mathbf 1_{\{\sum_{i=1}^n ix_i=t\}}}
   {C_n(t)\prod_{i=1}^n x_i!},
  \qquad
  C_n(t)=\sum_{\sum ix_i=t}\frac{1}{\prod_i x_i!}.
$$
This is the conditional distribution of the prefix given $T_n=t$ under every such product Poisson law: the factor $\theta^t$ cancels. The factorial weights, implicit in the normalizing constant of the displayed conditional formula in the 1980 preprint, follow directly from the joint law on p. 9. The question concerns this kernel, not uniform integer partitions. Let $\mathcal M$ denote all probability laws on $\Omega$ that have this conditional distribution for every $n$, at every $t$ of positive probability.

Write $P_\theta$ for the independent product law with $X_i\sim\mathrm{Pois}(\theta^i)$, $\theta>0$. For $y\in\mathbb Z_{\geq0}$, put
$$
  P^y=P_{1/2}\left(\,\cdot\,\middle|\, \sum_{i\geq1}iX_i=y\right).
$$
The conditioning event has positive probability: it contains the configuration $X_1=y$, $X_i=0$ for all $i>1$, whose probability is positive because $\sum_{i\geq1}2^{-i}<\infty$.

## Main theorem
The set of extreme probability laws is
$$
 \operatorname{ext}\mathcal M
  =\{P_\theta:1\leq\theta<\infty\}
     \ \cup\ \{P^y:y=0,1,2,\ldots\}. \tag{1}
$$
Every choice $0<\theta<1$ used in place of $1/2$ gives the same $P^y$. In particular $P^0$ is the all-zero law. Thus Lauritzen's displayed list is exhaustive.

The prior work already establishes extremality of the laws on the right. Our main result is the missing inclusion in (1); we also check the other for completeness. We consider the case of weights $i$ asked about in Example 9.20, not general Poisson regression weights.

## Conditional laws and the tail
For $P\in\mathcal M$, let
$$
  \mathcal F_n=\sigma(T_n,X_{n+1},X_{n+2},\ldots).
$$
These sigma-fields decrease. The conditional law of $(X_1,\ldots,X_n)$ given $\mathcal F_n$ is still $K_{n,T_n}$. Indeed, for $m>n$, $T_m$ together with $X_{n+1},\ldots,X_m$ determines $T_n$, and conditioning $K_{m,T_m}$ on this finite future block leaves precisely the factorial weight of $K_{n,T_n}$ on the prefix. A monotone-class argument extends the identity to the infinite future block.

If $P$ is extreme, $\mathcal F_\infty=\bigcap_n\mathcal F_n$ is trivial (take $P$-completions throughout). Otherwise a tail event of probability strictly between zero and one splits $P$ into two distinct conditional laws in $\mathcal M$, by the common conditional-law identity. By the reverse martingale theorem, on one event of probability one we have, for every fixed $k$ and $x\in\mathbb Z_{\geq0}^k$,
$$
  K_{n,T_n}\{X_1=x_1,\ldots,X_k=x_k\}
     \longrightarrow P\{X_1=x_1,\ldots,X_k=x_k\}. \tag{2}
$$
There are only countably many such cylinders. This is the standard tail-boundary approach to partially exchangeable models; see [Lauritzen (1980)](https://www.math.ku.dk/bibliotek/arkivet/preprints-fra-ims/1980/preprint_1980_-_no._7_lauritzen__steffen_l._-_examles_of_extreme_point_models_in_statistics.pdf#page=13) (Section 5) and [Diaconis–Freedman (1982 preprint)](https://www.stat.berkeley.edu/ aldous/206-Exch/Papers/diaconis_freedman_PES.pdf) (Theorem 1.1).

Along any path satisfying (2), either the nondecreasing integer $T_n$ eventually equals a finite $y$, or $T_n\to\infty$. In the finite case the kernel $K_{n,y}$ vanishes on configurations with nonzero $x_i$ for $i>y$. For $n\geq\max(k,y)$ its marginal on the first $k$ coordinates coincides with $P^y$. Indeed, under any $0<\theta<1$, the total $\sum_{i\geq1}iX_i$ is almost surely finite by finite expectation, and conditioning it on $y$ leaves exactly the factorial weight on the finite fiber. This also proves independence of the parameter defining $P^y$. Equation (2) identifies $P=P^y$.

## A uniform local-limit estimate
Fix $h\geq0$. For each $n>h$ and $q=q_n>0$, let $Z_i$, $h<i\leq n$, be independent with $Z_i\sim\mathrm{Pois}(q^i)$, and let
$$
 S_{n,h}=\sum_{i=h+1}^n iZ_i,\qquad
 M_{n,h}=\sum_{i=h+1}^n iq^i,\qquad
 V_{n,h}=\sum_{i=h+1}^n i^2q^i,\quad
 \sigma_{n,h}=\sqrt{V_{n,h}} .
$$
Whenever $M_{n,0}\to\infty$ along a sequence, we claim that
$$
 \sup_{t\in\mathbb Z}
 \left|\sigma_{n,h}\Pr(S_{n,h}=t)
   -\varphi\!\left(\frac{t-M_{n,h}}{\sigma_{n,h}}\right)\right|
 \longrightarrow0,\quad
 \varphi(v)=\frac{e^{-v^2/2}}{\sqrt{2\pi}}. \tag{3}
$$
In particular no upper bound on $q_n$ is required.

For fixed $h$ abbreviate $V=V_{n,h}$, $\sigma=\sqrt V$. On any subsequence with $q\leq1$ the hypothesis forces $q\to1$, because $M_{n,0}$ is bounded whenever $q\leq1-\epsilon$. Set
$$
 m=\begin{cases}
 n, &q=1,\\
 \min(n,\lfloor(1-q)^{-1}\rfloor), &q<1.
 \end{cases}
$$
Then $m\to\infty$, and $q^i\geq e^{-2}$ for $i\leq m$ and large $n$, by $\log q\geq-2(1-q)$ when $q\geq1/2$. For $\ell=2,3$ we also have
$\sum_{i=1}^n i^\ell q^i=O(m^{\ell+1})$.
If $m=n$ this follows by summing powers; otherwise compare the infinite sum with the corresponding exponential integral, using $q^i\leq e^{-(1-q)i}$ and $(1-q)m\geq1/2$ for large $m$. Consequently
$$
 V\asymp m^3,\qquad
 \frac{\sum_{i=h+1}^n i^3q^i}{\sigma^3}=O(m^{-1/2}).
$$
On a subsequence with $q\geq1$ we instead have $V\geq c n^3$ and $\sum i^3q^i\leq nV$; hence the same ratio is at most $n/\sigma\to0$. Both arguments give $\sigma\to\infty$.

Let $\mathrm i=\sqrt{-1}$. The centered characteristic function at frequency $u$ is
$$
 \Psi(u)=
  \exp\left\{\sum_{j=h+1}^n q^j
        (e^{\mathrm iju}-1-\mathrm iju)\right\},
 \qquad
 |\Psi(u)|=e^{-A(u)},\quad
 A(u)=\sum_{j=h+1}^n q^j(1-\cos ju).
$$
Taylor expansion with its absolute third-order remainder now yields $\Psi(v/\sigma)\to e^{-v^2/2}$ at every fixed real $v$.

To upgrade this to integral convergence, we bound $A$ for all $|u|\leq\pi$. For $q\leq1$ one has, with an absolute constant $c>0$ and all large $m$,
$$
  A(u)\geq c m\min(1,m^2u^2). \tag{4}
$$
For $|u|\leq1/m$, use $1-\cos(ju)\geq c_0j^2u^2$ for $j\leq m$ and $q^j\geq e^{-2}$. For $1/m\leq|u|\leq4\pi/m$, restrict the same argument to $j\leq\lfloor m/(4\pi)\rfloor$, yielding a lower bound of order $m^3u^2\geq m$, with a smaller constant. Removing the fixed $h$ terms does not affect these orders. For $4\pi/m\leq|u|\leq\pi$, the geometric sum gives
$$
 \left|\sum_{j=1}^m e^{\mathrm iju}\right|
 \leq\frac1{|\sin(u/2)|}
 \leq\frac{\pi}{|u|}\leq\frac m4.
$$
Thus $\sum_{j=h+1}^m(1-\cos ju)\geq3m/4-2h$, proving (4) also in this range. On the central interval $|u|\leq1/m$, (4) yields $A(u)\geq c'Vu^2$. The complementary scaled integral is at most $2\pi\sigma e^{-cm}\to0$, since $\sigma=O(m^{3/2})$. Moreover $\sigma/m\to\infty$.

For $q\geq1$ the central range $|u|\leq1/n$ gives $A(u)\geq cVu^2$ directly. On $1/n\leq|u|\leq\pi$, using (4)'s geometric-sum argument with $m=n$ and weights at least 1 gives $A(u)\geq cn$. The last two indices provide an additional bound, for $n>h+1$:
$$
 A(u)\geq q^{n-1}
       \big[(1-\cos nu)+(1-\cos((n-1)u))\big]
       \geq c q^{n-1}u^2.
$$
Indeed,
$$
 |e^{\mathrm iu}-1|
 \leq |e^{\mathrm inu}-1|+|e^{\mathrm i(n-1)u}-1|,
$$
and squaring implies the bracket is at least $(1-\cos u)/2\geq c u^2$. The complementary scaled integral is therefore bounded by
$$
 2\pi\sigma\exp[-c\max(n,q^{n-1}/n^2)] .
$$
This tends to zero uniformly in $q\geq1$. Write $L=n\log q$, and note that $\sigma\leq n^{3/2}e^{L/2}$. If $L\leq8\log n$, the prefactor is polynomial and $e^{-cn}$ dominates. If $L>8\log n$, then for $n\geq2$,
$q^{n-1}/n^2\geq e^{L/2}/n^2\geq e^{L/4}$,
which dominates the logarithm of the prefactor. Also $\sigma/n\to\infty$.

In both cases the central scaled integrands, with $v=\sigma u$, are dominated by $e^{-c'v^2}$ on intervals tending to the whole line. Pointwise convergence and the vanishing complementary integral show that $\Psi(v/\sigma)\mathbf 1_{\{|v|\leq\pi\sigma\}}$ converges in $L^1(dv)$ to the Gaussian characteristic function. Fourier inversion on the integer lattice yields (3), uniformly in $t$, because its oscillatory factor has modulus one.

## The infinite-total limit
Let $t_n\to\infty$ be any sequence of nonnegative integers. Choose the unique $q_n>0$ satisfying
$$
    \sum_{i=1}^n iq_n^i=t_n
$$
for all sufficiently large $n$, using strict monotonicity of the left-hand side from zero to infinity. Fix $k$ and $x\in\mathbb Z_{\geq0}^k$, and let $s=\sum_{i=1}^k ix_i$. Tilting by $q_n$ does not alter the conditional kernel, so
$$
 \begin{split}
 K_{n,t_n}\{X_1=x_1,\ldots,X_k=x_k\}
   ={}&\prod_{i=1}^k
     \left(e^{-q_n^i}\frac{q_n^{ix_i}}{x_i!}\right)
   \frac{\Pr(S_{n,k}=t_n-s)}{\Pr(S_{n,0}=t_n)}.
 \end{split} \tag{5}
$$
The denominator is positive because the coordinate of weight 1 can attain any total.

We show that the quotient in (5) tends to 1 without any restriction on the growth of $t_n$. The removed first $k$ summands have bounded mean and variance when $q_n\leq1$. When $q_n\geq1$, both are $O_k(q_n^k)$, while $\sigma_{n,0}\geq n q_n^{n/2}$. For $n\geq2k$ their mean divided by $\sigma_{n,0}$ is $O_k(1/n)$, and their variance divided by $V_{n,0}$ is $O_k(1/n^2)$. It follows that
$$
 \frac{\sigma_{n,k}}{\sigma_{n,0}}\to1,\qquad
 \frac{t_n-s-M_{n,k}}{\sigma_{n,k}}\to0 .
$$
The full mean is exactly $t_n$; (3) applied to both probabilities proves the assertion.

If any subsequence of $q_n$ tends to $\theta<1$, the full tilted mean is bounded on that subsequence, contradicting $t_n\to\infty$. If a subsequence tends to a finite $\theta\geq1$, (5) converges along it to the prefix probabilities of $P_\theta$. The only other possibility in the compactified parameter interval $[0,\infty]$ is a subsequence with $q_n\to\infty$. Then (5) with $k=1$ tends to zero at every fixed integer $x_1$, so the cylinder limits cannot be those of any probability law.

Apply this to a path of an extreme $P$ on which (2) holds and $T_n\to\infty$, with $t_n=T_n$. The infinite-parameter possibility is ruled out by (2). A finite subsequential parameter limit therefore identifies all the cylinder probabilities of $P$ with those of some $P_\theta$, $\theta\geq1$. Together with the finite-total case, this proves the missing inclusion in (1).

## Extremality of the listed laws
For completeness we check the reverse inclusion, established in the original work. Every $P_\theta$ and $P^y$ belongs to $\mathcal M$ by the same factorial cancellation and conditioning identities. A decomposition of $P^y$ into elements of $\mathcal M$ forces each component to be supported on the total $y$. The kernel $K_{n,y}$, for all $n\geq y$, then determines each component uniquely.

For $P_\theta$, $\theta\geq1$, the total $T_n\to\infty$ almost surely by independent Borel–Cantelli. If $\theta>1$, Chebyshev and Borel–Cantelli give $T_n/\mathbb E_\theta T_n\to1$ almost surely, since
$$
 \frac{\operatorname{Var}_\theta(T_n)}
      {(\mathbb E_\theta T_n)^2}=O_\theta(\theta^{-n}).
$$
Indeed the numerator is at most $n^2\sum_{i=1}^n\theta^i$, and the mean is at least $n\theta^n$. Hence $\log T_n/n\to\log\theta$. For $\theta=1$, $\mathbb E T_n=n(n+1)/2$ and Markov's inequality at thresholds $e^{\epsilon n}$ gives $\log T_n/n\to0$ almost surely, using $T_n\to\infty$ for the lower bound. For $q_n\geq1$,
$$
 nq_n^n\leq T_n\leq \tfrac12 n(n+1)q_n^n .
$$
Thus $\log q_n-\log T_n/n\to0$ on that subsequence. A subsequence with $q_n\leq1$ necessarily has $q_n\to1$ and $\log T_n/n\to0$. Together these imply $q_n\to\theta$.

In (5) the conditional cylinder limits are therefore the unconditional $P_\theta$-probabilities. The reverse martingale theorem implies that every tail event is independent of every cylinder, hence of itself. Thus $\mathcal F_\infty$ is trivial. To see directly that tail triviality implies extremality here, suppose $P=\lambda P_1+(1-\lambda)P_2$ in $\mathcal M$, $0<\lambda<1$. The bounded derivative $D=dP_1/dP$ satisfies $D=\mathbb E_P(D\mid\mathcal F_n)$ for every $n$. Indeed the common kernel gives, for any measurable event $B$, the same conditional function $g=\mathbb E(\mathbf 1_B\mid\mathcal F_n)$ under $P$ and $P_1$ (first on finite cylinders, then by a monotone class). Hence
$$
 \mathbb E_P(D\mathbf1_B)=\mathbb E_{P_1}g
 =\mathbb E_P(Dg)
 =\mathbb E_P\big[\mathbb E_P(D\mid\mathcal F_n)\mathbf1_B\big].
$$
The reverse martingale theorem and tail triviality force $D=1$ almost surely. Therefore $P_1=P$ and likewise $P_2=P$. This proves (1).

## Related Work
Lauritzen [Lauritzen (1980)](https://www.math.ku.dk/bibliotek/arkivet/preprints-fra-ims/1980/preprint_1980_-_no._7_lauritzen__steffen_l._-_examles_of_extreme_point_models_in_statistics.pdf#page=13) and [Lauritzen (1988)](https://link.springer.com/content/pdf/10.1007/978-1-4612-1023-8_2.pdf#page=105) already identifies the finite-total laws and the extreme product laws for $\theta\geq1$. His 1988 monograph proves extremality in Example 9.20, pp. 121–125, crediting J. W. Pitman's coupling for $\theta=1$ and acknowledging D. Aldous's suggestion for the $\theta>1$ coupling. The general machinery is closely related to the tail-boundary result of Diaconis and Freedman [Diaconis–Freedman (1982 preprint)](https://www.stat.berkeley.edu/ aldous/206-Exch/Papers/diaconis_freedman_PES.pdf) (Theorem 1.1); their Examples 2.5 and 2.6 treat unweighted sums of independent Poisson variables with proportional means $\lambda c_i$, rather than the weighted sufficient statistic and log-linear means $\theta^i$ here.

Lauritzen explicitly suggests the techniques of Jensen and Johansson on p. 126 of the monograph. Their 1988 report and subsequent article [Jensen–Johansson (1990)](https://doi.org/10.1016/0304-4149(90)90042-Q) find the extremal family generated by the Yule pure-birth process, also described in Lauritzen's Chapter IV, Example 7.7. Jensen's uniform saddlepoint approximations [Jensen (1988)](https://doi.org/10.2307/1427038) are an earlier general analytic technique. The proof here provides a direct uniform lattice estimate for the specified weighted Poisson kernels, including divergent tilt parameters that cannot yield probability limits. We claim the exhaustion in (1), not the established extremality of the listed laws, a general boundary theorem, or a classification for arbitrary weights.

## AI Usage

OpenAI Dot developed the uniform lattice local-limit argument and the extreme-point exhaustion proof, and prepared the exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked both original question formulations, the conditional-kernel and reverse-martingale arguments, the uniform Fourier estimates (including unbounded tilts), the extreme-point classification, and relevant prior work.

## References

[Full bibliography](refs.bib).
