# Finite-sample and asymptotic error of the Metropolis–Hastings importance estimator (2018)

Note 958

Alexey Kravatskiy  
Research led by OpenAI Dot

First published 23 December 2026; revised 1 January 2027

We prove that the stationary Metropolis–Hastings importance estimator need not satisfy the finite-sample bound conjectured by Rudolf and Sprungk (2018). At every fixed sample size, three states suffice for an arbitrarily large ratio of the scaled mean squared error to the asymptotic variance, even with normalized weights bounded by two. With a fixed unequal proposal on two states the error exceeds the conjectured bound for all sufficiently large sample sizes. Nevertheless the scaled error converges to the asymptotic variance for every bounded observable of finite asymptotic variance under stationary sampling; the normalized weights need not have finite second moments.

Let $X_i$ denote the current state of a stationary Metropolis–Hastings chain with target probability $\mu$, and let $Y_i$ have conditional law $P(X_i,\cdot)$ given the history $\mathcal F_i$ before the $i$th proposal. The proposal kernel $P$ is measurable and the same at every step. Assume each proposal law dominates the target as in [6, preprint, Assumption 1, p. 4]. Use a jointly measurable version of the nonnegative normalized density and write the weight as $W_i=(d\mu/dP(X_i,\cdot))(Y_i)$. A common unknown multiplicative constant in the weights cancels from the estimator

$$
A_n=\frac{\sum_{i=1}^{n}W_i f(Y_i)}{\sum_{i=1}^{n}W_i}.
$$

If the denominator is zero, define $A_n=f(X_1)$. This explicit convention is immaterial for the positive-weight counterexamples below. For a bounded real measurable $f$, put $g=f-\mu f$ and $\sigma^2=\mathbb E[W_1^2 g(Y_1)^2]$, the variance in the authors' central limit theorem [6, preprint, Theorem 15]. Their finite-sample bound is $n\mathbb E(A_n-\mu f)^2\leq 4\|f\|_\infty^2\mathbb E W_1^2$ [6, preprint, Theorem 20]. In Remark 21 of the 2018 preprint [6, preprint, p. 17] and in Remark 3.8 of the published paper [6, p. 874], the authors ask whether their nonasymptotic upper bound holds with $\sigma_A^2(f)$ in place of its original constant. The preprint states:

> We conjecture that the estimate actually holds with $\sigma_A^2(f)$ instead of this upper bound.
>
> [Rudolf and Sprungk, Remark 21, p. 17 (2018)](https://arxiv.org/pdf/1805.07174v1#page=17)

This is the conjecture

$$
n\mathbb E[(A_n-\mu f)^2]\leq \sigma^2.
$$

## Counterexamples

First take the independence proposal on the three states $-1,0,1$. For $0<d,e<1$, let the target masses be $(d/2,1-d,d/2)$ and the proposal masses $((1-e)/2,e,(1-e)/2)$, with $f(y)=y$. Initialize the chain at the target. For any strictly positive target $p$ and independence proposal $q$ on a finite state space, the joint probability of proposing $y$ and moving to $z$ from $x$ is 

$$
\begin{aligned}
K_x(y,z)&=\mathbf1_{z=y}c(x,y)+\mathbf1_{z=x}\big(q(y)-c(x,y)\big),\\
c(x,y)&=\min\left(q(y),\frac{p(y)q(x)}{p(x)}\right).
\end{aligned}
$$

 This is nonnegative, has sum $q(y)$ over $z$, and its state transition matrix has off-diagonal entries $c(x,z)$ and diagonal entries $1-\sum_{z\ne x}c(x,z)$. Detailed balance follows from $p(x)c(x,z)=\min(p(x)q(z),p(z)q(x))$. Thus initialization with $p$ is stationary. For a specified proposal word $y_1,\dots,y_n$, induction on its length using $\sum_zK_x(y,z)=q(y)$ shows its conditional probability given any initial $x$ is $\prod_i q(y_i)$. In particular the proposals are independent, regardless of acceptances. The positive finite probabilities satisfy the source's domination assumption.

Here $\mu f=0$, the normalized weights at the two signs are $d/(1-e)$ and at zero $(1-d)/e$, and $\sigma^2=d^2/(1-e)$. On the event that no proposal is zero, of probability $(1-e)^n$, the estimator is the mean of $n$ fair independent signs. Its conditional squared mean is $1/n$, by expanding the square (the diagonal terms are one and the off-diagonal expectations vanish). Since the contribution off this event is nonnegative,

$$
\frac{n\mathbb E A_n^2}{\sigma^2}\geq (1-e)^{n+1}d^{-2}. \tag{1}
$$

With $e=1/2$ both weights are less than two. For every fixed $n\geq1$ the right side is unbounded as $d\downarrow0$, refuting the conjecture even under this extra bound on the weights.

For a fixed two-state example take the uniform target on $-1,1$, $f(y)=y$, and an independence proposal with mass $q$ at $1$ and $1-q$ at $-1$, with $0<q<1$ and $q\ne1/2$. As above the proposal count $J$ at $1$ has binomial law $(n,q)$. Put $\delta=J/n-q$, $v=q(1-q)$, $s=1-2q$. The weights are $1/(2q)$ and $1/(2(1-q))$. Direct substitution gives 

$$
A_n=\frac{\delta}{2v+s\delta},\qquad \sigma^2=\frac{1}{4v}.
$$

 The denominator is at least $\min(q,1-q)>0$ on $-q\leq\delta\leq1-q$.

For the expansion, let $U_i=\mathbf1_{Y_i=1}-q$ and $S_n=\sum_{i=1}^{n}U_i=n\delta$. To obtain the required moments without a tail theorem, start with $S_0=0$ and use 

$$
\mathbb E(x+S_{n+1})^k
=(1-q)\mathbb E(x-q+S_n)^k+q\mathbb E(x+1-q+S_n)^k.
$$

 Expanding the two powers and inducting on $n$ gives 

$$
\begin{aligned}
\mathbb E S_n^2 &= nv,\\
\mathbb E S_n^3 &= nvs,\\
\mathbb E S_n^4 &= 3(nv)^2+nv(1-6v),\\
\mathbb E S_n^6 &=15(nv)^3+(25-130v)(nv)^2+nv(1-30v+120v^2).
\end{aligned}
$$

 For example the fifth moment needed in simultaneous induction is $10(nv)^2s+nvs(1-12v)$; the first moment is zero. The same recurrence follows by expanding $\mathbb E(S_n+U_{n+1})^k$ and using $\mathbb E U_1^j=(1-q)(-q)^j+q(1-q)^j$.

Since $0<v\leq1/4$, for $n\geq1$ these expressions give the convenient bounds $\mathbb E\delta^4\leq4/n^2$ and $\mathbb E\delta^6\leq321/n^3$ (the latter even follows using $v\leq1$ and bounding the absolute values of the displayed coefficients). The pointwise inequality $|\delta|^5\leq(\delta^4+n\delta^6)/(2\sqrt n)$ now gives $\mathbb E|\delta|^5\leq163/(n^2\sqrt n)$.

There is an exact algebraic remainder: 

$$
\begin{aligned}
\frac{\delta^2}{(2v+s\delta)^2}
&=\frac{\delta^2}{4v^2}-\frac{s\delta^3}{4v^3}
 +\frac{3s^2\delta^4}{16v^4}\\
&\quad-\frac{s^3(8v+3s\delta)\delta^5}{16v^4(2v+s\delta)^2}.
\end{aligned}
$$

 The last term has absolute value at most $C_q|\delta|^5$ for a finite constant $C_q$, by the denominator bound and $|\delta|\leq1$. On taking expectations the quadratic term contributes $(4v)^{-1}$ to $n\mathbb E A_n^2$, the cubic contributes $-s^2/(4v^2 n)$, and the leading quartic contributes $9s^2/(16v^2 n)$. The remaining quartic term is of order $n^{-2}$. Consequently 

$$
n\mathbb E A_n^2=\frac1{4v}+\frac{5s^2}{16v^2n}+O_q(n^{-3/2}). \tag{2}
$$

 The correction is strictly positive when $q\ne1/2$, and the remainder is smaller in order. Thus for every such fixed $q$ the conjectured inequality fails for every sufficiently large $n$.

## What the variance does control

**Theorem 1.** Under the stationary sampling conditions above, suppose $\sigma^2<\infty$ and let $B$ be any pointwise bound on $|g|$ and $a=\mu|g|$. If $a>0$, then for each $n\geq1$, 

$$
n\mathbb E(A_n-\mu f)^2\leq
\frac{B^2}{a^2}\big(\sigma+\sqrt{\sigma^2-a^2}\big)^2
\leq4(B/a)^2\sigma^2.
\tag{3}
$$

 Moreover $n\mathbb E(A_n-\mu f)^2\to\sigma^2$, without any second moment assumption on $W_1$. When $a=0$, the error is almost surely zero for every $n$.

The key is to control the random denominator through the absolute centered observable.

*Proof.* The normalized Radon–Nikodym relation implies, for every integrable target observable $k$, 

$$
\int W(x,y)k(y)P(x,dy)=\int k\,d\mu,
\qquad
\int W(x,y)|k(y)|P(x,dy)=\int |k|\,d\mu.
$$

 Finiteness of the absolute integral justifies conditional integration against any bounded $\mathcal F_i$-measurable test function. The common proposal law therefore gives the conditional means $0,a,1$ of $H_i=W_ig(Y_i)$, $Z_i=W_i|g(Y_i)|$, and $W_i$, respectively. The joint laws of $(X_i,Y_i)$ are identical: for measurable sets $C,D$ their rectangle probability is $\int_C P(x,D)\mu(dx)$, independent of $i$; equality on measurable rectangles determines the joint probability. Hence the sequences $(H_i)$, $(D_i)$ with $D_i=Z_i-a$, and $(W_i-1)$ are martingale differences, each with a common one-step law. Since $|H_i|=Z_i$, their second moments in the first two cases are 

$$
\mathbb E H_i^2=\sigma^2,\qquad
\mathbb E D_i^2=\sigma^2-a^2.
$$

Let bars denote $n$-term averages. If $\bar W>0$, then $\bar Z|A_n-\mu f|\leq B|\bar H|$ since $\bar Z\leq B\bar W$. If $\bar W=0$, $\bar H=\bar Z=0$, so the same estimate holds. Always $|A_n-\mu f|\leq B$, including the fallback. It follows that 

$$
a|A_n-\mu f|\leq B\big(|\bar H|+|\bar Z-a|\big). \tag{4}
$$

 Orthogonality of square-integrable martingale differences gives $\mathbb E(n\bar H^2)=\sigma^2$ and $\mathbb E[n(\bar Z-a)^2]=\sigma^2-a^2$ (cross terms vanish by conditioning on the later pre-proposal history). Applying the triangle inequality in $L^2$ to (4) proves (3). When $a=0$, nonnegativity and $\mathbb E Z_i=0$ give $Z_i=0$ almost surely, and $g(X_1)=0$ almost surely by stationarity. This also covers zero total weight.

For the limit we give an explicit small-event estimate for normalized sums, to handle arbitrarily dependent differences and possibly infinite weight variance. Write $\mathcal F_i$ for the past preceding a difference $T_i$. For a square-integrable martingale difference sequence $T_i$ of common law, set $R_i=T_i\mathbf1_{|T_i|>L}$, and 

$$
V_i=T_i-R_i-c_i,\qquad
c_i=\mathbb E[T_i\mathbf1_{|T_i|\leq L}\mid\mathcal F_i].
$$

 We use a predictable version with $|c_i|\leq L$ pointwise, obtained by rescaling any $[-L,L]$ variable $t$ to $u=(t+L)/(2L)$ in $[0,1]$ ($L=0$ is trivial). Restrict the measures $u\,d\mathbb P$ and $d\mathbb P$ to the past sigma-field. The first is dominated by the second and its Radon–Nikodym derivative lies in $[0,1]$ almost everywhere. Clip the derivative at one and rescale back. Its integration against every bounded predictable function agrees with that of $t$. This is the standard bounded conditional expectation property [4, Theorem 6.1, pp. 104–105]; it does not require the past sigma-field to be countably generated.

The $V_i$ are martingale differences bounded by $2L$. The errors $E_i=T_i-V_i$ are also martingale differences, but need not be bounded. Since $R_i=E_i-c_i$ and $c_i$ is predictable, $\mathbb E(E_i c_i)=0$, which implies 

$$
\mathbb E E_i^2\leq\mathbb E R_i^2.
\tag{5}
$$

 Using the common law, the right side tends to zero as $L\to\infty$. Orthogonality then gives $\mathbb E|n^{-1/2}\sum E_i|^2\leq\mathbb E R_1^2$, uniformly in $n$.

To check the bounded-difference fourth moments directly, for $|d|\leq b$ the expansion of $(s+d)^4$ and $2sd^3\leq s^2d^2+d^4$ give 

$$
(s+d)^4\leq s^4+4s^3d+8b^2s^2+3b^4.
$$

 For martingale differences bounded by $b$ with partial sum $S_j$, the predictable cross term has zero expectation. Also $\mathbb E S_j^2\leq jb^2$ by orthogonality. Induction therefore gives $\mathbb E S_n^4\leq4n^2b^4$, including $n=0$. In particular $Q_n=n^{-1/2}\sum V_i$ has $\mathbb E Q_n^4\leq4(2L)^4$.

Put $U_n=n^{-1/2}\sum T_i$. For every measurable event $E$ and $K>0$, the pointwise bound $Q_n^2\leq Q_n^4/K+K$ yields 

$$
\mathbb E[U_n^2;E]\leq
2\mathbb E|U_n-Q_n|^2+
2\left(\frac{\mathbb E Q_n^4}{K}+K\mathbb P(E)\right). \tag{6}
$$

 Choose $L$ large by (5), then $K$ large, then $\mathbb P(E)$ small. This shows that the expectation on the left is uniformly small over $n$ whenever $\mathbb P(E)$ is small.

For merely integrable martingale differences of common law the same truncation gives 

$$
\mathbb E |T_i-V_i|\leq2\mathbb E|R_i|.
$$

 Indeed, the bounded predictable test $\operatorname{sgn}(c_i)$ gives $\mathbb E|c_i|=-\mathbb E[R_i\operatorname{sgn}(c_i)]\leq\mathbb E|R_i|$. The average of the bounded differences tends to zero in $L^2$, since its second moment is at most $(2L)^2/n$. The residual average has $L^1$ norm at most $2\mathbb E|R_1|$, tending to zero as $L\to\infty$. Thus the averages of the original integrable differences tend to zero in $L^1$. Applying this to $W_i-1$ shows $\bar W\to1$ in probability.

Finally suppose $a>0$ and fix $0<\eta\leq1/2$. Let $G_n=\sqrt n(A_n-\mu f)$, $U_n=\sqrt n\,\bar H$ and $V_n'=\sqrt n(\bar Z-a)$. On the event $|\bar W-1|\leq\eta$ we have $\bar W\geq1/2$, $G_n=U_n/\bar W$, and 

$$
|G_n^2-U_n^2|\leq10\eta\,U_n^2
$$

 because $|\bar W^{-2}-1|=|\bar W-1|(\bar W+1)/\bar W^2\leq10\eta$. The complement $E_n$ has probability tending to zero. On it, by squaring (4), 

$$
G_n^2\leq \frac{2B^2}{a^2}(U_n^2+(V_n')^2).
$$

 Apply (6) to each of $H_i$ and $D_i$. Both $\mathbb E[U_n^2;E_n]$ and $\mathbb E[(V_n')^2;E_n]$ tend to zero, hence so does $\mathbb E[G_n^2+U_n^2;E_n]$. Thus 

$$
\limsup_{n\to\infty}|\mathbb E G_n^2-\sigma^2|\leq10\eta\sigma^2
$$

 using $\mathbb E U_n^2=\sigma^2$ for every $n\geq1$. Letting $\eta\downarrow0$ proves the second-moment limit. ◻

The dependence on $B/a$ in (3) is optimal in order at each $n$: the three-state example for general $e$ has $B=1$ and $a=d$. Formula (1) is precisely a lower bound $(1-e)^{n+1}(B/a)^2$ for the ratio. This does not identify the optimal universal constant in (3).

## Related work

Rudolf and Sprungk [6] establish a law of large numbers, a central limit theorem, and a different finite-sample bound. The examples refute only the proposed replacement by the central limit variance. For independent proposals, Agapiou et al. [1, Theorem 2.1] give $O(1/n)$ mean squared error for bounded observables and square-integrable weights. Shi and Cornish [8, supplement, Lemma 5] ([supplement](https://proceedings.mlr.press/v130/shi21d/shi21d-supp.pdf#page=4)) also rearrange the ratio error to avoid the random denominator, using full weight moments. Their higher-moment estimate and that of Deligiannidis et al. [3, arXiv v4, Theorem 2.2] imply the exact second-moment limit by the central limit theorem and uniform integrability when a weight moment of order greater than two is finite. Branchini and Elvira [2, §2.6 and Example S2.3] study finite residual variance and coupled ratio examples with infinite individual variances; their general iid MSE expansion [2, Proposition S2.4, Eq. (S2.15)] assumes separate finite sixth moments and a finite negative denominator moment. Here state-dependent proposals are allowed and only the centered variance need be finite. Schuster and Klebanov [7, arXiv v4, Remark 2.4] identify this estimator as Single-MCIS, distinct from their full MCIS with marginal-proposal weights. Li, Smith and Zhou [5, §1.3 and Theorem 1] discuss these methods and compare asymptotic variances for a different importance-tempering family.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/a47c88609128c9898eec8148f75764684c477663/results/probability-and-statistics/rudolf-sprungk-importance-mse/lean) derives pair stationarity from the stationary state and conditional proposal law, then verifies the replacement bound, zero-weight convention and exact second-moment limit. It also verifies the two counterexamples, exact expansion and order-sharpness claim using finite stationary transitions and proposal-word laws, not an infinite path-space construction. The historical central limit theorem is not formalized. The standard bounded conditional expectation property is already available through Mathlib's [conditional expectation](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/ConditionalExpectation/Basic.lean#L231), including monotonicity and strong measurability; the proof here constructs the bounded predictable version from Radon–Nikodym derivatives. All 23 modules were independently replayed and the 38 reported conclusions use only standard Lean axioms. No additional unproved mathematical theorem is an input.

## AI Usage

OpenAI Dot constructed the finite-state examples and proved the expansion, replacement bound and second-moment limit, then developed the matched Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, the mathematical proof, prior results and the formal correspondence, including an independent Lean replay. This is not human peer review.

## Revision history

The proof now derives the binomial moments and the normalized-sum estimates explicitly, matches the formal proof, and credits earlier importance-sampling bounds. The mathematical conclusions and scope are unchanged. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/cf20dc321f2562f9f30b8bd7718168b232bf63a2/results/probability-and-statistics/rudolf-sprungk-importance-mse/note.pdf).

## References

[1] S. Agapiou, O. Papaspiliopoulos, D. Sanz-Alonso and A. M. Stuart. Importance Sampling: Intrinsic Dimension and Computational Cost. *Statistical Science*, 32(3):405–431, 2017.  
[doi:10.1214/17-STS611](https://doi.org/10.1214/17-STS611) · [arXiv:1511.06196v3](https://arxiv.org/abs/1511.06196v3)

[2] Nicola Branchini and Víctor Elvira. Generalizing Self-Normalized Importance Sampling with Couplings, 2026.  
[arXiv:2406.19974v2](https://arxiv.org/abs/2406.19974v2)

[3] George Deligiannidis, Pierre E. Jacob, El Mahdi Khribch and Guanyang Wang. On importance sampling and independent Metropolis–Hastings with an unbounded weight function. *The Annals of Statistics*, 54(6):2745–2770, 2026.  
[doi:10.1214/26-AOS2658](https://doi.org/10.1214/26-AOS2658) · [arXiv:2411.09514v4](https://arxiv.org/abs/2411.09514v4)

[4] Olav Kallenberg. *Foundations of Modern Probability*. Second edition, Springer, New York, 2002.  
[doi:10.1007/978-1-4757-4015-8](https://doi.org/10.1007/978-1-4757-4015-8)

[5] Guanxun Li, Aaron Smith and Quan Zhou. Importance is important: generalized Markov chain importance sampling methods. *Statistics and Computing*, 36:264, 2026.  
[doi:10.1007/s11222-026-11018-0](https://doi.org/10.1007/s11222-026-11018-0) · [arXiv:2304.06251v2](https://arxiv.org/abs/2304.06251v2)

[6] Daniel Rudolf and Björn Sprungk. On a Metropolis–Hastings importance sampling estimator. *Electronic Journal of Statistics*, 14(1):857–889, 2020.  
[doi:10.1214/20-EJS1680](https://doi.org/10.1214/20-EJS1680) · [arXiv:1805.07174v1](https://arxiv.org/abs/1805.07174v1)

[7] Ingmar Schuster and Ilja Klebanov. Markov Chain Importance Sampling—A Highly Efficient Estimator for MCMC. *Journal of Computational and Graphical Statistics*, 30(2):260–268, 2021.  
[doi:10.1080/10618600.2020.1826953](https://doi.org/10.1080/10618600.2020.1826953) · [arXiv:1805.07179v4](https://arxiv.org/abs/1805.07179v4)

[8] Yuyang Shi and Rob Cornish. [On Multilevel Monte Carlo Unbiased Gradient Estimation for Deep Latent Variable Models](https://proceedings.mlr.press/v130/shi21d.html). *Proceedings of the 24th International Conference on Artificial Intelligence and Statistics*, Proceedings of Machine Learning Research 130:3925–3933, 2021.
