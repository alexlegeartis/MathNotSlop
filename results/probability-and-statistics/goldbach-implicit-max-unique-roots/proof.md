# Universal Implicit Max-Infinite Divisibility (2016)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## Original question

Johannes Goldbach, [*A new approach to multivariate extreme value theory: f-implicit max-infinitely divisible distributions and f-implicit max-stable processes* (2016), Conjecture 2.4.1, p. 61](https://dspace.ub.uni-siegen.de/bitstream/ubsi/1040/1/Dissertation_Johannes_Goldbach.pdf#page=69). Root uniqueness is separately posed on pp. 29, 63.

> Every random vector $X$ in $\mathbb R^d$ is $f$-implicit max-infinitely divisible.

## 1. Exact source statement and model

The author defines a binary implicit maximum of two vectors according to a nonnegative measurable loss function $f$, breaking ties by taking the first argument. Lemma 2.1.2 p.29 (PDF37) states the $f$-implicit maximum of $n$ vectors is the vector whose index is the smallest attaining the maximum of the losses. The original framework in Chapter 1 assumes a continuous, positive away from zero, 1-homogeneous loss, with $f(0)=0$, on $\mathbb R^d$, where $d$ is a positive integer. No such homogeneity or continuity is needed for our root theorem, so the exact original class is included.

Definition 2.1.1 p.28 calls a law $f$-implicit max-infinitely divisible if for every integer $n\ge1$ it is the law of the implicit maximum of $n$ independent identically distributed vectors, whose law is called an $n$th root. The source addresses several subclasses; Corollary 2.2.21 handles a continuous score CDF with possible lowest-level atom, Theorem 2.2.24 handles a countable score law with the indicated increasing enumeration, and Proposition 2.2.26 treats one/two additional atoms in mixed cases. In Conjecture 2.4.1 p.61 it explicitly asserts the universal class and proposes the root density


$$
g_n(x)=
\begin{cases}
\displaystyle\frac{ F(f(x))^{1/n}-F(f(x)-)^{1/n}}
 {F(f(x))-F(f(x)-)},&F(f(x))>F(f(x)-),\\[5pt]
\displaystyle\frac1n F(f(x))^{1/n-1},&F(f(x))=F(f(x)-),
\end{cases}
\tag{1}
$$


where $F(y)=\Pr(f(X)\le y)$. The conjecture says $dP_{X^{(n)}_1}=g_n\,dP_X$. It notes the formula need only be defined on a full original-measure subset. The exact nth-root uniqueness question already appears p.29 and explicitly returns p.63. The proof also gives strict uniqueness of the probability law. This latter conclusion is already implied directly by the original Lemma 1.4.1: the score CDF of any root must be $F^{1/n}$, and its winning-vector weight in Eq. (1.4.4) is strictly positive almost everywhere, so division determines the root. We record uniqueness as a companion, not a second novel result.

The mechanism is to transform the scalar loss by taking the $n$th root of its cumulative distribution, while preserving the original conditional distribution of the vector given the loss. A randomized quantile rank justifies the proposed density at every atom and on the entire nonatomic part at once.

## 2. A change of quantile rank for every probability distribution

Let $E=\mathbb R^d$ with Borel sets (more generally a standard Borel space), $\mu$ a probability measure and $f:E\to[0,\infty)$ Borel and finite valued. Let $\nu=f_*\mu$ be its score law, with cumulative distribution function $F$ on the real line. For $u\in(0,1)$ write $Q(u)=\inf\{y:F(y)\ge u\}$ for its generalized inverse, finite and nonnegative. By right continuity and monotonicity,


$$
Q(u)\le y\quad\Longleftrightarrow\quad u\le F(y).
\tag{2}
$$


A uniform variable $U$ on $(0,1)$ therefore yields $Q(U)\sim\nu$. For any real $t>0$, let $\nu_t$ be the law $Q(U_t)$, where $U_t$ has CDF $u^t$ on $[0,1]$, density $tu^{t-1}$ on $(0,1)$. Equation (2) gives CDF $F^t$ for $\nu_t$. Since the distribution of $U_t$ is equivalent to uniform (strictly positive density almost everywhere), their pushforwards $\nu_t$ and $\nu$ are mutually absolutely continuous.

For $Y=Q(U)$, one has $F(Y-)\le U\le F(Y)$ by the definition of generalized inverse (use $Q(U)\le Y$ and $Q(U)>y$ for every $y<Y$; then let $y\uparrow Y$). For each atom $y$ of $\nu$, the event $Y=y$ is, up to endpoints of Lebesgue measure zero, $U\in(F(y-),F(y)]$. Thus the conditional distribution of $U$ given $Y=y$ is uniform there. On the nonatomic event, $F(Y-)=F(Y)$, so $U=F(Y)$ almost surely; in particular there $F(Y)>0$ almost surely. For any bounded Borel test function $\phi$,


$$
\int\phi(y)\nu_t(dy)=E[\phi(Q(U))t U^{t-1}].
\tag{3}
$$


By the preceding conditional description the factor $tU^{t-1}$ has conditional expectation $H_t(Y)$, with


$$
H_t(y)=
 \begin{cases}
 \displaystyle\frac{F(y)^t-F(y-)^t}{F(y)-F(y-)},& \Delta F(y)>0,\\[6pt]
 t F(y)^{t-1}, &\Delta F(y)=0,\ F(y)>0 .
 \end{cases}
 \tag{4}
$$


Where both $F(y)=0$ and $\Delta F(y)=0$, set $H_t=1$ because that set has zero $\nu$-mass as just proved. Formula (3) and integrability $E[tU^{t-1}]=1$ justify the conditional calculation even when $t<1$ gives an unbounded weight near zero. Thus $\nu_t=H_t\,\nu$, in particular the weight integrates to one. This covers all mixed, discrete, continuous, and singular continuous $F$.

## 3. The root law and the exact density formula

Because $E$ and the score space are standard Borel, let $K(y,\cdot)$ be a regular conditional distribution of $X\sim\mu$ given $f(X)=y$. Thus $\mu(A)=\int K(y,A)\nu(dy)$ for all Borel $A$. For $\nu$-almost every $y$, $K(y,f^{-1}\{y\})=1$: the joint law of $(f(X),X)$ is concentrated on the Borel graph $\{(y,x):f(x)=y\}$, and integrate its indicator via disintegration. Since $\nu_t\sim\nu$, the same property is true for $\nu_t$-almost every $y$.

Define $\mu_t(A)=\int K(y,A)\nu_t(dy)$. In particular $\mu_1=\mu$, $f_*\mu_t=\nu_t$, and (4) gives


$$
\mu_t(dx)=H_t(f(x))\mu(dx).
 \tag{5}
$$


Indeed integrate the joint kernel with weight $H_t(y)$; the result equals weighting by $H_t(f(x))$ because it is constant on score fibers. The choice of versions of $K$ does not affect the measure.

For $n\ge1$, sample independent scores $Y_i\sim\nu_{1/n}$ and, conditionally, independent marks $Z_i\sim K(Y_i,\cdot)$. These are independent vectors of law $\mu_{1/n}$, with $f(Z_i)=Y_i$ almost surely. Let $J$ be the smallest index attaining $M=\max_iY_i$; $J$ is measurable in the score tuple alone. Given these scores the winning mark has conditional law $K(M,\cdot)$, since it is the mark at the chosen score and all ties share that score. The maximum score $M$ has cumulative distribution $[F^{1/n}]^n=F$, so for every Borel $A$


$$
\Pr(Z_J\in A)=E K(M,A)=\int K(y,A)\nu(dy)=\mu(A).
\tag{6}
$$


This uses the precise first-index convention from Lemma 2.1.2. Any score-measurable tie convention gives the same resulting law. Taking $t=1/n$ in (4),(5) proves exactly the proposed formula (1). This settles Conjecture 2.4.1 including the density in its entire original class.

The same argument also gives $\mu_s *_f \mu_t=\mu_{s+t}$ whenever $s,t>0$: the two scores are independent with CDFs $F^s,F^t$, and the chosen mark again has conditional law $K$. Even though the tie-breaking binary operation on points is not commutative, convolution of these particular measures is commutative. The map $t\mapsto\mu_t$ is continuous in total variation on $(0,\infty)$, since the rank densities $tu^{t-1}$ are continuous in $L^1(0,1)$ locally in $t>0$ by dominated convergence. Applying the fixed measurable randomized mark kernel cannot increase total variation. We do not claim a zero-time weak limit for every $\mu$, which need not exist if marks oscillate along shrinking lower score levels.

## 4. Uniqueness of every integer root

Let $\eta$ be any law such that the implicit maximum of $n$ iid $\eta$-vectors has law $\mu$. If $G$ is the score CDF of $\eta$, the score maximum has CDF $G^n$. Hence $G^n=F$, forcing $G=F^{1/n}$ and $f_*\eta=\nu_{1/n}$. Let $L(y,\cdot)$ be the conditional mark law of $\eta$ given score $y$. By the same construction used in (6), the joint probability of the maximum score belonging to $B$ and the winning vector belonging to $A$ is $\int_B L(y,A)\nu(dy)$. But the winning vector has law $\mu$, and its score equals the maximum, so its unique joint law with score disintegrates as $\int_B K(y,A)\nu(dy)$. The two kernels agree $\nu$-almost everywhere: for a countable determining class of Borel sets $A$ the identity for all Borel $B$ gives equality of the functions almost everywhere; union those null sets and use a monotone class argument. Since $\nu_{1/n}\sim\nu$, the equality holds $\nu_{1/n}$-almost everywhere too. Therefore


$$
\eta(A)=\int L(y,A)\nu_{1/n}(dy)=\int K(y,A)\nu_{1/n}(dy)=\mu_{1/n}(A).
$$


This proves strict uniqueness of the root itself, not just its score distribution or up to score-preserving transformations. Degenerate score laws are included: the kernel at the unique score is the vector law itself, and the first-index tie convention always chooses the first vector. We do not assert uniqueness under tie-breaking depending on vector coordinates other than scores, which is not the source operation.

## 5. Strong nondegenerate compound-Poisson approximation

The p.62 source asks whether all vector laws arise as weak limits of suitable implicit max-compound Poisson distributions. Definition 2.3.2 p.56 PDF64 literally allows any parameter $c\ge0$, any probability zero-jump law $\rho_1$ and finite nonnegative jump measure $\rho_2$, with


$$
\Pi_f(c,\rho_1,\rho_2)
=e^{-c\rho_2(E)}\rho_1+
e^{-c\rho_2(E)}\sum_{k\ge1}\frac{c^k}{k!}\rho_2^{*_{f}k}.
\tag{7}
$$


With $c=0,\rho_1=\mu$ the literal question is immediate. The substantive intended approximation is nonetheless obtained in a stronger form: every law is a TV limit of strictly positive finite-rate compound Poisson maxima, with fixed zero-jump law $\delta_0$ and jump scores strictly positive. In fact every probability law with an atom of mass strictly between 0 and 1 at $0$ is exactly such a distribution under source condition $f^{-1}(0)=\{0\}$. We give this constructive stronger result rather than elevating the zero-parameter loophole into an independent count.

First assume $\tilde\mu(\{0\})=m\in(0,1)$. Let $\tilde F$ be its score CDF, so $\tilde F(0)=m$, and put $\lambda=-\log m>0$. Define a new scalar CDF


$$
G(y)=0\quad(y<0),\qquad G(y)=1+\frac{\log\tilde F(y)}{\lambda}\quad(y\ge0).
\tag{8}
$$


Because $\tilde F$ is right continuous nondecreasing from $m$ at zero to one at infinity, this CDF has $G(0)=0$, so its score law $\sigma$ is concentrated on strictly positive scores. For $0\le a\le b$,


$$
0\le G(b)-G(a)\le \frac{\tilde F(b)-\tilde F(a)}{\lambda m}.
\tag{9}
$$


The mean value bound for logarithm on $[m,1]$ proves this. The corresponding measure inequality on intervals extends to Borel subsets of $(0,\infty)$ by the finite-measure monotone class theorem. Thus $\sigma\ll f_*\tilde\mu$.

Let $\tilde K$ be the conditional mark kernel for $\tilde\mu$ given score. Construct jump law $J(A)=\int\tilde K(y,A)\sigma(dy)$; absolute continuity ensures it has the claimed score. Let $N\sim\operatorname{Pois}(\lambda)$ independently of a sequence of iid jumps of law $J$; output $0$ if $N=0$ and otherwise their implicit maximum, the law (7) with $\rho_1=\delta_0,\rho_2=J,c=\lambda$. For $y\ge0$ its output score CDF is


$$
e^{-\lambda}\sum_{k=0}^\infty \frac{\lambda^k}{k!} G(y)^k
 =\exp[-\lambda(1-G(y))]=\tilde F(y).
\tag{10}
$$


For $y<0$ it is zero. At score zero the output is $0$, and the conditional mark kernel is $\delta_0=\tilde K(0,\cdot)$. At positive scores, conditional on $N$ and the score tuple, the winning conditional mark has law $\tilde K$ at its maximum; integrating gives the same joint score-mark law as for $\tilde\mu$. Thus output law is exactly $\tilde\mu$.

Given arbitrary $\mu\ne\delta_0$, put $\tilde\mu_\epsilon=(1-\epsilon)\mu+\epsilon\delta_0$ for $0<\epsilon<1$. Its zero atom lies in $(0,1)$, so it has the positive finite-rate representation and $\|\tilde\mu_\epsilon-\mu\|_{\mathrm{TV}}\le\epsilon$ (TV is supremum of probability differences). For $\mu=\delta_0$, choose any nonzero vector $x$ (original $d\ge1$, loss positive away from zero) and $\tilde\mu_\epsilon=(1-\epsilon)\delta_0+\epsilon\delta_x$; the same construction applies. Thus even with fixed $\delta_0$ baseline and positive rate the approximation is in total variation. Weak closure is immediate from the universal theorem, not an extra count.

Alternative Poissonization of the root family: $N\sim\operatorname{Pois}(n)$ and iid $\mu_{1/n}$ samples. Use the auxiliary rank $U_{1/n}$ that has CDF $u^{1/n}$ and sample marks using $K(Q(u),\cdot)$. Ties of the resulting scores may be broken by max rank rather than first index without changing the conditional mark distribution. Max rank on $N\ge1$ has subprobability density $u^{1/n-1}\exp[n(u^{1/n}-1)]$ on $(0,1)$, mass $1-e^{-n}$, converging pointwise to one. Scheffé's lemma gives $L^1$ convergence to uniform density. Applying the fixed rank/mark kernel and sending $N=0$ to any fixed point thus also gives TV convergence. Optional distinct approximation, not an extra count.

## Related Work

The exact root density is Goldbach's conjectured Eq. (2.4.1). His Lemma 1.4.1(a),(b), Eq. (1.4.1),(1.4.4), already gives the exact maximum score and winning-vector weight for arbitrary ties and immediately implies uniqueness after inverting the strictly positive weight. His Corollary 2.2.21, Theorem 2.2.24 and Proposition 2.2.26 prove partial cases of the existence formula. The general normalization for arbitrary mixtures follows here from the classical distributional transform of [Rüschendorf (2009)](https://doi.org/10.1016/j.jspi.2009.05.030) and preservation of conditional marks. [Scheffler–Stoev (2014)](https://arxiv.org/abs/1411.4688v1) introduced the implicit maximum and proved relevant bounds and continuous-score selection formula. [D. Kremer (2021)](https://doi.org/10.1007/s10687-020-00388-x) solves a different open problem on implicit max-stable stochastic integrals. One substantive original full conjecture, with strict uniqueness, semigroup and nondegenerate TV approximation as companions; no separate weak-closure or zero-parameter claim. No absolute novelty asserted.

## AI Usage

OpenAI Dot developed the proof and wrote the note.

## AI Reviewers

A separate OpenAI Dot researcher independently audited the formula, existence and uniqueness, nondegenerate Poisson approximation, exact source and prior work. No formal proof-assistant verification is claimed.
