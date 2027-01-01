# Parameter monoids for fixed-weight Schur convexity (2016)

Alexey Kravatskiy  
Research led by OpenAI Dot  
Note 1371. First published 25 December 2026; revised 1 January 2027.

**Abstract.** We prove that the sets of contraction parameters for fixed-weight Schur convexity of symmetric functions on the real plane are exactly the multiplicative submonoids of $[0,1]$. For lower-semicontinuous, continuous, Lipschitz or smooth functions the possible sets are precisely the closed such submonoids. Every realization can be bounded. In particular, for every prescribed interior weight the density question of Burai and Makó (2016) has a negative answer. Their own Example 10 already yields the negative answer at the midpoint, after correcting its calculation.

Let $D$ be a nonempty convex subset of a real vector space. Burai and Makó [1, §2, Eq. (1), p. 308] call a symmetric function $f:D\times D\to\mathbb R$ $t$-Schur-convex if
$$
 f(tx+(1-t)y,(1-t)x+ty)\le f(x,y)
 \qquad(x,y\in D)
$$
for a fixed $t\in(0,1)$. Motivated by the density theorem for separable Wright-convex functions $f(x,y)=g(x)+g(y)$, attributed there to Maksa, Nikodem and Páles [5], they ask:
> Does $t$-Schur convexity for a single interior weight force Schur convexity for a dense set of weights in $[0,1]$?
> [Burai and Makó, §2, p. 308 (2016), paraphrased](https://publi.math.unideb.hu/paper/2105/download/10_5486_PMD_2016_7663.pdf#page=2).

Kiss [4, p. 9] restates the question. The original paper proves composition and reflection of the weights and, under lower semicontinuity, the midpoint inequality (Proposition 1 and Corollary 2). These identify necessary properties of the set of allowable weights.

We work on $D=\mathbb R$. To describe this set, it is convenient to replace the weights by nonnegative contraction factors $q$. Put
$$
 T_q(x,y)=\left(\frac{(1+q)x+(1-q)y}{2},
                \frac{(1-q)x+(1+q)y}{2}\right)
$$
and
$$
 M_f=\{q\in[0,1]: f(T_q(x,y))\le f(x,y)
                    \ \text{for all }x,y\in\mathbb R\}.
$$
The original set $S_f$ of weights in $[0,1]$ is exactly
$$
 S_f=\{t\in[0,1]: |2t-1|\in M_f\}.
 \tag{1}
$$
Indeed, the signed factor $2t-1$ gives the weight-$t$ averaging map, and changing its sign simply exchanges the coordinates.

There is already a midpoint counterexample implicit in [1, Example 10, p. 314]. The function displayed there is $f(x,y)=-\sin x\sin y$. In fact,
$$
 f(x,y)=-\sin^2\!\left(\frac{x+y}{2}\right)
                  +\sin^2\!\left(\frac{x-y}{2}\right).
$$
Thus $f$ is midpoint-Schur-convex, contrary to the concluding calculation in that example. The pair $(\pi,-\pi)$ has value zero and, after contraction by any $0<q<1$, value $\sin^2(\pi q)>0$. Hence $M_f=\{0,1\}$ and $S_f=\{0,1/2,1\}$. This already disproves density for the interior weight $t=1/2$. We establish the stronger conclusion for every prescribed weight and, more generally, realize every possible parameter set.

**Theorem 1.** A subset $M\subset[0,1]$ is of the form $M_f$ for a symmetric real-valued function on $\mathbb R^2$ if and only if $M$ contains $1$ and is closed under multiplication. Such a realization can always have range in $[0,1]$. For lower-semicontinuous, continuous, Lipschitz or $C^\infty$ symmetric functions, the possible sets are exactly the closed multiplicative submonoids containing $1$, again with realizations in $[0,1]$.

**Proof.** The identities $T_1=I$ and $T_qT_r=T_{qr}$ imply that $M_f$ is a multiplicative monoid. This is the contraction-coordinate version of Burai and Makó's Proposition 1 [1, pp. 308–309]. For lower-semicontinuous $f$, each set $\{q:f(T_q(x,y))\le f(x,y)\}$ is closed, hence so is their intersection with $[0,1]$.

Conversely, for such a monoid $M$ put $f(x,y)=\mathbf1_{\{|x-y|\notin M\}}$. The absolute difference of the two coordinates of $T_q(x,y)$ is $q|x-y|$ for $q\in[0,1]$. For $q\in M$ this preserves the zero set of $f$; at all other input points $f$ is one, its maximum. Hence $q\in M_f$. If $q\notin M$, test $(x,y)=(1,0)$: the original value is zero and its contracted value is one. Thus $M_f=M$.

Suppose now that $M$ is closed. Put
$$
 d(r)=\min\{1,\operatorname{dist}(r,M)\},\qquad r\in\mathbb R.
$$
This is nonnegative, bounded by one, and $1$-Lipschitz. For $q\in M$, the inclusion $qM\subset M$ gives
$$
 \operatorname{dist}(qr,M)\le q\operatorname{dist}(r,M),\qquad d(qr)\le d(r).
$$
For $q=0\in M$ the distance is zero; for $q>0$ the first inequality follows by taking the infimum of $|qr-qm|$ over $m\in M$. The function $f(x,y)=d(|x-y|)$ is a bounded Lipschitz realization, as $d(1)=0$ and $d(q)>0$ for omitted $q\in[0,1]$. Its Lipschitz constant is at most two for the supremum metric on the plane.

It remains to obtain a smooth realization while preserving *both* the monotonicity and the exact excluded parameters. Use the smooth nondecreasing function
$$
 \rho(s)=\begin{cases} e^{-1/s},&s>0,\\0,&s\le0,\end{cases}
 \qquad \chi(s)=\frac{\rho(s)}{\rho(s)+\rho(1-s)} .
$$
Here $\chi$ takes values in $[0,1]$, vanishes for $s\le0$, and is positive for $s>0$. Smoothness follows from flatness of $\rho$ at zero, and monotonicity from the numerator increasing and the other denominator term decreasing. If $M=\{1\}$, the even smooth profile $g(r)=\chi((r^2-1)^2)$ vanishes at $1$ and is positive at all omitted $q\in[0,1]$. Thus $f(x,y)=g(x-y)$ has exactly the required set.

In every other case $0\in M$: if $a<1$ belongs to $M$, then $a^n\to0$ and $M$ is closed. The crucial idea is to smooth the clipped distance in log-radius coordinates, so multiplication acts by translation. Define $H(u)=d(e^u)$ for all $u\in\mathbb R$. Given $\tau>0$, set $\ell=\log(1+\tau)$, and choose the explicit probability kernel
$$
 k_\ell(v)=\frac{\chi(\ell^2-v^2)}{\int_{\mathbb R}\chi(\ell^2-w^2)\,dw}.
$$
It is nonnegative, smooth, supported in $[-\ell,\ell]$, and its denominator is finite and positive because the numerator is continuous and positive at zero. Put
$$
 A_\tau(u)=\int_{\mathbb R} k_\ell(v) H(u-v)\,dv .
$$
The convolution is smooth: writing the integral with $z=u-v$ makes the derivatives fall on the compactly supported smooth kernel; differentiation under the integral on each compact interval is valid because $H$ is bounded. For positive $q\in M$, the inequality $H(u+\log q)\le H(u)$ holds by the distance contraction. Integrating against the nonnegative kernel gives $A_\tau(u+\log q)\le A_\tau(u)$.

On the support of $k_\ell$, one has $(1+\tau)^{-1}\le e^{-v}\le 1+\tau$. Consequently $|e^{-v}-1|\le\tau$, since $1-\tau\le(1+\tau)^{-1}$. In particular, if $0<r\le1$, the Lipschitz property gives
$$
 |d(r e^{-v})-d(r)|\le r\tau\le\tau,
 \qquad |A_\tau(\log r)-d(r)|\le\tau.                 \tag{2}
$$
This uniform error bound is enough to preserve exactly the allowed radii by thresholding:
$$
 \phi_\tau(x)=
 \begin{cases}
 \chi(A_\tau(\log|x|)-\tau),&x\ne0,\\
 0,&x=0.
 \end{cases}
$$
It is even and takes values in $[0,1]$. For every $r\in M$, (2) gives $\phi_\tau(r)=0$, including $r=0$ by definition. For $q\in[0,1]\setminus M$, we have $q>0$ and $d(q)>0$; if $2\tau<d(q)$, (2) gives $A_\tau(\log q)>\tau$, so $\phi_\tau(q)>0$. For every $q\in M$ and $r\ge0$, the translation inequality and the monotonicity of $\chi$ give $\phi_\tau(qr)\le\phi_\tau(r)$. When $q=0$ or $r=0$, this follows directly from nonnegativity and the value at zero.

Each component is smooth even at zero, without needing to estimate derivatives of a logarithm there. In fact, if $|x|\le\tau/(1+\tau)$, then $|x| e^{-v}\le\tau$ on the kernel support. Since $0\in M$, the distance there is at most $\tau$, so $\phi_\tau(x)=0$. Thus the function is identically zero on a neighborhood of the origin. If $|x|\ge2(1+\tau)$, then $|x| e^{-v}\ge2$ and $d(|x| e^{-v})=1$, since $M\subset[0,1]$. In both tails the component is the constant $\chi(1-\tau)$. Hence each component is globally smooth and every derivative is bounded, by continuity on the intervening compact interval.

Let $\tau_n=2^{-(n+1)}$ for $n\ge0$. For each $n,k$ choose $B_{n,k}\ge0$ bounding the absolute value of the $k$th derivative of $\phi_{\tau_n}$ on the entire real line (including $k=0$). Let
$$
 a_n=\frac{2^{-n}}{1+\sum_{k=0}^n B_{n,k}},\qquad
 g(x)=\frac{\sum_{n\ge0}a_n\phi_{\tau_n}(x)}{1+\sum_{n\ge0}a_n}.
$$
For any fixed derivative order $k$, all terms with $n\ge k$ have derivative bound $2^{-n}$. The finite remaining terms are smooth. Uniform convergence of the series of functions and of every derivative then gives a smooth even $g$. Positivity of every coefficient and the preceding componentwise bounds give $0\le g\le1$, $g(qr)\le g(r)$ for each $q\in M,r\ge0$, and $g(1)=0$. If $q\in[0,1]\setminus M$, the preceding separation argument applies for all sufficiently large $n$, hence $g(q)>0$. The even smooth function $f(x,y)=g(x-y)$ is symmetric, and the same contracted-difference test proves $M_f=M$.

□

**Corollary 1.** For every fixed $t\in(0,1)$, there is a bounded smooth symmetric $t$-Schur-convex function on $\mathbb R^2$ whose set of Schur weights is not dense in $[0,1]$. A bounded Lipschitz example also exists.

**Proof.** Put $a=|2t-1|\in[0,1)$ and take the multiplicative monoid
$$
 M=\{0\}\cup\{a^n:n=0,1,2,\ldots\}.
$$
It is closed because $a^n\to0$, and contains $a$ (for $a=0$ it is precisely $\{0,1\}$, with $a^0=1$). The factor $q=(1+a)/2$ lies strictly between $a$ and $1$, so $q\notin M$. The theorem supplies the desired smooth function with $M_f=M$. By (1), its closed weight set contains $t$ but omits $(1+q)/2\in(0,1)$. It is therefore not dense in $[0,1]$. The clipped-distance construction gives the Lipschitz example by the same reasoning.

□

## Related work and scope

Burai and Makó also proved a midpoint result under an averaged hypothesis: their Theorem 11 [1, §4, Eq. (7), pp. 315–317] uses a Borel probability measure on $[0,1]$ that is not supported on the two endpoints, and assumes that $f$ is symmetric, hemi-bounded and lower hemi-continuous. Their proof iterates the averaged contractions and takes the limit at the midpoint. The 2020 paper of Burai, Makó and Szokol [3, Theorem 1, p. 1442] revisits this result (the two displayed arguments of $f$ in the hypothesis are identical as printed, instead of complementary as in the 2016 theorem), and develops the higher-dimensional circulant-matrix setting. Their earlier paper [2, Corollaries 1–2 and Theorem 3] characterizes bivariate Schur convexity and the inequality for the all-averaging matrix in higher dimensions. Olbryś and Szostok [6, §2, Proposition 1 and Theorem 4] generalize parameter-set composition to arbitrary doubly stochastic matrices and derive an all-averaging inequality for lower-semicontinuous functions when some power of the matrix has strictly positive entries. These are antecedents of the necessity and midpoint statements, not constructions of arbitrary parameter sets.

In the closed-monoid classification, every monoid containing a factor below one contains zero, corresponding to the midpoint, but it need not contain an interval of factors. The realization theorem concerns arbitrary symmetric bivariate functions, not the more restrictive separable Wright-convex functions. It also goes beyond the midpoint example implicit in the original article by allowing a prescribed weight and determining the whole parameter set.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/0207f5a726c7b807a3384c09a8387f46b23a0f62/results/analysis-and-dynamical-systems/burai-mako-schur-convexity-parameter-monoids/lean) verifies the five classifications, bounded realizations, weight correspondence, and both prescribed-weight counterexamples, including the actual log-radius convolution and diagonal smooth series. It uses standard Mathlib results such as [smoothness of the transition function](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/SmoothTransition.lean#L206), with no extra mathematical assumptions. All 11 modules were independently replayed successfully; the 20 reported declarations use only standard Lean axioms. The sine calculation is separate.

## AI Usage

OpenAI Dot developed the realization constructions, revised the smooth proof and implemented the Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, literature and formal correspondence, and independently replayed Lean. This is not human peer review.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/7dcb8245bbcabf1557ca8a26c639c8911c2334ac/results/analysis-and-dynamical-systems/burai-mako-schur-convexity-parameter-monoids/note.pdf) used a flat extension after smoothing distance to an additive monoid. We now use smooth log-radius components already constant near zero and in both tails, matching the formal proof. The classification and prescribed-weight counterexamples are unchanged. We have also credited the implicit midpoint counterexample and clarified the related work.

## References

1. Pál Burai and Judit Makó. *On certain Schur-convex functions*. Publicationes Mathematicae Debrecen, 89(3):307–319, 2016. [doi:10.5486/PMD.2016.7663](https://doi.org/10.5486/PMD.2016.7663)
2. Pál Burai, Judit Makó, and Patrícia Szokol. [*Convexity generated by special circulant matrices*](https://arato.inf.unideb.hu/szokol.patricia/files/Cikkek/Wright.pdf). Buletinul Stiintific al Universitatii Politehnica din Timisoara, Romania: Seria Matematica Fizica, 47–53, 2019.
3. Pál Burai, Judit Makó, and Patrícia Szokol. *Hermite–Hadamard type inequality for certain Schur convex functions*. Mathematical Inequalities & Applications, 23(4):1441–1458, 2020. [doi:10.7153/mia-2020-23-103](https://doi.org/10.7153/mia-2020-23-103) · [arXiv:1912.12857v1](https://arxiv.org/abs/1912.12857v1)
4. Tibor Kiss. [*Jensen type results concerning generalized convex functions*](https://dea.lib.unideb.hu/server/api/core/bitstreams/2c8ecaa6-fdd6-43a8-b43f-52c7c53c6407/content). PhD thesis, University of Debrecen, 2019.
5. Gy. Maksa, K. Nikodem, and Zs. Páles. *Results on t-Wright convexity*. Comptes Rendus Mathématiques de l’Académie des Sciences du Canada, 13(6):274–278, 1991.
6. Andrzej Olbryś and Tomasz Szostok. *On T-Schur convex maps*. Results in Mathematics, 75(1):Article 30, 2020. [doi:10.1007/s00025-020-1154-0](https://doi.org/10.1007/s00025-020-1154-0)
