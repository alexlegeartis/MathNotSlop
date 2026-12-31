# Sharp double-exponential Nash and heat profiles (2014)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 1444

Alexey Kravatskiy · Research led by OpenAI Dot

First published 25 December 2026; revised 31 December 2026.

We answer three sharpness questions of Biroli and Maheux affirmatively at every exponent in their stated ranges. Diagonal killing and conservative Bernoulli refresh semigroups give the two extreme heat orders at a common optimal Nash order, with exact leading log-log asymptotics. We determine all intermediate double-exponential orders and obtain the exact leading asymptotic of the optimal entropy profile of the Davies–Simon diffusion.

Let $A$ be the nonnegative generator of a symmetric submarkovian semigroup on a $\sigma$-finite measure space, with closed Dirichlet form $\mathcal E$ on $L^2(\mu)$. Thus $T_t=e^{-tA}$ is a strongly continuous symmetric contraction semigroup with $0\le T_tf\le1$ whenever $0\le f\le1$. Write 

$$
c(t)=\|T_t\|_{1\to2},\qquad
 \Theta(x)=\inf\{\mathcal E(f):f\in D(\mathcal E),\ \|f\|_1\le1,\ \|f\|_2^2=x\}.
$$

Here $c(t)=\infty$ when the operator is not bounded from $L^1$ to $L^2$. The norm can be taken over $L^1\cap L^2$ by density, and $c(t/2)^2=\|T_t\|_{1\to\infty}$ by symmetry and the semigroup law. In particular we use the exact $L^1\to L^2$ convention in Biroli and Maheux ([Biroli–Maheux 2014, (1.3), (1.6)](https://doi.org/10.4064/cm137-2-4)). Write $\exp_2=\exp\circ\exp$ and $N_a(x)=x\log x(\log\log x)^a$ for sufficiently large $x$. Comparability of profiles is understood at $x\to\infty$ and $t\downarrow0$, respectively, with positive constants.

The 2010 preprint of Biroli and Maheux ([HAL 00465177v1](https://hal.science/hal-00465177v1), Section 4.2) already discussed the loss of exponent in the double-exponential comparison. Here we address the precise sharpness questions in the published paper, which can be paraphrased as follows:

Can the following pairs be simultaneously sharp?

- (iii) $\Theta(x)\asymp N_{1/\gamma}(x)$ and $\log\log c(t)\asymp t^{-\gamma}$, $\gamma>0$.

- (iv) $\Theta(x)\asymp N_{1/\gamma}(x)$ and $\log\log c(t)\asymp t^{-\gamma/(1-\gamma)}$, $0<\gamma<1$.

- (v) $\Theta(x)\asymp N_{1+1/\gamma}(x)$ and $\log\log c(t)\asymp t^{-\gamma}$, $\gamma>0$.

[Biroli and Maheux, Section 5, p. 206 (iii)–(v) (2014), paraphrased](https://www.impan.pl/shop/publication/transaction/download/product/87846#page=18).

The same paper poses a further conjecture after (5.1) about the Davies–Simon diffusion, with $U(x)=(1+x^2)\log(1+x^2)$, $\mu(dx)=e^{-U(x)}dx$ (not normalized) and $\mathcal E(f)=\int|f'|^2d\mu$: 

$$
H_0(t)=\sup_{\substack{f\in D(\mathcal E)\\ \|f\|_{L^2(\mu)}=1}}
 \left(\int f^2\log f^2\,d\mu-t\mathcal E(f)\right).
$$

Does the optimal profile $H_0(t)$ satisfy a lower bound of order $C\exp(d/t)$ with $C,d>0$ as $t\downarrow0$, matching the order in (4.4)?

[Biroli and Maheux, p. 207 after (5.1) (2014), paraphrased](https://www.impan.pl/shop/publication/transaction/download/product/87846#page=19).

In contrast to the previously constructed majorant $H$, this is a supremum over actual unit form-domain functions.

**Theorem 1**. For every $a>0$, there is a symmetric submarkovian semigroup with $\Theta\asymp N_a$ and 

$$
\tag{1}
 \log\log c(t)\sim (2t)^{-1/a}.
$$

For every $a>1$, there is a symmetric conservative Markov semigroup with $\Theta\asymp N_a$ and 

$$
\tag{2}
 \log\log c(t)\sim \frac{a-1}{a}(2at)^{-1/(a-1)}.
$$

 Thus (iii)–(v) hold throughout their stated ranges. For the separate displayed Davies–Simon diffusion, 

$$
\tag{3}
 H_0(t)\sim e^{1/t-3},\qquad t\downarrow0.
$$

The heat scale of a diagonal killing operator comes from a single optimal atom. For a conservative independent-coordinate operator, it comes instead from the sum of the contributions of many coordinates. The two examples have the same optimal Nash order because either a small atom or a sufficiently long fixed cylinder gives a test at every prescribed large squared norm. For the entropy problem, a moving unit bump samples the dominant part of the weighted potential.

*Proof.* *Diagonal killing.* On the positive integers set $\mu_n=Z^{-1}e^{-n}$ with $Z=\sum_{n\ge1}e^{-n}$, and $\lambda_n=n[\log(n+e)]^a$. Multiplication by $\lambda_n$ defines a nonnegative self-adjoint operator on weighted $\ell^2(\mu)$. Its closed form is 

$$
\mathcal E(f)=\sum_{n\ge1}\mu_n\lambda_n|f_n|^2,
$$

 with domain given by finiteness of this sum and the squared $L^2$ norm. This is the elementary multiplication-operator instance of the form correspondence ([Fukushima–Oshima–Takeda 2011, Theorem 1.3.1, Lemma 1.3.4](https://doi.org/10.1515/9783110218091)): equivalently, the finite right-time limit of $t^{-1}\langle f,(I-T_t)f\rangle$ is the energy, by monotone convergence of $t^{-1}(1-e^{-t\lambda_n})$. The semigroup acts by $T_tf_n=e^{-t\lambda_n}f_n$; it is positive, symmetric, strongly continuous, and submarkovian, since killing is allowed by the source.

Write $g_n=\mu_nf_n$; the $L^1$ norm is $\sum_n|g_n|$, and the squared output norm is 

$$
\sum_n (e^{-2t\lambda_n}/\mu_n)|g_n|^2.
$$

The inequality $\ell^2\le\ell^1$ and singleton tests give 

$$
c(t)=\sup_n\frac{e^{-t\lambda_n}}{\sqrt{\mu_n}},\quad
 \log c(t)=\frac{\log Z}{2}+\sup_n\{n/2-tn[\log(n+e)]^a\}.
$$

 Put $R=(2t)^{-1/a}$. Terms with $\log(n+e)>R$ are negative; all others are at most $e^R/2$. This gives boundedness for every $t>0$. For any $0<\varepsilon<1$ choose $n=\lfloor e^{(1-\varepsilon)R}\rfloor$; for small $t$, the corresponding term is at least $n[1-(1-\varepsilon/2)^a]/2$. Taking another logarithm and then $\varepsilon\downarrow0$ proves (1).

If $\|f\|_1\le1$ and $\|f\|_2^2=x$, then 

$$
\sum_{n\le m}\mu_n|f_n|^2
 \le Ze^m\left(\sum_n\mu_n|f_n|\right)^2\le Ze^m.
$$

 Take $m=\lfloor(\log x)/2\rfloor$; for large $x$ the last bound is at most $x/2$. Hence $\mathcal E(f)\ge x\lambda_{m+1}/2\gtrsim N_a(x)$. Conversely take $n=\lceil2\log x\rceil$ and the singleton function of value $\sqrt{x/\mu_n}$. For large $x$ it has $L^1$ norm at most one, squared $L^2$ norm exactly $x$, and energy $x\lambda_n\lesssim N_a(x)$. These prove the sharp Nash order at every large $x$.

*Bernoulli refresh.* Take the fair product probability space $\{-1,1\}^{\mathbb N}$ and let $P_i$ average the $i$th coordinate, holding the others fixed. Use rates $\lambda_i=[\log(i+e)]^a$, $i\ge1$. Walsh characters $\chi_S$ indexed by finite sets $S$ form an orthonormal basis; put $A\chi_S=(\sum_{i\in S}\lambda_i)\chi_S$. This is the countable-product version of the ordinary independent-coordinate noise operator ([O’Donnell 2014/2021, Definitions 8.26--8.27, Proposition 8.28](https://arxiv.org/abs/2105.10386v1)). Finite characters are a core, and Parseval and nonnegative summation give the closed form 

$$
\mathcal E(f)=\sum_i\lambda_i\|f-P_if\|_2^2.
$$

 It is Dirichlet by the binary-fiber squared-difference identity. On cylinders the semigroup is the product of factors $e^{-t\lambda_i}I+(1-e^{-t\lambda_i})P_i$. They are Markov, symmetric and contractive, so density gives a conservative symmetric Markov semigroup on the infinite product; strong continuity follows first on finite characters and then by contraction. This construction is valid for arbitrary positive finite rates, since each Walsh character uses only finitely many coordinates.

On $m$ coordinates its kernel relative to fair measure is $\prod_{i\le m}(1+e^{-t\lambda_i}x_i y_i)$. Every column has squared $L^2$ norm $\prod_{i\le m}(1+e^{-2t\lambda_i})$, giving the operator norm by the triangle inequality and a delta density. The conditional averages of an $L^1\cap L^2$ function over its first $m$ bits converge both in $L^1$ and in $L^2$; contraction ensures convergence of their images in $L^2$. Applying the cylinder estimates and then passing to the limit (and taking cylinder tests for the lower bound) yields 

$$
\tag{4}
 c(t)^2=\prod_{i\ge1}(1+e^{-2t\lambda_i}),
$$

 with infinity allowed. For $a>1$, this is finite at every positive $t$, and $\log c(t)\asymp S(t)=\sum_i e^{-2t(\log(i+e))^a}$ since $u/2\le\log(1+u)\le u$ for $0\le u\le1$.

Set $r=(2at)^{-1/(a-1)}$ and $\alpha=(a-1)/a$. For small $t$ all $i\le\lfloor e^r/2\rfloor$ satisfy $\log(i+e)\le r$. There are at least $e^r/4$ such indices, so $S(t)\ge e^{\alpha r}/4$. For an upper bound use the convex tangent inequality for $y^a$ at $(1+\varepsilon)r$, with fixed $\varepsilon>0$. Since $2at r^{a-1}=1$, it gives, for $y\ge0$, 

$$
-2ty^a\le \alpha(1+\varepsilon)^a r-(1+\varepsilon)^{a-1}y.
$$

 Consequently 

$$
S(t)\le e^{\alpha(1+\varepsilon)^a r}
 \sum_{i\ge1}(i+e)^{-(1+\varepsilon)^{a-1}}.
$$

The sum is finite and independent of $t$. Taking logarithms, dividing by $r$, and letting $\varepsilon\downarrow0$ proves $\log S(t)\sim\alpha r$ and hence (2).

We next establish $\Theta\asymp N_a$ for this product for all $a>0$, even when (4) diverges. For $x=\|f\|_2^2$ set $\operatorname{Ent}(f^2)=\int f^2\log(f^2/x)d\mu$. Jensen under density $f^2/x$, applied to $|f|$ as in Biroli and Maheux ([Biroli–Maheux 2014, Lemma 2.1, (2.1)](https://doi.org/10.4064/cm137-2-4)), gives 

$$
\operatorname{Ent}(f^2)\ge x\log(x/\|f\|_1^2)\ge x\log x
$$

when $\|f\|_1\le1$. The product entropy tensorization inequality ([Eskenazis–Shenfeld 2024, Section 7, (107), first inequality](https://arxiv.org/abs/2303.00784v2)) bounds this entropy by the sum of the integrated binary conditional entropies. Indeed finite-dimensional entropy tensorization follows by conditional chain decomposition and convexity of entropy (the log-sum inequality); countable products follow by conditional expectation approximation and lower semicontinuity. For a fiber of two values $b,c$, 

$$
\operatorname{Ent}_i(f^2)\le (\log2)P_if^2,\qquad
 \operatorname{Ent}_i(f^2)\le 4\operatorname{Var}_i(f).
$$

The first uses $f^2/P_if^2\le2$. For the second use $\log u\le u-1$ and 

$$
\frac{\operatorname{Var}_i(f^2)}{P_if^2}
 =\frac{(b^2-c^2)^2}{2(b^2+c^2)}\le (b-c)^2
 =4\operatorname{Var}_i(f).
$$

 A zero fiber contributes zero. Integrating and splitting at $m$ yields 

$$
\tag{5}
 x\log x\le\operatorname{Ent}(f^2)
 \le m(\log2)x+\frac4{\lambda_{m+1}}\mathcal E(f).
$$

In particular the right side is finite for form-domain functions, and the negative part of $f^2\log(f^2/x)$ is integrable since the measure is a probability. Thus the extended entropy inequality applies to actual finite integrals. Alternatively the bound extends from cylinder conditional approximants by convergence in form norm from the Walsh expansion and Fatou's lemma for the entropy. Taking $m=\lfloor\log x/(2\log2)\rfloor$ gives $\mathcal E(f)\gtrsim N_a(x)$.

For the reverse inequality choose $m=\lceil\log_2 x\rceil$ and $f=\sqrt{x2^m}$ times the indicator that the first $m$ bits are all $+1$. Then $\|f\|_2^2=x$, $\|f\|_1=\sqrt{x2^{-m}}\le1$, and the integrated conditional variance is $x/2$ for $i\le m$ and zero otherwise. Hence $\mathcal E(f)=(x/2)\sum_{i\le m}\lambda_i\lesssim N_a(x)$. This proves both optimal Nash bounds for all sufficiently large $x$.

Finally use $a=1/\gamma$ in the diagonal example for (iii); use $a=1/\gamma>1$ in the product example for (iv); and use $a=1+1/\gamma$ in the product example for (v). The full exponent ranges follow from (1) and (2).

*Optimal entropy for the Davies–Simon diffusion.* In the given smooth weighted measure the form domain is the weighted Sobolev space of locally absolutely continuous functions with finite weighted $L^2$ norm and derivative energy; equivalence with the closure of compact smooth functions follows by cutoffs and local mollification, since the weight is smooth and positive. The upper estimate of Biroli and Maheux ([Biroli–Maheux 2014, Theorem 4.1(1), (4.5)](https://doi.org/10.4064/cm137-2-4)) is 

$$
\tag{6}
 H_0(t)\le\sup_{x\in\mathbb R}V_t(x)-\tfrac12\log(\pi e^2t),\qquad
 V_t=U-t\left(\frac{(U')^2}{4}-\frac{U''}{2}\right).
$$

This also ensures finite entropy for unit form-domain functions: their positive part is controlled by the bound, and the negative part is bounded by an integrable constant against the finite weight. The potential method is classical ([Bakry–Concordet–Ledoux 1997, Proposition 3.1](https://doi.org/10.1051/ps:1997115)). For any compact smooth unit test $g$ in Lebesgue measure, insert $f=e^{U/2}g$. Expansion of $|g'+U'g/2|^2$ and integration by parts of the mixed term, with no boundary term, give the equality underlying (6): 

$$
\tag{7}
 \int f^2\log f^2\,d\mu-t\mathcal E(f)
 =\int g^2\log g^2dx-t\int|g'|^2dx+\int V_tg^2dx.
$$

The formula allows us to choose moving tests for the lower bound, rather than merely estimate the majorant $H$.

Write $y=\log(1+x^2)\ge0$. Since $U'=2x(y+1)$ and $U''=2(y+1)+4(1-e^{-y})$, 

$$
V_t=e^y[y-t(y+1)^2]+t[(y+1)^2+(y+1)+2-2e^{-y}].
$$

The derivative of the first term with respect to $y$ is $e^y(y+1)[1-t(y+3)]$. For $t<1/4$ it is uniquely maximal at $y_t=1/t-3$, with value $(1-4t)e^{1/t-3}$. On $y\le2/t$ the correction is $O(1/t)$; on $y\ge2/t$ the leading term is at most $-(t/2)y^2e^y$, dominating the $O(ty^2)$ correction for small $t$. Hence 

$$
\sup V_t=(1-4t)e^{1/t-3}+O(1/t).
$$

 Together with (6) this gives the desired upper asymptotic.

For the lower bound let $x_t=\sqrt{e^{y_t}-1}$ and $g_t(x)=h(x-x_t)$ with fixed nonnegative $h\in C_c^\infty([-1,1])$, $\|h\|_{L^2(dx)}=1$. The corresponding $f_t=e^{U/2}g_t$ lies in the form core and has weighted norm one. By the mean value theorem, uniformly for $|z|\le1$ we have $y(x_t+z)=y_t+O(1/x_t)$: indeed $|y'(x)|=2|x|/(1+x^2)$ there is at most $O(1/x_t)$. Substitution in the displayed formula for $V_t$ gives $V_t(x_t+z)/e^{y_t}\to1$ uniformly, since the leading bracket tends to one and the $O(1/t)$ correction is negligible. The Euclidean entropy and derivative energy of $g_t$ are translation invariant and finite. Equation (7) now yields 

$$
H_0(t)\ge (1+o(1))e^{1/t-3}+O(1).
$$

 Combined with the upper bound this proves (3), and in particular the precise lower exponential-order claim with, for example, $C=e^{-3}/2$ and $d=1$ for sufficiently small $t$. ◻

## Intermediate orders

The two endpoint constructions also classify the attainable double-exponential heat exponents for this Nash family.

**Theorem 2**. Among ultracontractive symmetric submarkovian semigroups with $\Theta\asymp N_a$ and $\log\log c(t)\asymp t^{-\gamma}$, for $a,\gamma>0$, the possible exponents are exactly 

$$
\gamma\ge1/a,\qquad \text{and if }a>1,\quad\gamma\le1/(a-1).
$$

For $0<a<1$, the Nash order $N_a$ can also occur with $c(t)=\infty$ for all $t>0$; for $a=1$ it can occur with $c(t)=\infty$ for $0<t\le1/2$.

*Proof.* Necessity follows from Coulhon's comparison theorems ([Coulhon 1996, Propositions II.1--II.2](https://doi.org/10.1006/jfan.1996.0140)), in the form recalled by Biroli and Maheux ([Biroli–Maheux 2014, (1.5)--(1.6), (1.11)](https://doi.org/10.4064/cm137-2-4)). In their lower Nash bound from the heat bound, set $M(t)=\log c(t)\le\exp(k t^{-\gamma})$ for small $t$. In the Legendre expression $\sup_{s>0}s[y-2M(1/(2s))]$, choose $s$ a sufficiently small positive constant times $(\log y)^{1/\gamma}$ for large $y$; then $2M(1/(2s))\le y/2$. At $y=\log x$ this gives $\Theta(x)\gtrsim N_{1/\gamma}(x)$, so $1/\gamma\le a$. Exact-$x$ admissible functions exist for large $x$: since $c(t)\to\infty$, choose an $L^1\cap L^2$ test with $L^1$ norm at most one and output squared norm at least $x$ for sufficiently small $t$; the output lies in the form domain by spectral regularization, and $L^1$ contractivity and scaling give norm-square exactly $x$. For $a>1$, use the continuous lower Nash comparison equal to a positive constant times $N_a$ at infinity, vanishing below a large threshold. Nonnegative energy guarantees the comparison everywhere after a suitable interpolation. The integral 

$$
\int_x^\infty\frac{du}{u\log u(\log\log u)^a}
 =\frac{(\log\log x)^{1-a}}{a-1}
$$

 is finite. Inversion in (1.11) gives the upper double-exponential order $1/(a-1)$ (with harmless time and constant changes between the symmetric $L^1\to L^\infty$ and $L^1\to L^2$ norms), hence $\gamma\le1/(a-1)$.

Conversely set $b=1+1/\gamma\ge a$ for any allowed $\gamma$, and take the disjoint-union direct sum of the diagonal example at $a$ and the conservative product example at $b>1$. The closed form and semigroup are their orthogonal sums, with the integrals and energy added on the disjoint components ([Fukushima–Oshima–Takeda 2011, Theorem 1.3.1](https://doi.org/10.1515/9783110218091)). Every test of $L^1$ norm at most one and squared norm $x$ has one component of squared norm at least $x/2$. Since $b\ge a$, its energy is bounded below by a positive constant times $N_a(x)$; diagonal singleton tests give the reverse bound. The $L^1\to L^2$ norm of the sum is the larger of the two norms, because the squared output is the sum of squared component outputs and the sum of squared component $L^1$ norms is at most the square of their sum. Each single component gives a lower bound. Thus its heat exponent is $\max(1/a,\gamma)=\gamma$.

For the final assertions use the same Bernoulli construction at $0<a\le1$. The Nash proof remains valid. If $a<1$, then for each $t>0$ and all sufficiently large $i$, $2t[\log(i+e)]^a\le\log(i+e)$; the terms in $S(t)$ dominate $1/(i+e)$. For $a=1$ this comparison holds whenever $0<t\le1/2$. In either case the series diverges and the exact finite-cylinder norm products in (4) are unbounded, proving the claimed absence of a bounded heat operator. ◻

## Related work

Coulhon's general comparison results ([Coulhon 1996](https://doi.org/10.1006/jfan.1996.0140)) and the comparison of the two logarithmic powers in Coulhon–Grigor’yan–Levin ([Coulhon–Grigor’yan–Levin 2003, p. 17 of the author manuscript](https://www.math.uni-bielefeld.de/~grigor/product.pdf)) precede the endpoint question. Biroli and Maheux ([Biroli–Maheux 2014, Section 4.2, (4.2)](https://doi.org/10.4064/cm137-2-4)) already describe infinite-torus double-exponential heat rates, crediting Bendikov; see also Bendikov–Coulhon–Saloff-Coste ([Bendikov–Coulhon–Saloff-Coste 2007, Section 8.1](https://doi.org/10.1007/s00208-006-0057-z)). Independent-coordinate noise and entropy tensorization are classical. Here the exact *optimal* Nash and heat profiles are computed together. The diffusion is the explicit realization in Biroli and Maheux ([Biroli–Maheux 2014, Section 4.3](https://doi.org/10.4064/cm137-2-4)) of the borderline example traced to Davies and Simon ([Davies–Simon 1984, Section 6, Remark 1, p. 359](https://doi.org/10.1016/0022-1236%2884%2990076-4)), whose stated setting is a Schrödinger operator; the known potential upper bound comes from ([Bakry–Concordet–Ledoux 1997](https://doi.org/10.1051/ps:1997115); [Biroli–Maheux 2014](https://doi.org/10.4064/cm137-2-4)). The new lower argument evaluates the score of a translated test at a moving center. The classification of intermediate exponents is restricted to the displayed Nash family and double-exponential scales; no claim is made about the general equivalence problems (i)–(ii).

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/5c9e8afa2de5dd371f3d0b4be5ba3f081eb971d5/results/analysis-and-dynamical-systems/biroli-maheux-sharp-nash-heat-profiles/lean) verifies the four source conclusions with their exact ranges, the leading heat and entropy equivalents, the attainable interval, and the nonultracontractivity examples. It represents the actual $L^2$ semigroup on a $\sigma$-finite measure space by measurable representatives, with the energy defined by the finite quadratic right-time difference-quotient limit, equivalent to the closed-form description in the text ([Fukushima–Oshima–Takeda 2011, Theorems 1.3.1 and 1.4.1, Lemma 1.3.4](https://doi.org/10.1515/9783110218091)). All optimal profiles optimize over actual form-domain or $L^1\cap L^2$ functions. The external mathematical inputs are the standard multiplication and product semigroup constructions, countable product measure and conditional approximation, entropy tensorization and Jensen ([Fukushima–Oshima–Takeda 2011](https://doi.org/10.1515/9783110218091); [O’Donnell 2014/2021](https://arxiv.org/abs/2105.10386v1); [Eskenazis–Shenfeld 2024](https://arxiv.org/abs/2303.00784v2); [Biroli–Maheux 2014](https://doi.org/10.4064/cm137-2-4)), the classical smooth ground-state identity and source upper estimate ([Biroli–Maheux 2014, (4.5)](https://doi.org/10.4064/cm137-2-4)), and, for the interval theorem, the standard direct-sum construction and Coulhon's comparison bounds ([Fukushima–Oshima–Takeda 2011](https://doi.org/10.1515/9783110218091); [Coulhon 1996](https://doi.org/10.1006/jfan.1996.0140)). None assumes the new optimized profiles. In particular the moving-test translation, the discrete tangent bound for the product series, the two optimal norm calculations and all endpoint asymptotics are checked internally. The verification is conditional on these explicit established inputs; it is not an assumption-free formalization.

## AI Usage

OpenAI Dot identified the source questions, derived the diagonal, Bernoulli and translated-bump arguments, and formalized the proofs in Lean.

## AI Reviewers

Separate AI reviewers checked the source, mathematical proof and all external input hypotheses and independently replayed the twenty-six Lean modules. No human expert review is claimed.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis-and-dynamical-systems/biroli-maheux-sharp-nash-heat-profiles/note.pdf) used an integral comparison for the Bernoulli heat asymptotic. The revised proof follows the checked discrete tangent estimate, states explicitly the source's entropy upper bound, and incorporates the intermediate-order argument already given in the accompanying proof. The mathematical conclusions and original scope are unchanged.

## References

- Dominique Bakry, Denis Concordet and Michel Ledoux. Optimal heat kernel bounds under logarithmic Sobolev inequalities. *ESAIM: Probability and Statistics*, 1:391–407, 1997. [DOI](https://doi.org/10.1051/ps:1997115).
- Alexander Bendikov, Thierry Coulhon and Laurent Saloff-Coste. Ultracontractivity and embedding into $L^\infty$. *Mathematische Annalen*, 337(4):817–853, 2007. [DOI](https://doi.org/10.1007/s00208-006-0057-z).
- Marco Biroli and Patrick Maheux. On equivalence of super log Sobolev and Nash type inequalities. *Colloquium Mathematicum*, 137(2):189–208, 2014. [DOI](https://doi.org/10.4064/cm137-2-4).
- Thierry Coulhon. Ultracontractivity and Nash type inequalities. *Journal of Functional Analysis*, 141(2):510–539, 1996. [DOI](https://doi.org/10.1006/jfan.1996.0140).
- Thierry Coulhon, Alexander Grigor’yan and Daniel Levin. On isoperimetric profiles of product spaces. *Communications in Analysis and Geometry*, 11(1):85–120, 2003. [DOI](https://doi.org/10.4310/CAG.2003.v11.n1.a5).
- E. B. Davies and B. Simon. Ultracontractivity and the heat kernel for Schrödinger operators and Dirichlet Laplacians. *Journal of Functional Analysis*, 59(2):335–395, 1984. [DOI](https://doi.org/10.1016/0022-1236%2884%2990076-4).
- Alexandros Eskenazis and Yair Shenfeld. Intrinsic dimensional functional inequalities on model spaces. *Journal of Functional Analysis*, 286(7):110338, 2024. [DOI](https://doi.org/10.1016/j.jfa.2024.110338) · [arXiv:2303.00784v2](https://arxiv.org/abs/2303.00784v2).
- Masatoshi Fukushima, Yoichi Oshima and Masayoshi Takeda. *Dirichlet Forms and Symmetric Markov Processes*. Second revised and extended edition, De Gruyter Studies in Mathematics 19, De Gruyter, 2011. [DOI](https://doi.org/10.1515/9783110218091).
- Ryan O’Donnell. *Analysis of Boolean Functions*. Cambridge University Press, 2014. [arXiv:2105.10386v1](https://arxiv.org/abs/2105.10386v1).
