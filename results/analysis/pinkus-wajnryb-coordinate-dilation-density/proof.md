# Density of coordinatewise dilates of powers of a polynomial (1995)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

## Original question

For a fixed real polynomial $g$ in $d$ variables, Pinkus and Wajnryb [1995, §2, pp. 321–322](https://www.mathnet.ru/eng/rm1061) define

$$
\mathcal P_2(g)=\operatorname{span}_{\mathbb R}\{g(a_1x_1,\ldots,a_dx_d)^k:a\in\mathbb R^d,\ k=0,1,\ldots\}.
$$

The closure is in $C(\mathbb R^d)$ for uniform convergence on compact sets; all real dilation parameters and the zeroth power are allowed. The authors establish density for exactly the non-even polynomials in one variable, and [ask in §5, p. 339](https://www.mathnet.ru/links/3a34258fbd34201e4870b0f860ba4aae/rm1061_eng.pdf#page=21):

> We do not know how to characterize such $g$ when $d\geq2$.

The original question is about closure rather than equality to the entire polynomial ring, for which their Proposition 5.1 gives a different and stronger condition.

## Theorem

For every real polynomial $g\in\mathbb R[x_1,\ldots,x_d]$, $d\ge1$, the following are equivalent:

1. $\overline{\mathcal P_2(g)}=C(\mathbb R^d)$ in the compact-open topology.
2. For every $i\in\{1,\ldots,d\}$, its one-coordinate restriction $t\mapsto g(te_i)$ is not even.
3. For each $i$, the polynomial $g$ has a pure monomial $x_i^{m_i}$ with nonzero coefficient and odd positive integer $m_i$.

Condition (3) is a finite coefficient test. The original question is completely answered, not just for nonnegative coefficients or homogeneous polynomials. No assumption of nonzero linear terms is needed.

## Monomial spans and necessity

For a polynomial $p(x)=\sum_\nu c_\nu x^\nu$, the span of its coordinate dilations $p(a_1x_1,\ldots,a_dx_d)$ is exactly the span of monomials $x^\nu$ for which $c_\nu\ne0$. This is Pinkus–Wajnryb Lemma 2.4, p. 323. To see this directly, in the finite-dimensional span of those monomials, any linear functional vanishing on all dilations gives a polynomial identity $\sum_\nu c_\nu L(x^\nu)a^\nu=0$ for every $a\in\mathbb R^d$, hence vanishes on each monomial. Consequently, if
$$
\Lambda(g)=\{\nu\in\mathbb Z_{\ge0}^d:
                [x^\nu]g^k\ne0\text{ for some }k\ge0\},
$$
then $\mathcal P_2(g)=\operatorname{span}\{x^\nu:\nu\in\Lambda(g)\}$, where $g^0=1$, even when $g=0$.

If $t\mapsto g(te_i)$ is even, every generator restricts to an even function on the i-th coordinate axis. Thus all uniform limits on the compact segment $[-1,1]e_i$ are even there, and cannot approximate $x_i$. This includes the zero and constant-polynomial cases. The equivalence of (2) and (3) is just coefficient comparison.

## Coefficient fibers of powers

Let $x'\in\mathbb R^s$, $y\in\mathbb R$, and $g(x',y)=G(y)+H(x',y)$, where $G(y)=g(0,y)$ is non-even and $H(0,y)=0$. Let $\alpha\in\mathbb Z_{\ge0}^s$ be such that $[x'^\alpha]g(x',0)^{k_0}\ne0$ for some $k_0\ge0$. Define
$$
\Lambda_\alpha=\{j\in\mathbb Z_{\ge0}:[x'^\alpha y^j]g(x',y)^k\ne0
                                \text{ for some }k\ge0\}.
$$
Then $0\in\Lambda_\alpha$, and $\Lambda_\alpha$ contains a full infinite tail of an arithmetic progression of positive even integers and one of positive odd integers.

Proof. Set $m=|\alpha|$, $B_r(y)=[x'^\alpha]H(x',y)^r$ for $0\le r\le m$, with the convention $H^0=1$. Since every monomial of $H$ has positive $x'$-degree, the coefficient vanishes for $r>m$. At least one $B_r$ is nonzero: otherwise the coefficient in $g(x',0)^{k_0}$ would vanish by the binomial expansion (using $r\le\min(k_0,m)$). For every integer $k\ge m$,
$$
Q_k(y):=[x'^\alpha]g(x',y)^k
  =G(y)^k R(k,y),\qquad
R(k,y)=\sum_{r=0}^{m}\binom{k}{r}\frac{B_r(y)}{G(y)^r}. \tag{1}
$$
As a polynomial in the indeterminate $k$ over the field $\mathbb R(y)$, $R\ne0$, since the binomial polynomials $\binom{k}{r}$ have distinct degrees and all nonzero coefficient functions cannot cancel.

Write $D=\deg G\ge1$, let $a\ne0$ be its leading coefficient and put
$$
c=\max_{B_r\ne0}(\deg B_r-rD)\in\mathbb Z.
$$
At infinity, each rational function $B_r/G^r$ has a well-defined formal Laurent series in $z=y^{-1}$, with highest y-degree at most c. Accordingly
$$
R(k,y)=y^c\sum_{j\ge0}r_j(k)y^{-j},
\qquad r_j(k)\in\mathbb R[k].
$$
The leading coefficient $r_0(k)$ is the sum of the nonzero leading Laurent coefficients times $\binom{k}{r}$ over those r attaining the maximum c. It is a nonzero polynomial by the same independence. Write
$G(y)=a y^D(1+U(y^{-1}))$, where $U(z)\in z\mathbb R[z]$. For each fixed nonnegative integer j, define
$$
L_j(k)=[z^j](1+U(z))^k\sum_{h\ge0}r_h(k)z^h.
$$
The generalized binomial expansion is formal and finite at each fixed z-degree: $[z^j](1+U)^k$ is a polynomial in k, since terms indexed by $r>j$ vanish. Hence $L_j(k)$ is polynomial in k, and $L_0=r_0\ne0$. For integer $k\ge m$, (1) gives the exact coefficient
$$
[y^{Dk+c-j}] Q_k(y)=a^k L_j(k)
\quad\text{whenever }Dk+c-j\ge0. \tag{2}
$$
In particular every sufficiently large integer k gives $Dk+c-j\in\Lambda_\alpha$ whenever $L_j$ is not identically zero. This follows because a nonzero real polynomial has only finitely many integer roots. No sign assumption on g is used and all cancellation is included.

If D is odd, j=0 suffices: taking even and odd k separately gives both parity progressions, of common difference $2D$.

Suppose now D is even. We show that $L_j$ is nonzero for at least one odd j. If not, then every nonzero coefficient of $Q_k$ has exponent congruent to c modulo 2, for every sufficiently large integer k. Indeed its Laurent expansion after factoring $a^k y^{Dk+c}$ has only even powers of $1/y$, and $Q_k$ is a genuine polynomial. Thus
$$
G(y)^kR(k,y)=(-1)^c G(-y)^kR(k,-y) \tag{3}
$$
as a polynomial/rational identity for each such k.

Because G is not even and has even degree, it is neither even nor odd. Therefore the nonzero polynomial $G(y)^2-G(-y)^2$ has only finitely many roots. Choose a real $y_0>0$ off these roots, the zeros of $G(\pm y_0)$, and the zeros and poles of the leading-in-k coefficient of $R(k,\pm y_0)$. These exclusions are finite, as that coefficient is a nonzero rational function. Then both $R(k,y_0)$ and $R(k,-y_0)$ are nonzero polynomials in k; in particular they are nonzero for all sufficiently large integers k. From (3),
$$
\left|\frac{G(y_0)}{G(-y_0)}\right|
 =\left|\frac{R(k,-y_0)}{R(k,y_0)}\right|^{1/k}.
$$
The right side tends to one: for nonzero fixed real polynomials of degrees p and q their ratio is asymptotic to a nonzero constant times $k^{p-q}$, whose positive kth root tends to one. The left side is not one by choice of $y_0$, a contradiction. Hence some odd j has $L_j\ne0$. Together with j=0, (2) gives arithmetic progressions of both parities, of common difference D. Finally $0\in\Lambda_\alpha$ by the hypothesis on $k_0$. This proves the lemma, including $\alpha=0$.

## Approximation on signed cubes

The source p. 339 states the univariate real-interval Müntz criterion: for a set $\Lambda\subset\mathbb Z_{\ge0}$ containing 0, span of the monomials $y^j$, $j\in\Lambda$, is dense on every compact interval if the reciprocal sums of its positive even and positive odd exponents both diverge (and conversely). The lemma gives this since a full arithmetic progression of positive integers has a divergent reciprocal sum. In fact an elementary proof suffices here: both progressions can be chosen with a common positive even step $s$, and positive starts $e,o$ of even and odd parity. On $[-M,M]$ for $M>0$, split a continuous target into its even and odd parts and subtract the even part's constant value at zero. For either remaining part $f$ of parity $r=e$ or $r=o$, $f(0)=0$. On $[0,M]$ multiply $f$ by a continuous cutoff zero near 0, one outside a small neighborhood, obtaining $f_\delta$ arbitrarily close to $f$. Then $f_\delta(t)/t^r$ extends continuously by zero at 0. Since $t\mapsto t^s$ is a homeomorphism of $[0,M]$ onto $[0,M^s]$, approximate that quotient uniformly by $P(t^s)$ with a real polynomial $P$. Multiplication by $t^r$ gives arbitrarily close approximation; extending with its parity to negative y gives the same uniform error. The functions $y^rP(y^s)$ and constants lie in the specified monomial span. This proves the needed density without invoking multivariate Müntz or a stronger general theorem.

We induct on d. For d=1 the original authors already give the one-dimensional answer; alternatively the fiber lemma with no x'-variables, $\alpha=0$, and $k_0=0$, and the preceding density argument prove it. Suppose d≥2 and (2) holds for all coordinates. Write $g(x',y)$ as above, and let $g_0(x')=g(x',0)$. Its $d-1$ coordinate restrictions are the original ones, hence all non-even. Define
$\Lambda(g_0)$ as in the monomial-extraction paragraph. By the induction hypothesis and monomial extraction, span of $x'^\alpha$, $\alpha\in\Lambda(g_0)$, is dense on each cube $[-M,M]^{d-1}$.

Fix $\alpha\in\Lambda(g_0)$. The fiber lemma and monomial extraction imply that $x'^\alpha y^j\in\mathcal P_2(g)$ for all $j\in\Lambda_\alpha$, and the one-variable density implies, by multiplication by the bounded factor $x'^\alpha$, that the uniform closure on $[-M,M]^d$ contains $x'^\alpha\psi(y)$ for any continuous $\psi$ on $[-M,M]$. This claim is only for represented $\alpha$, not all multi-indices. For any polynomial $p(x')$ and any such $\psi$, approximate p uniformly by linear combinations of represented $x'^\alpha$ using the induction hypothesis. Multiplication by bounded $\psi$ preserves convergence, so this closure contains $p(x')\psi(y)$. In particular it contains every multivariate monomial and thus all polynomials. Multivariate Weierstrass/Stone–Weierstrass approximation then gives the entire $C([-M,M]^d)$. Since each compact subset of $\mathbb R^d$ lies in some cube, this proves compact-open density. Necessity already proved. $\square$

Example: $g(x,y)=x^2+y^2+x^3+y^3-7xy$ gives density, even though $\partial_xg(0)=\partial_yg(0)=0$ and the space cannot equal the entire polynomial ring by Proposition 5.1. This distinguishes the newly answered closure problem from the earlier algebraic result.

## Related Work

Pinkus and Wajnryb’s [1995 paper, Lemma 2.4 and p. 339](https://www.mathnet.ru/eng/rm1061) already establishes monomial extraction and gives the one-dimensional criterion. Their [separate 1995 spanning paper](https://pinkus.net.technion.ac.il/files/2021/02/mppw.pdf) concerns translations, as does the class $\mathcal P_1$ in Section 4. McKinley–Shekhtman [2017](https://doi.org/10.1090/proc/13196) answer two questions about translated powers; the authors’ [2017 chapter, Theorem 3.1](https://doi.org/10.1007/978-3-319-59912-0_13) explicitly attributes the theorem to that paper and reproduces its three equivalent conditions: failure to span the polynomial ring, existence of a differential-polynomial annihilator, and non-density. These are precisely Questions 2 and 4 of Pinkus–Wajnryb, p. 334, not the coordinate-dilation question of p. 339. Their [2021 gradient paper](https://doi.org/10.1007/978-3-030-57464-2_9) also concerns translated powers. Pinkus’s [2005 survey, Theorem 6.9](https://arxiv.org/abs/math/0501328) discusses the translated-power problem and separately surveys the general multivariate Müntz problem.

[Kroó (1994)](https://doi.org/10.1090/S0002-9939-1994-1181170-4) gives geometric sufficient conditions for multivariate Müntz density. [Long, Hexagon 2612.07128v2 (2026), Corollary 2 and §1.1](https://hexagonmath.org/pdf/2612.07128v2#page=2) treats positive exponent pairs away from coordinate axes and continuous targets vanishing on those axes; the discussion describes Kroó’s recursive condition for compact subsets of the open positive orthant. These are related results on general exponent sets rather than the present axis test for a fixed polynomial on all signed cubes. The additional ingredient here is the coefficient-fiber lemma, which establishes both parity progressions despite arbitrary coefficient cancellation. We claim no separate novelty for the one-dimensional result, monomial extraction, or general Müntz approximation.

## AI Usage

OpenAI Dot developed the coefficient-fiber argument and the density characterization, and prepared the exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original question, the coefficient and parity arguments, the induction, and relevant prior work.

## References

[Full bibliography](refs.bib).
