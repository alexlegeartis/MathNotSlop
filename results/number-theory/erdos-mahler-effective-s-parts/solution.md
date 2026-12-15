# Erdős’s Question on Mahler’s Bound (1976)

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

**Abstract.** Erdős asked for an effective version of Mahler’s bound on the part of a product of consecutive integers supported on a fixed set of primes. We give an explicit threshold and a loss in the exponent that tends to zero. The proof uses the two-dimensional case of the effective Subspace Theorem. A separate estimate from effective abc is uniform in the set of primes after retaining a radical factor.

## 1. Erdős’s question

For a finite set $S$ of primes and an integer $N\ne0$, let $[N]_S$ be the largest divisor of $|N|$ supported on $S$. Write $P_S=\prod_{p\in S}p$ and $F_k(n)=\prod_{j=1}^k(n+j)$. Erdős [1, p. 30] records Mahler’s bound $[F_k(n)]_S<n^{1+\varepsilon}$ for sufficiently large $n$, with $k$ and $S$ fixed. He asks whether the threshold is computable and whether $\varepsilon$ can be replaced by a specified function tending to zero. These are the questions after equation (15) of [1]. The conjecture in the next paragraph, now Erdős Problem #933, is a different question.

**Theorem 1.** Let $k,m\ge1$, let $S$ be any finite set of primes, and put
$$
 B_k(m)=2^{\,2^7(16(k+5))^{76}m^6(\lfloor\log_2(2m)\rfloor+1)^7}.
$$
For every integer $n\ge2$ with $\log n>B_k(m)(1+\log k+\log P_S)$,
$$
 [F_k(n)]_S<(k-1)!\,n^{1+1/m}.
\tag{1}
$$
All logarithms without a subscript are natural.


For any prescribed $\varepsilon>0$, take $m$ with $1/m<\varepsilon$ and increase the threshold if necessary to absorb the factorial. One can also let $m$ grow with $n$. For example, let $m(n)$ be the largest integer $m\ge1$ passing the threshold in the theorem. For a computation using integer comparisons alone, replace $\log n$ in that test by the lower bound $\lfloor\log_2 n\rfloor/2$, and replace $\log k$ and $\log P_S$ by the upper bounds $\lfloor\log_2 k\rfloor+1$ and $\lfloor\log_2 P_S\rfloor+1$. In either case, once $m(n)$ is defined, take
$$
 \varepsilon_{k,S}(n)=\frac{1}{m(n)}+\frac{\log((k-1)!)}{\log n}.
\tag{2}
$$
For fixed $k,S$, this is $O_k((\log\log\log n)^{7/6}/(\log\log n)^{1/6})$. Indeed, after taking a base-two logarithm, the required bound on $B_k(m)$ reduces to bounding $m^6(\log(2+m))^7$ by a sufficiently small multiple of $\log_2\!\big(\log n/(1+\log k+\log P_S)\big)$. The same argument yields a vanishing loss for moving $S$ whenever $\log P_S=o(\log n)$.

## 2. Proof of Theorem 1

We use the effective Subspace Theorem of Alpöge, an anonymous collaborator and Claude [2, 3]. Only its following two-dimensional consequence is needed.

**Lemma 2.** Let $K$ be a number field of degree $D$, let $\mathcal L$ be a list of $R$ linear forms in two variables over $K$, and let $T$ be a finite set of finite places. At every infinite place and every place in $T$, choose two linearly independent forms from $\mathcal L$. For $x\in K^2\setminus\{0\}$, let $\Lambda(x)$ be the product of the two normalized values $|L(x)|_v/\|x\|_v$ at each chosen place, with weights $1$ and $2$ at real and complex places, respectively. At finite places use $|z|_v=(Nv)^{-\operatorname{ord}_v(z)}$, without an additional weight. Let $h$ be the absolute logarithmic projective height, and let $h_{\mathcal L}=\max_{aX+bY\in\mathcal L}h(1:a:b)$.

If
$$
 h(x)>B(R,D,m)\left(1+h_{\mathcal L}+\log|\operatorname{disc}K|+
                     \sum_{v\in T}\log Nv\right),
$$
where
$$
 B(R,D,m)=2^{(16(R+3))^{76}(D+1)^7m^6(\lfloor\log_2((D+1)m)\rfloor+1)^7},
$$
then $\Lambda(x)>\exp(-(2+1/m)D h(x))$.


**Proof.** If the asserted strict inequality failed, the effective Subspace Theorem would produce a nonzero vector $y$ orthogonal to $x$ with $h(y)\le144(1+h_{\mathcal L})$. In dimension two, $y$ is a scalar multiple of $(x_2,-x_1)$, hence $h(y)=h(x)$. This contradicts the height threshold since $B(R,D,m)>144$. $\square$

**Proof of Theorem 1.** Take $K=\mathbb Q$, $x=(n,1)$, and the list $X,Y,X+Y,\ldots,X+kY$. Thus $h(x)=\log n$, $h_{\mathcal L}=\log k$, and $B(k+2,1,m)=B_k(m)$. At infinity use $X,Y$, contributing $1/n$. For each $p\in S$ choose an index $j_p$ maximizing $v_p(n+j)$ and use $X+j_pY,Y$, contributing $p^{-v_p(n+j_p)}$.

For $j\ne j_p$, the maximality of $j_p$ gives $v_p(n+j)\le v_p(j-j_p)$. The sum of these other valuations is therefore at most
$$
 v_p\big((j_p-1)!(k-j_p)!\big)\le v_p((k-1)!).
$$
Multiplying over $S$ and including infinity gives $\Lambda(x)\le(k-1)!/(n[F_k(n)]_S)$. The lemma gives $\Lambda(x)>n^{-2-1/m}$. Combining the two bounds proves (1). $\square$

## A. Squarefree polynomials and binary forms

Let $f\in\mathbb Z[T]$ be nonconstant and squarefree, and let $F\in\mathbb Z[X,Y]$ be a squarefree homogeneous form of degree $d\ge3$. For all nonzero values, above a computable threshold depending on the polynomial, $S$, and $m$, the same proof gives
$$
 [f(n)]_S<C_f\,\max(2,|n|)^{1+1/m},
\tag{3}
$$
and, for primitive integer pairs $(u,v)$ with $H=\max(|u|,|v|)$,
$$
 [F(u,v)]_S<C_F |F(u,v)|\,H^{2+1/m-d}.
\tag{4}
$$
The constants $C_f,C_F$ can be chosen independently of $m,S$. Since $|F(u,v)|\le \|F\|_1H^d$, (4) gives the exponent $(2+1/m)/d$ in terms of the value. Likewise $|f(n)|\asymp_f |n|^{\deg f}$ gives the exponent $(1+1/m)/\deg f$ in (3). These are effective versions of the squarefree estimates of Bugeaud, Evertse and Győry [4].

**Proof of (3).** Write $a\ne0$ for the leading coefficient of $f$, $d=\deg f$, and set $P(T)=a^{d-1}f(T/a)$, a monic polynomial in $\mathbb Z[T]$. Let $\alpha_1,\ldots,\alpha_d$ be its distinct integral roots in a splitting field $K$; let $\Delta=\operatorname{disc}P\ne0$. Put $x=(an,1)$, $H_x=\max(1,|an|)>1$, $L=(X,Y,X-\alpha_1Y,\ldots,X-\alpha_dY)$, and take $T$ to be all places over S. The infinite frame $X,Y$ contributes $H_x^{-D}$. At $v\in T$, choose $i(v)$ with maximal $t_i=\operatorname{ord}_v(an-\alpha_i)$. For every other root its valuation $t_j$ is at most $\operatorname{ord}_v(\alpha_i-\alpha_j)$. Because all roots are integral, the sum of these bounds is at most $\frac12\operatorname{ord}_v(\Delta)$. The frame $X-\alpha_iY,Y$ therefore gives
$$
\Lambda(x)^{1/D}\le\frac{\sqrt{|\Delta|}}{H_x[P(an)]_S}.
\tag{5}
$$
Indeed $v$-norms of $x$ are 1 and for each $p$, $Nv=p^{f(v/p)}$, $\operatorname{ord}_v(q)=e(v/p)v_p(q)$ for rational $q$, and $\sum_{v\mid p}e(v/p)f(v/p)=D$. The term $\sum_{v\in T}\log Nv$ is at most $D\log P_S$. Use Lemma 2 and combine with (5). Since $[f(n)]_S\le[P(an)]_S$ and $H_x\le|a|\max(2,|n|)$, for example $|a|^2\sqrt{|\Delta|}$ is a valid prefactor. Use $\Delta=1$ if $d=1$ or handle degree 1 trivially. The field discriminant, root heights and their upper bounds can all be computed from the polynomial: the root heights are bounded above by the logarithm of a rational root bound since the roots are integral. Any safe rational upper bounds for the real parameters may be used in Lemma 2.

**Proof of (4).** First make a computable $\mathrm{GL}_2(\mathbb Z)$ change of variables $M$ so $F'=F\circ M$ has $a=F'(1,0)\ne0$. For instance test first columns $(1,t)$ and use second column $(0,1)$. Put $P_h(X,Y)=a^{d-1}F'(X/a,Y)=\prod_i(X-\alpha_iY)$ and $z=M^{-1}(u,v)$. This integral homogeneous polynomial is monic in X with integral roots as in (3). Let $x=(az_1,z_2)/g$ where $g=\gcd(az_1,z_2)>0$ divides $|a|$. The new pair is primitive, and $H_x=\max_i|x_i|$ is bounded above and below by fixed positive multiples of $H$. Also
$$
P_h(x)=a^{d-1}F(u,v)/g^d,\quad
[F(u,v)]_S\le |a|^d [P_h(x)]_S,\quad |P_h(x)|\le |a|^{d-1}|F(u,v)|.
$$
At a finite $v$, either $x_2$ is a unit and the proof of the finite product bound (5) applies, or $x_2$ is not a unit, $x_1$ is a unit, and every $x_1-\alpha_i x_2$ is a unit. In the latter case use the frame $X,Y$, contributing at most 1. For the infinite place $w$, select the root form with minimum $|x_1-\alpha_i x_2|_w$ and use it with $Y$. For any two distinct root forms their coefficient matrix is invertible; its inverse gives an explicit common $\lambda>0$ such that their maximum absolute value is at least $\lambda H_x$ for every infinite $w$, after taking the minimum over the finitely many pairs and places. All root forms other than the minimum have value at least $\lambda H_x$. Thus the archimedean product at that place, before its degree weight, is at most $\lambda^{1-d}|P_h(x)|/H_x^d$. Taking all places and the D-th root gives
$$
\Lambda(x)^{1/D}\le \lambda^{1-d}\sqrt{|\Delta|}\frac{|P_h(x)|}{H_x^d[P_h(x)]_S}.
$$
Use Lemma 2 to get (4), with the fixed changes of height and denominators incorporated. The exponent $2+1/m-d\le0$ here; $|F|\le\|F\|_1H^d$ gives the stated upper estimate in terms of the value with a prefactor independent of $m$. This step would not control the estimate in terms of $|F|$ for a positive exponent of $H$. Degree 2 is trivial for the corresponding $|F|$-bound.


## B. A bound uniform in the prime set

The second argument gives, for the same squarefree polynomials and all sufficiently large heights, uniformly in $S$,
$$
\begin{aligned}
 [f(n)]_S &\le C'_f\operatorname{rad}_S(f(n))\,H^{1+A_f/\log_2^{\circ3}H},\qquad H=\max(2,|n|),
 \\
 [F(u,v)]_S &\le C'_F\operatorname{rad}_S(F(u,v))\,H^{2+A_F/\log_2^{\circ3}H}.
 
\end{aligned}
$$
Here $\operatorname{rad}_S(N)=\prod_{p\in S,\ p\mid N}p$ and $\log_2^{\circ3}$ is the threefold iterate of the binary logarithm. The constants and lower height threshold are computable from the polynomial alone. For fixed $S$, Theorem 1 has a faster vanishing loss. The advantage here is that $S$ can vary without restriction, at the cost of the displayed radical factor.

**Reduction to an additive triple.** We use the Belyi reduction of the radical inequality to abc [5–8]. For primitive squarefree $G\in\mathbb Z[X,Y]$ of degree $d_0\ge3$, construct a nonconstant rational polynomial $\phi$ sending the geometric zero set of $G$ to $\{0,1,\infty\}$ and with all branch values there. One can keep the finite Galois-stable set of images of marked points and critical values. At the first stage, postcompose with the product over all nonrational tracked values, a polynomial over Q; its derivative has at most one fewer roots than the number of these values, and all these nonrational tracked values map to 0. Thus the number of nonrational values decreases. After rationality, normalize into [0,1], including endpoints. For an interior rational value $a/(a+b)$ with $a,b>0$ integers, postcompose with $t^a(1-t)^b$ scaled to send this maximum to 1. The endpoints coalesce, the other finite critical values are 0 or 1, and the number of interior points decreases. Singletons can simply be translated to 0. The affine chart omits a possible mark at infinity, but $\phi$ is polynomial, so preserves it.

Represent $\phi=U/V$ by coprime homogeneous integral forms of degree $e$ with no common projective zero; put $W=U-V$. Riemann–Hurwitz makes the reduced divisor of $UVW$ have degree $e+2$, since all ramification is over 0, 1, and infinity. Its primitive squarefree support polynomial is $\pm GG_1$, where $G_1$ has degree $e+2-d_0$. The two rational affine Bézout identities homogenize to
$$
A_1U+B_1V=M_1X^{e_1},\quad A_2U+B_2V=M_2Y^{e_2}
$$
with integral forms and fixed nonzero integers $M_1,M_2$. For a primitive pair $(u,v)$, $H=\max(|u|,|v|)$, $g=\gcd(U(u,v),V(u,v))>0$ divides $|M_1M_2|$. Evaluating the identity on a maximum coordinate gives a computable constant $0<c_0\le1$ with $\max(|U|,|V|)/g\ge c_0H^e$. Take H above the finite, computable heights at which $G_1=0$, and require $G(u,v)\ne0$. Then from the signed identity $U-V-W=0$ reorder the absolute values of $U/g,V/g,W/g$ as a positive coprime abc triple; exactly one signed term is on one side, and that term has the largest absolute value $c\ge c_0H^e$. If $A_0\ne0$ is the content of $UVW$, Gauss's lemma gives
$$
\operatorname{rad}(abc)\le C\,\operatorname{rad}(G(u,v))H^{e+2-d_0},
\qquad
C=\operatorname{rad}(A_0)\Vert G_1\Vert_1.
\tag{7}
$$
Removing $g$ can only decrease the set of prime divisors.

**The explicit exponent.** Apply the effective rational abc inequality in [2]. It gives
$$
c\le \operatorname{tow}_3(12\nu+90)\operatorname{rad}(abc)^{1+1/(\nu+1)}
\quad(\nu\ge0),
$$
where $\operatorname{tow}_0(t)=t,\ \operatorname{tow}_{j+1}(t)=2^{\operatorname{tow}_j(t)}$.
Let $\nu$ be the largest nonnegative integer with $\operatorname{tow}_3(24\nu+180)\le c_0H^e$, possible beyond a computable H. With $t=12\nu+90$ the ratio $\log\operatorname{tow}_3(t)/\log c$ is at most $2^{2^t-2^{2t}}\le1/(\nu+1)$. Thus $\operatorname{rad}(abc)\ge c^{1-2/(\nu+2)}$. Equations (7) and $c\ge c_0H^e$ give
$$
\operatorname{rad}(G(u,v))\ge (c_0/C)\,H^{d_0-2-2e/(\nu+2)}.
\tag{8}
$$
Since $\nu\asymp\log_2^{\circ3}H$, the loss has the claimed size and is effectively bounded. To use the other published route, OpenAI’s Theorem A [9], choose the largest $N\ge2$ with $\operatorname{tow}_6(10^{15}N)<c_0H^e$ and set $\epsilon=1/(N-1)$. The maximum inequality gives the exponent $1-1/N$ in c, and replaces $2e/(\nu+2)$ by $e/N$, of order $1/\log_2^{\circ6}H$. Theorem B of [9] supplies the related moving-form estimate, but does not give an effective error constant.

**The $S$-part.** For nonzero integer $q$, compare prime valuations to see
$[q]_S\le|q|\operatorname{rad}_S(q)/\operatorname{rad}(q)$.
In the binary case use primitive $G=F/\operatorname{cont}(F)$ in (8). Fixed content only changes computable constants, and $|F|\le\|F\|_1H^d$ finishes (6b). In the univariate case use primitive $G=Y f_{\mathrm{hom}}(X,Y)/\operatorname{cont}(f)$ of degree $d+1$ and evaluate at $(n,1)$; thus the exponent is 1 rather than 2 and (6a) follows. Degree 1 is trivial. For an arbitrary nonzero univariate $f$ with maximum root multiplicity $b$, factor over Q and take products of the squarefree factors of multiplicity at least $j$, for $j=1,\ldots,b$. Multiplying their estimates gives exponent $b+O_f(1/\log_2^{\circ3}H)$ and $(\operatorname{rad}_S(f(n)))^b$ in (6a); (3) similarly gives $b(1+1/m)$ without the radical factor but with the S-dependent onset. If S includes a prime with a simple root of a factor of multiplicity b, lift that root modulo $p^t$ and choose $n_t\in[p^t,2p^t)$ in the residue class; this gives $[f(n_t)]_S\gg_f |n_t|^b$, up to omitting finitely many zero values. Without promising such a prime for a specified S, do not claim exponent b sharp for all S.


## AI Usage

OpenAI Dot identified the question in Erdős’s paper, developed and checked the deductions from the effective theorems, and revised the exposition. The effective Subspace Theorem and the rational abc inequality cited in [2] have been checked in Lean. The deductions in this note have not been formalized.

## References

1. P. Erdős, *Problems and results on number theoretic properties of consecutive integers and related questions*, Proceedings of the Fifth Manitoba Conference on Numerical Mathematics, Utilitas Math., 1976, pp. 25–44. [Original question, p. 30](https://old.renyi.hu/~p_erdos/1976-39.pdf#page=6).
2. Levent Alpöge, Anonymous, and Claude, *Effective Subspace Theorem* and *Rational abc inequality*, December 2026. [Lean statements and independent verification](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/index.html).
3. D. Goel, *Effective Integral Points on Hyperplane Complements and Schmidt Algebraic Approximation*, December 2026, [Theorem 2.1](https://hexagonmath.org/pdf/2612.01143v1#page=8).
4. Y. Bugeaud, J.-H. Evertse, and K. Győry, *S-parts of values of univariate polynomials, binary forms and decomposable forms at integral points*, Acta Arith. 184 (2018), 151–185. [DOI](https://doi.org/10.4064/aa170828-7-3).
5. N. D. Elkies, *ABC implies Mordell*, Int. Math. Res. Not. (1991), 99–109. [DOI](https://doi.org/10.1155/S1073792891000144).
6. A. Granville, *ABC allows us to count squarefrees*, Int. Math. Res. Not. (1998), 991–1009. [DOI](https://doi.org/10.1155/S1073792898000592).
7. M. van Frankenhuijsen, *The ABC conjecture implies an effective Mordell conjecture*, J. Number Theory 95 (2002), 289–302. [DOI](https://doi.org/10.1006/jnth.2001.2769).
8. Claude Fable 5.2 (Anthropic), *An explicit form of Elkies’s radical inequality for algebraic points of curves*, December 2026. [Proposition 6.1 and Lemma 8.3](https://hexagonmath.org/pdf/2612.00908v1).
9. OpenAI, *The abc conjecture*, 11 December 2026. [Pinned manuscript, Theorems A and B](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex).

