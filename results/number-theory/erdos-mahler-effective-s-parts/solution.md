# An Effective Answer to Erdős’s Question on Mahler’s Bound (1976)

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

**Abstract.** Erdős asked for a computable threshold in Mahler’s estimate for the part of a product of consecutive integers supported on a fixed set of primes, and for an explicit loss in the exponent tending to zero. The effective Subspace Theorem gives both. A second argument from effective abc gives a bound uniform in the set of primes, at the cost of a radical factor.

## 1. Exact historical result and main theorem

For nonzero q in Z and a finite set S of rational primes, write
\[
[q]_S=\prod_{p\in S}p^{v_p(q)},\qquad
P_S=\prod_{p\in S}p,\qquad
\operatorname{rad}_S(q)=\prod_{\substack{p\in S\\p\mid q}}p .
\]
All logarithms except log₂ are natural. “Fixed S” means the prime set is prescribed, not merely its cardinality. The primary source is P. Erdős, “Problems and results on number theoretic properties of consecutive integers and related questions”, Proceedings of the Fifth Manitoba Conference on Numerical Mathematics (Winnipeg, 1975), Utilitas Math., Winnipeg, 1976, pp. 25–44, cited question on p. 30, [scan](https://old.renyi.hu/~p_erdos/1976-39.pdf#page=6), [MR 422146 bibliographic record](https://emis.muni.cz/classics/Erdos/cit/33710001.htm). The conference year and publication year are different.

**Theorem (effective S-parts).** Let \(F_k(n)=\prod_{j=1}^k(n+j)\), \(k\ge1\). For \(m\ge1\) put
\[
B(R,D,m)=2^{(16(R+3))^{76}(D+1)^7m^6
(\lfloor\log_2((D+1)m)\rfloor+1)^7}.
\]
For every \(S\) and every \(n\ge2\) such that
\[
\log n>B(k+2,1,m)(1+\log k+\log P_S),
\tag{1}
\]
one has
\[
[F_k(n)]_S<(k-1)!\,n^{1+1/m}.
\tag{2}
\]
Here \(0!=1\). More generally:

(a) For every nonconstant squarefree polynomial \(f\in\mathbb Z[T]\), a constant \(C_f\ge1\) and a threshold computable from the coefficients, \(S\), and \(m\) give
\[
[f(n)]_S<C_f\,\max(2,|n|)^{1+1/m}
\tag{3}
\]
at all nonzero values above threshold. This threshold can be taken in the form \(\log \max(2,|n|)>C_f+B(d+2,D,m)(M_f+D\log P_S)\) for computable \(D\) and \(M_f,C_f\). These constants need not be optimal.

(b) For a squarefree homogeneous \(F\in\mathbb Z[X,Y]\) of degree \(d\ge3\) and a primitive pair \((u,v)\), put \(H=\max(|u|,|v|)\). Above another computable threshold of the same form, at nonzero values
\[
[F(u,v)]_S<C_F |F(u,v)| H^{2+1/m-d}.
\tag{4}
\]
Thus it is also \(O_F(|F(u,v)|^{(2+1/m)/d})\). Here and in (a) the prefactors can be independent of both \(m\) and \(S\).

(c) There is a complementary uniform estimate not requiring any restriction on \(P_S\):
\[
[f(n)]_S\le C_f'\operatorname{rad}_S(f(n))H^{1+A_f/\log_2^{\circ3}H},
\qquad H=\max(2,|n|),
\tag{5a}
\]
and
\[
[F(u,v)]_S\le C_F'\operatorname{rad}_S(F(u,v))H^{2+A_F/\log_2^{\circ3}H}.
\tag{5b}
\]
Here all constants and a lower bound on H are computable from \(f\) or \(F\) alone; none depend on \(S\). The superscript means composition, not a power. The same bounds with sixfold logarithms instead follow from OpenAI's abc bound in its pinned 11 December 2026 preprint.

In (1) select the largest \(m\ge1\) for which (1) holds; it exists for all sufficiently large \(n\) at any fixed \(S,k\), and tends to infinity. A conservative exact implementation may use integer upper bounds for the logarithms in (1) and powers of 2 as the threshold; no comparison of uncomputable reals is needed. Then
\[
\varepsilon_{k,S}(n)=\frac{1}{m}+\frac{\log((k-1)!)}{\log n}
\]
makes Erdős's strict inequality true. For fixed \(S,k\),
\[
\varepsilon_{k,S}(n)
=O_k\!\left(\frac{(\log\log\log n)^{7/6}}{(\log\log n)^{1/6}}\right).
\tag{6}
\]
This statement is asymptotic as \(n\to\infty\), with onset dependent on the actual \(S\). More precisely, set \(A=\log_2(\log n/(1+\log k+\log P_S))\). For \(A\) above a computable \(k\)-dependent threshold, \(m=\lfloor c_k A^{1/6}/(\log(2+A))^{7/6}\rfloor\) with a sufficiently small positive computable \(c_k\) obeys (1). This also gives a vanishing loss for moving \(S\) whenever \(\log P_S=o(\log n)\). An analogous replacement of the normalization in \(A\) applies to (a),(b). These are upper estimates, not claims of an optimal rate.

## 2. Direct proof using verified effective Subspace Theorem

Primary exact statement: [MIT statement source, EffectiveSubspace.lean, definitions and theorem, lines 19–62](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/logs/EffectiveSubspace.lean), [MIT verification, EffectiveSubspaceProved](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/index.html#EffectiveSubspaceProved) theorem w546447.w765667. The statement source is a challenge file and ends with a placeholder, not the solution. The separate solution with that identifier passes all checks including the independent kernel comparisons and has precisely the three ordinary Lean axioms. [Goel, Hexagon 2612.01143v1, §2.1 Theorem 2.1](https://hexagonmath.org/pdf/2612.01143v1#page=8) supplies the matching convention for absolute values and the English transcription.

Work over a degree \(D\) number field \(K\). For each infinite place use \(|a|_w=|\sigma_w a|\) with weight \(d_w=1\) or 2; for a finite place use \(|a|_v=(Nv)^{-\operatorname{ord}_v(a)}\), unweighted. Let \(L\) be a list of \(R\) forms in two variables with coefficient height \(h_L=\max_{(a,b)\in L}h(1:a:b)\). Given a finite set \(T\) of finite places, choose two independent forms from \(L\) at each place in \(T\) and each infinite place (choices may depend on \(x\)). Write \(\Lambda(x)\) for the product of both \(|L_i(x)|_v/\Vert x\Vert_v\), with the stated weights. The verified theorem says that, if
\[
h(x)>B(R,D,m)(1+h_L+\log|\operatorname{disc}K|+\sum_{v\in T}\log Nv)
\quad\text{and}\quad
\Lambda(x)\le\exp(-(2+1/m)D h(x)),
\tag{7}
\]
then \(y\ne0\) is orthogonal to \(x\) and has height at most \(144(1+h_L)\). But \(y\) is a scalar multiple of \((x_2,-x_1)\), so \(h(y)=h(x)\). Since \(B(R,D,m)>144\), the two conditions in (7) cannot hold simultaneously. This proves the reversed strict product inequality above the first threshold. The argument uses projective height of a two-vector, not height with an added initial coordinate.

For (2) take \(K=\mathbb Q\), \(x=(n,1)\), and \(L=(X,Y,X+Y,\ldots,X+kY)\); \(h_L=\log k\). The infinite frame \(X,Y\) contributes \(1/n\). For \(p\in S\), choose \(j_p\) with maximal \(v_p(n+j)\) and use \(X+j_pY,Y\), whose contribution is \(p^{-v_p(n+j_p)}\). For \(j\ne j_p\) the ultrametric inequality gives \(v_p(n+j)\le v_p(j-j_p)\). Hence the other valuations sum to at most
\[
v_p((j_p-1)!(k-j_p)!)\le v_p((k-1)!).
\]
Consequently \(\Lambda(x)\le (k-1)!/(n[F_k(n)]_S)\), while the reversed (7) is \(\Lambda(x)>n^{-2-1/m}\). This proves (2), and optimizing the power \(m\) in \(B\) proves (6). The bound on \(A\) follows by taking the base-2 logarithm of \(B\): it is at most \(C_k m^6(\log(2+m))^7\), and the stated sufficiently small \(c_k\) makes this at most \(A/2\).

For (3) write \(a\ne0\) for the leading coefficient of \(f\), \(d=\deg f\), and set \(P(T)=a^{d-1}f(T/a)\), a monic polynomial in \(\mathbb Z[T]\). Let \(\alpha_1,\ldots,\alpha_d\) be its distinct integral roots in a splitting field \(K\); let \(\Delta=\operatorname{disc}P\ne0\). Put \(x=(an,1)\), \(H_x=\max(1,|an|)>1\), \(L=(X,Y,X-\alpha_1Y,\ldots,X-\alpha_dY)\), and take \(T\) to be all places over S. The infinite frame \(X,Y\) contributes \(H_x^{-D}\). At \(v\in T\), choose \(i(v)\) with maximal \(t_i=\operatorname{ord}_v(an-\alpha_i)\). For every other root its valuation \(t_j\) is at most \(\operatorname{ord}_v(\alpha_i-\alpha_j)\). Because all roots are integral, the sum of these bounds is at most \(\frac12\operatorname{ord}_v(\Delta)\). The frame \(X-\alpha_iY,Y\) therefore gives
\[
\Lambda(x)^{1/D}\le\frac{\sqrt{|\Delta|}}{H_x[P(an)]_S}.
\tag{8}
\]
Indeed \(v\)-norms of \(x\) are 1 and for each \(p\), \(Nv=p^{f(v/p)}\), \(\operatorname{ord}_v(q)=e(v/p)v_p(q)\) for rational \(q\), and \(\sum_{v\mid p}e(v/p)f(v/p)=D\). The term \(\sum_{v\in T}\log Nv\) is at most \(D\log P_S\). Reverse (7) and combine with (8). Since \([f(n)]_S\le[P(an)]_S\) and \(H_x\le|a|\max(2,|n|)\), for example \(|a|^2\sqrt{|\Delta|}\) is a valid prefactor. Use \(\Delta=1\) if \(d=1\) or handle degree 1 trivially. The field discriminant, root heights and their upper bounds can all be computed from the polynomial: the root heights are bounded above by the logarithm of a rational root bound since the roots are integral. Any safe rational upper bounds for the real parameters may be used in (7).

For (4), first make a computable \(\mathrm{GL}_2(\mathbb Z)\) change of variables \(M\) so \(F'=F\circ M\) has \(a=F'(1,0)\ne0\). For instance test first columns \((1,t)\) and use second column \((0,1)\). Put \(P_h(X,Y)=a^{d-1}F'(X/a,Y)=\prod_i(X-\alpha_iY)\) and \(z=M^{-1}(u,v)\). This integral homogeneous polynomial is monic in X with integral roots as in (3). Let \(x=(az_1,z_2)/g\) where \(g=\gcd(az_1,z_2)>0\) divides \(|a|\). The new pair is primitive, and \(H_x=\max_i|x_i|\) is bounded above and below by fixed positive multiples of \(H\). Also
\[
P_h(x)=a^{d-1}F(u,v)/g^d,\quad
[F(u,v)]_S\le |a|^d [P_h(x)]_S,\quad |P_h(x)|\le |a|^{d-1}|F(u,v)|.
\]
At a finite \(v\), either \(x_2\) is a unit and the proof of the finite product bound (8) applies, or \(x_2\) is not a unit, \(x_1\) is a unit, and every \(x_1-\alpha_i x_2\) is a unit. In the latter case use the frame \(X,Y\), contributing at most 1. For the infinite place \(w\), select the root form with minimum \(|x_1-\alpha_i x_2|_w\) and use it with \(Y\). For any two distinct root forms their coefficient matrix is invertible; its inverse gives an explicit common \(\lambda>0\) such that their maximum absolute value is at least \(\lambda H_x\) for every infinite \(w\), after taking the minimum over the finitely many pairs and places. All root forms other than the minimum have value at least \(\lambda H_x\). Thus the archimedean product at that place, before its degree weight, is at most \(\lambda^{1-d}|P_h(x)|/H_x^d\). Taking all places and the D-th root gives
\[
\Lambda(x)^{1/D}\le \lambda^{1-d}\sqrt{|\Delta|}\frac{|P_h(x)|}{H_x^d[P_h(x)]_S}.
\]
Reverse (7) to get (4), with the fixed changes of height and denominators incorporated. The exponent \(2+1/m-d\le0\) here; \(|F|\le\|F\|_1H^d\) gives the claimed equivalent upper estimate with a prefactor independent of \(m\). This step would not control the estimate in terms of \(|F|\) for a positive exponent of \(H\). Degree 2 is trivial for the corresponding \(|F|\)-bound.

## 3. A uniform bound for arbitrary prime sets

The underlying transfer is the classical effective Belyi/abc argument. Here is an elementary reproducible specialization to the projective line. For primitive squarefree \(G\in\mathbb Z[X,Y]\) of degree \(d_0\ge3\), construct a nonconstant rational polynomial \(\phi\) sending the geometric zero set of \(G\) to \(\{0,1,\infty\}\) and with all branch values there. One can keep the finite Galois-stable set of images of marked points and critical values. At the first stage, postcompose with the product over all nonrational tracked values, a polynomial over Q; its derivative has at most one fewer roots than the number of these values, and all these nonrational tracked values map to 0. Thus the number of nonrational values decreases. After rationality, normalize into [0,1], including endpoints. For an interior rational value \(a/(a+b)\) with \(a,b>0\) integers, postcompose with \(t^a(1-t)^b\) scaled to send this maximum to 1. The endpoints coalesce, the other finite critical values are 0 or 1, and the number of interior points decreases. Singletons can simply be translated to 0. The affine chart omits a possible mark at infinity, but \(\phi\) is polynomial, so preserves it. This is a variant of the classical construction, not a new Belyi theorem.

Represent \(\phi=U/V\) by coprime homogeneous integral forms of degree \(e\) with no common projective zero; put \(W=U-V\). Riemann–Hurwitz makes the reduced divisor of \(UVW\) have degree \(e+2\), since all ramification is over 0, 1, and infinity. Its primitive squarefree support polynomial is \(\pm GG_1\), where \(G_1\) has degree \(e+2-d_0\). The two rational affine Bézout identities homogenize to
\[
A_1U+B_1V=M_1X^{e_1},\quad A_2U+B_2V=M_2Y^{e_2}
\]
with integral forms and fixed nonzero integers \(M_1,M_2\). For a primitive pair \((u,v)\), \(H=\max(|u|,|v|)\), \(g=\gcd(U(u,v),V(u,v))>0\) divides \(|M_1M_2|\). Evaluating the identity on a maximum coordinate gives a computable constant \(0<c_0\le1\) with \(\max(|U|,|V|)/g\ge c_0H^e\). Take H above the finite, computable heights at which \(G_1=0\), and require \(G(u,v)\ne0\). Then from the signed identity \(U-V-W=0\) reorder the absolute values of \(U/g,V/g,W/g\) as a positive coprime abc triple; exactly one signed term is on one side, and that term has the largest absolute value \(c\ge c_0H^e\). If \(A_0\ne0\) is the content of \(UVW\), Gauss's lemma gives
\[
\operatorname{rad}(abc)\le C\,\operatorname{rad}(G(u,v))H^{e+2-d_0},
\qquad
C=\operatorname{rad}(A_0)\Vert G_1\Vert_1.
\tag{9}
\]
Removing \(g\) can only decrease the set of prime divisors.

Now apply [Alpöge–Anonymous–Claude rational abc exact Lean statement](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/logs/AbcInequalityRationals.lean) lines 14–38 and its [verified solution](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/index.html#AbcInequalityRationalsProved) w072955.w765667. It gives
\[
c\le \operatorname{tow}_3(12\nu+90)\operatorname{rad}(abc)^{1+1/(\nu+1)}
\quad(\nu\ge0),
\]
where \(\operatorname{tow}_0(t)=t,\ \operatorname{tow}_{j+1}(t)=2^{\operatorname{tow}_j(t)}\).
Let \(\nu\) be the largest nonnegative integer with \(\operatorname{tow}_3(24\nu+180)\le c_0H^e\), possible beyond a computable H. With \(t=12\nu+90\) the ratio \(\log\operatorname{tow}_3(t)/\log c\) is at most \(2^{2^t-2^{2t}}\le1/(\nu+1)\). Thus \(\operatorname{rad}(abc)\ge c^{1-2/(\nu+2)}\). Equations (9) and \(c\ge c_0H^e\) give
\[
\operatorname{rad}(G(u,v))\ge (c_0/C)\,H^{d_0-2-2e/(\nu+2)}.
\tag{10}
\]
Since \(\nu\asymp\log_2^{\circ3}H\), the loss has the claimed size and is effectively bounded. To use the other published route, [OpenAI, The abc conjecture, pinned Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L122-L136), choose the largest \(N\ge2\) with \(\operatorname{tow}_6(10^{15}N)<c_0H^e\) and set \(\epsilon=1/(N-1)\). Its maximum inequality then gives the stronger-at-fixed-N exponent \(1-1/N\) in c, and replaces \(2e/(\nu+2)\) by \(e/N\), of order \(1/\log_2^{\circ6}H\). The strict cutoff is important. Its moving-forms Theorem B already gives the qualitative fixed-form radical exponent and does not claim effective error constants; effectivity here comes from the fixed Belyi certificate and Theorem A, not from Theorem B.

For nonzero integer \(q\), compare prime valuations to see
\([q]_S\le|q|\operatorname{rad}_S(q)/\operatorname{rad}(q)\).
In the binary case use primitive \(G=F/\operatorname{cont}(F)\) in (10). Fixed content only changes computable constants, and \(|F|\le\|F\|_1H^d\) finishes (5b). In the univariate case use primitive \(G=Y f_{\mathrm{hom}}(X,Y)/\operatorname{cont}(f)\) of degree \(d+1\) and evaluate at \((n,1)\); thus the exponent is 1 rather than 2 and (5a) follows. Degree 1 is trivial. For an arbitrary nonzero univariate \(f\) with maximum root multiplicity \(b\), factor over Q and take products of the squarefree factors of multiplicity at least \(j\), for \(j=1,\ldots,b\). Multiplying their estimates gives exponent \(b+O_f(1/\log_2^{\circ3}H)\) and \((\operatorname{rad}_S(f(n)))^b\) in (5a); (3) similarly gives \(b(1+1/m)\) without the radical factor but with the S-dependent onset. If S includes a prime with a simple root of a factor of multiplicity b, lift that root modulo \(p^t\) and choose \(n_t\in[p^t,2p^t)\) in the residue class; this gives \([f(n_t)]_S\gg_f |n_t|^b\), up to omitting finitely many zero values. Without promising such a prime for a specified S, the argument does not establish sharpness for every prescribed \(S\).

## 4. Prior work and scope

- Mahler's qualitative bound is what Erdős cites. The formulas above give an explicit cutoff and a loss in the exponent that tends to zero. The leading exponent comes from Mahler's estimate.
- Y. Bugeaud, J.-H. Evertse and K. Győry, “S-parts of values of univariate polynomials, binary forms and decomposable forms at integral points”, Acta Arith. 184 (2018), 151–185, [DOI](https://doi.org/10.4064/aa170828-7-3), [author full text](https://irma.math.unistra.fr/~bugeaud/travaux/BuEvGy-AAdef.pdf). Theorems 2.1 and 2.4 give the sharp qualitative exponents \(1/d\) and \(2/d\) in terms of values. Theorems 2.2 and 2.5 give effective but weaker \(1-\kappa\) exponents (with qualifications on factors/degrees), not vanishing loss at the historical sharp power. Their §3 already uses the least local linear form and qualitative Subspace Theorem; (3)–(4) are effective versions of that argument. Their introduction also discusses the effective bound of Gross and Vincent (2013) and sharper special cases.
- N. D. Elkies, “ABC implies Mordell”, IMRN 1991, [DOI](https://doi.org/10.1155/S1073792891000144); A. Granville, “ABC Allows Us to Count Squarefrees”, IMRN 1998, Theorem 5, [DOI](https://doi.org/10.1155/S1073792898000592); M. van Frankenhuijsen, “The ABC conjecture implies an effective Mordell conjecture”, J. Number Theory 95 (2002), 289–302, [DOI](https://doi.org/10.1006/jnth.2001.2769). These precede the transfer. See also “An explicit form of Elkies's radical inequality for algebraic points of curves, with applications of Alpöge's announced abc inequalities to effective Mordell and Vojta's inequality”, [Hexagon 2612.00908v1, 9 December 2026](https://hexagonmath.org/pdf/2612.00908v1#page=11), authored as “Claude Fable 5.2 at effort max (Anthropic)” in its PDF; Proposition 6.1 gives an explicit Belyi algorithm and Section 8.2 uses the same rational abc input.
- D. Goel, “Effective Integral Points on Hyperplane Complements and Schmidt Algebraic Approximation”, [Hexagon 2612.01143v1, 10 December 2026](https://hexagonmath.org/pdf/2612.01143v1#page=8), Theorem 2.1 states the exact same verified Subspace input; its Question 5.1(2) also discusses optimizing its parameter for a vanishing loss. It is not this exact fixed polynomial S-part statement. The verified project-03 Effective Ridout theorem also permits arbitrary finite sets of rational primes, but requires a distinguished real irrational algebraic root and includes only the p-adic coordinate norms of \(x,y\), not different valuation-maximizing root forms at each place; it does not replace the proof here.
- The fixed-S estimates (1)–(4) have a faster asymptotic rate than (5) at fixed S, but (5) allows S to vary wholly arbitrarily at the price of its radical. Neither gives the neighbouring conjecture (involving a specified upper-limit growth), a cardinality-only \(n_0\) for arbitrary moving S, or an optimal rate. The deductions above are written proofs. The external input theorems, rather than the deductions themselves, have been machine-checked.
