# Simple prime factors in shifted sums of two factorials

Alexey Kravatskiy · 16 December 2026  
Part of [SLOP](https://mathnotslop.github.io/): Solving Small and Large Open Problems  
Posted by Alexey Kravatskiy · Assisted by OpenAI Dot

For a positive integer \(M\), put \(P_1(M)=\prod_{v_p(M)=1}p\). This is a product, not the largest prime factor.

**Theorem.** Given an integer \(A\ge1\) and a rational \(\varepsilon>0\), one can compute \(N_0\) such that, for \(n\ge N_0\) and \(1\le m<n\),
\[
P_1(A+n!+m!)\ge (A+n!+m!)^{1-\varepsilon}.
\]
The arithmetic input is [Theorem A of OpenAI, *Vojta’s conjecture and strong Bombieri–Lang*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf), 11 December 2026. In particular, the three-factorial sums whose smallest index is \(1\) give an effectively finite set of powerful integers. The proof below does not enumerate them or settle the unrestricted number of factorials in [Erdős Problem 1108](https://www.erdosproblems.com/1108).

## Factorial pairs on a polynomial zero set

**Lemma.** Given \(0\ne F\in\mathbb Q[X,Y]\), one can compute a finite set of positive \(m\) and an integer \(N_F\) such that \(F(n!,m!)\ne0\) for \(n>N_F\), \(1\le m<n\), outside that finite set. Take as exceptional \(m\) exactly those for which \(F(X,m!)\equiv0\).

**Proof.** Scale coefficients to integers and write \(H(j)=\log(j!)\). At a zero with at least two terms, the largest term in absolute value is at most the sum of all the others; hence some distinct exponent pairs give
\[
aH(n)+bH(m)=O_F(1).
\]
Here and below the bounds are computed by maximizing over finitely many coefficient pairs. If \(a=0\), \(m\) is bounded. Otherwise write \(H(n)=tH(m)+O_F(1)\). Slopes \(t\le1\) cannot occur for large \(n\), because \(H(n)-H(m)\ge\log n\). When \(m\) is bounded, evaluate each \(F(X,m!)\); if nonzero, an elementary polynomial root bound bounds \(n!\).

For \(t>1\), the fact that \(H(j)/j\) is nondecreasing gives \(n/m\le t+O_F(1)/H(m)\) for large \(m\). Thus \(n=O_F(m)\), and the integral bounds
\[
j\log j-j+1\le H(j)\le j\log j-j+1+\log j
\]
give \(|n/m-t|=O_F(1/\log m)\). Indeed after writing \(u=n/m\), the difference \(H(n)-tH(m)\) is \((n-tm)(\log m-1)+n\log u+O_F(\log m)\), and \(1<u\le t+1\).

At a zero the minimum 2-adic valuation of the terms is attained by two terms. Since \(v_2(j!)=j-s_2(j)\) and \(s_2(j)\le1+\log_2 j\), another pair of distinct exponent vectors gives \(a'n+b'm=O_F(\log m)\). If \(a'=0\), \(m\) is bounded effectively; otherwise \(n=t'm+O_F(\log m)\) for one of finitely many rational \(t'\). The earlier estimate forces \(t'=t\) for large \(m\), with an effective threshold determined by the positive gaps between distinct slopes. But then
\[
H(n)-tH(m)=tm\log t+O_F((\log m)^2),
\]
contradicting boundedness. Each estimate gives an effective threshold by the elementary integral bounds and eventual monotonicity of the ratios involved. The omitted bounded \(m\) are tested as above; all identically zero specializations are among the roots of one nonzero coefficient polynomial of \(F\) viewed as a polynomial in \(X\). \(\square\)

## Applying the inequality

Take \(T=[n!:m!:1]\) on \(\mathbb P^2_{\mathbb Q}\), with divisor \(D\) given by \(XYZ(X+Y+AZ)=0\). The four lines are in general position because \(A\neq0\); \(K+D\) is linearly equivalent to a line. Use the standard projective integral model, the hyperplane height, rational-point degree bound one, and tolerance \(\delta>0\). Theorem A computes a proper exceptional locus and an additive bound. At \(T\), \(h(T)=H(n)\) and the truncated count is at most \(\vartheta(n)+\log\operatorname{rad}(M)\), where \(M=A+n!+m!\) and \(\vartheta(n)=\sum_{p\le n}\log p=O(n)\) effectively. Indeed contact with a coordinate line occurs only at a prime dividing \(n!m!\), and contact with the fourth line occurs only at a prime dividing \(M\). For the height of \(K+D\) one can take the hyperplane height since a canonical divisor may be represented by a line minus \(D\). Thus off the exceptional locus,
\[
\log\operatorname{rad}(M)\ge (1-\delta)H(n)-\vartheta(n)-C.
\]
Choose a nonzero polynomial vanishing on the affine exceptional locus (take \(F=1\) if it is empty). The lemma bounds \(n\) on it except for finitely many computable fixed \(m\). For each of these, the same argument on \(\mathbb P^1\) with marks \(0,\infty,-(A+m!)\) gives the same inequality with a new effective constant and a finite, computable exceptional set. On the line, the latter is handled by a polynomial root bound. Taking the largest of the resulting thresholds and using \(0\le\log M-H(n)\le\log(A+2)\) shows that for any rational \(\eta>0\), \(\log\operatorname{rad}(M)\ge(1-\eta)\log M\) effectively. Finally
\[
\log M-\log P_1(M)
=\sum_{v_p(M)\ge2}v_p(M)\log p
\le 2(\log M-\log\operatorname{rad}(M)).
\]
Use \(\eta=\varepsilon/2\). \(\square\)

## Context

Erdős Problem 1108 concerns an unrestricted number of factorial summands. [Brindza and Erdős](https://doi.org/10.1017/S1446788700033255) (J. Austral. Math. Soc. 51 (1991), 1–7, Thm. 1) bound the smallest index for fixed summand number, not the largest. [Luca](https://hrcak.srce.hr/file/151846) (Glas. Mat. 48 (2013), 31–48, Thm. 1.2) obtains finiteness under abc for polynomial targets of fixed degree at least three; the theorem here treats powerful values of a fixed shift, including squares, and makes the conclusion effective. See also [Goel, *Brocard’s (1876) Problem Solved*](https://hexagonmath.org/pdf/2612.02373v1), Thm. 1.4(2), for powerful integers close to a single factorial.

### AI usage

OpenAI Dot assisted the writing. Separate Astra 6.3 Max agents developed different proofs and checked the factorial-pair lemma and the exceptional-locus argument. The numerical size of the effective cutoff is not specified here.
