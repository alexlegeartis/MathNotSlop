# A prime of exponent one in every product of three consecutive integers (1980)

Alexey Kravatskiy · 16 December 2026  
Part of [SLOP](https://mathnotslop.github.io/): Solving Small and Large Open Problems  
Posted by Alexey Kravatskiy · Assisted by OpenAI Dot

**Theorem.** For every integer \(N\ge2\), the product \((N-1)N(N+1)\) has a prime divisor of exponent one. This proves the \(k=3\) case of [Erdős Problem 137](https://www.erdosproblems.com/137). It does not address the cases \(k>3\).

The proof uses the weighted height inequality of OpenAI to reduce the problem to finite ranges. A lattice search handles smaller squarefree kernels of the middle integer; a direct integer search handles the rest. The two finite ranges overlap and can be replayed.


## 1. Exact analytic inputs and their scope

Pin OpenAI, *The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions*, December 14, 2026, [source at d8a83e95](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex). The relevant internal locator names are I:main (introductory theorem), def:weight, A:constants, A:progression and its displayed A:primitive inequality, and for the direct-search refinement A:range, A:activevalues, A:inactive, A:weighted and A:round. The paper's special both-neighbors-powerful theorem A:cut is **not** the odd-center input.

Let \(P(m)=\prod_{p\parallel m}p\). A positive integer (including 1) is powerful if and only if \(P(m)=1\). Write a candidate product as \((N-1)N(N+1)\), \(N\ge2\). The gcd of \(N\) and \(N^2-1\) is 1. Thus a powerful product implies \(P(N)=P(N^2-1)=1\). If \(N\) is even, its two odd neighbors have gcd 1 because their gcd divides 2. The three factors are pairwise coprime, and therefore each is powerful, contrary to I:main at step one. This invocation does not assume the desired product theorem. If \(N\) is odd, exactly one even neighbor has \(v_2=1\) and the other has \(v_2\ge2\), so the same use of the individually powerful theorem would be invalid. Every odd prime, however, divides at most one of all three factors, so its exponent in either neighbor is 0 or at least 2.

OpenAI's Progressions theorem applies to every pair of coprime integers \(N>D>0\), with no separate powerfulness hypothesis. Its left side is \(A\log N+A_0\log(W_*(N)/N)\). Its right side is
\[
 C_2(N,D)+Y\log P(N)+\tfrac R2\log P(N^2-D^2)+\tfrac{5R}6\log D .
\]
All logs are natural. In the allowed interval \(b=\sqrt3\) we have \(Y=2-2/\sqrt3\), \(R=8b/3-1/b=7/\sqrt3\), and \(A=A_0=Y-R/6=2-19/(6\sqrt3)>0\). At \(D=1\) for \(N\) odd, the \((D\text{ odd},v_2(N)=0)\) table entry is exactly \(15.625=125/8\). The three logarithmic terms on the right vanish. Consequently \(A_0\log W_*(N)<125/8\).

The weight in def:weight is \(N T(N)^{309/100} E_+(N)^{1801/1000}\), with \(T(N)\) the product of primes of valuation at least 3 and \(E_+(N)=\prod_{m=v_p(N)\ge4}p^{m-3}\). By powerfulness there is a unique representation \(N=B^3 r_0^2\) with squarefree \(B\), whose primes are exactly the primes of odd valuation in \(N\), and odd positive \(B,r_0\). Hence \(B\mid T(N)\) and
\[
 N B^3 \ \le\ B^{609/100}r_0^2\ \le\ W_*(N).
\]
The elementary exact comparisons \((433/250)^2<3\), \(\log 2>2(1/3+1/81+1/1215)>693/1000\), and
\[
 132\left(2-\frac{19}{6(433/250)}\right)\frac{693}{1000}
   >\frac{125}{8}
\]
show \(NB^3<2^{132}\), so the computational cap \(H=2^{132}\) is safe inclusive. The [published perfect-power-member result](https://github.com/alexlegeartis/MathNotSlop/blob/d1857216336205d70be18491c9d7ea07c02a7aa1/results/number-theory/erdos-137-perfect-power-center/solution.md) implies in particular that the candidate cannot have a perfect-power center. Only this case of that result is needed: \(B=1\) gives a square center, and \(r_0=1\) gives a cube center. Thus \(B,r_0\ge3\). The integer comparison \(9\cdot2908167^6<2^{132}\le9\cdot2908168^6\) gives the original conservative upper kernel 2,908,167. Allowing B=2 and allowing \(r_0=1\) in the code adds candidates, not a gap. No endpoints need to be removed to justify the cap.

## 2. Normalized right neighbor and all local factors

Set \(y=Br_0\), so \(N=By^2\), and \(K=\mathbb Q(\sqrt{-B})\); denote \(\zeta=\sqrt{-B}\). For \(B\equiv1\pmod4\), the full ring is \(\mathbb Z[\zeta]\), \(N\equiv1\pmod4\), and the code uses mode 0:
\[
 \alpha=2(1+y\zeta),\qquad \operatorname{Tr}\alpha=4,\qquad M=\operatorname{Nm}\alpha=4(N+1).
\]
For \(B\equiv3\pmod4\), the ring is \(\mathbb Z[(1+\zeta)/2]\). If \(v_2(N+1)\ne3\), use mode 1:
\[
 \alpha=(1+y\zeta)/2,\qquad \operatorname{Tr}\alpha=1,\qquad M=(N+1)/4.
\]
If \(v_2(N+1)=3\), use mode 2, the same \(\alpha,M,\operatorname{Tr}\) as mode 0. Because \(N\equiv B\pmod8\), the third case requires \(B\equiv7\pmod8\). Each mode treats the right neighbor only; every candidate necessarily has the stated property at that neighbor no matter which even neighbor carries the single 2.

At any odd prime ideal dividing both \(\alpha\) and its conjugate, the trace 1 or 4 would be divisible by its odd residue characteristic, impossible. Thus no inert/ramified odd prime occurs; at any split odd prime, at most one factor ideal occurs. (In particular every odd \(p\mid B\) is excluded, also transparent from \(N+1\equiv1\pmod p\).) The nonzero exponent on that ideal equals the rational valuation of \(N+1\), hence is at least 2.

The 2-adic cases are exhaustive.
- Mode 0: 2 is ramified with unique prime of norm 2, \(v_2(N+1)=1\), and \(v_{\mathfrak p}(\alpha)=3\). Only square-exponent index 0 and cube-exponent index 1 can represent 3 as \(2u+3v\).
- Mode 1: if \(B\equiv3\pmod8\), 2 is inert and \(v_2(N+1)=2\), so \(M\) is odd. If \(B\equiv7\pmod8\), 2 splits and \(\alpha+\overline\alpha=1\) puts the entire \(v_2(M)=v_2(N+1)-2\) on a single prime. This exponent is at least 2, since the excluded valuation 3 is precisely mode 2.
- Mode 2: write \(\beta=1+y\zeta\). At either 2-adic split prime, \(\beta,\overline\beta\) are nonunits by reduction modulo 2, and have valuations 1 and 2 in some order because the rational norm has valuation 3; equivalently the two primes in \((\beta)\) have exponents 1,2. Multiplication by 2 gives exponents 2,3 in \((\alpha)\). Assign them to the square and cube ideals respectively, one each.

Represent each ideal exponent \(k\ge2\) as \(k=2a+3b\) by taking \(b\) equal to its parity. This gives integral ideals \((\alpha)=\mathfrak a^2\mathfrak b^3\), with \(\gcd(\operatorname{Nm}\mathfrak a\,\operatorname{Nm}\mathfrak b,B)=1\). Neither ideal contains a full rational prime factor \((p)\) as an ideal divisor. At odd p this is the split one-sided property. In mode 0, \((2)=\mathfrak p^2\) and the assigned exponents are 0 and 1. In mode 1, 2 is absent or one-sided. In mode 2 each ideal is supported at a different prime over 2, hence neither contains both.

## 3. Class group, form representatives, sign, primitive coordinates

In the class group put \(c=[\mathfrak a]+[\mathfrak b]\). Since \(2[\mathfrak a]+3[\mathfrak b]=0\), one has \([\mathfrak a]=3c\) and \([\mathfrak b]=-2c\). Choose an integral ideal \(I\) of class \(-c\); write \(a=\operatorname{Nm} I\). Then \(\mathfrak a I^3=(u)\) and \(\mathfrak b\overline I^2=(v)\), with \(u\in I^3\) and \(v\in\overline I^2\) because both original ideals are integral. Also \(I\overline I=(a)\), so \((u^2v^3)=(a^6\alpha)\). Any unit quotient can be absorbed even in the exceptional unit group at \(B=3\): \((u,v)\mapsto(\epsilon^{-1}u,\epsilon v)\) multiplies \(u^2v^3\) by \(\epsilon\), and preserves normalized norms. We obtain
\[
 t=\operatorname{Nm}(u)/a^3=\operatorname{Nm}\mathfrak a,\quad
 s=\operatorname{Nm}(v)/a^2=\operatorname{Nm}\mathfrak b,\qquad
 M=t^2s^3,\quad \operatorname{Tr}(u^2v^3/a^6)=1\ \text{or}\ 4 .
\]
If the coordinates of u in an integer basis of \(I^3\) had common prime p, then \((u)\subseteq(p)I^3\) and invertibility would give \(\mathfrak a\subseteq(p)\), contradicting the previous paragraph; likewise v. Hence both coordinate vectors are primitive. The mode-0 norms satisfy \(t\equiv1\pmod2,\ s\equiv2\pmod4\); the mode-2 norms satisfy \(t\equiv s\equiv2\pmod4\). Parity of the fixed short norm has to be inferred from its **exponent \(5-r\)**, not the varying exponent r.

The standard correspondence between primitive positive definite binary quadratic forms of the fundamental discriminant and ideal classes supplies a reduced form \((a,b,c_F)\) with \(|b|\le a\le c_F\). Conjugating \(\alpha,\mathfrak a,\mathfrak b,I\) leaves all trace/norm targets, so we may require \(0\le b\le a\) and take \(b=2x+T\), where \(T=0\) if \(B\equiv1\pmod4\) and \(T=1\) otherwise. Write \(\Delta=|\operatorname{disc}K|\), either \(4B\) or \(B\). Then \(4ac_F-b^2=\Delta\) and \(3a^2\le\Delta\), precisely the code ranges including reduced boundaries. The ideal representative is \(\langle a,x+\omega\rangle_\mathbb{Z}\), \(\omega=(T+i\sqrt{\Delta})/2\), up to inverse according to the convention on the form. Its index is a, and it is an ideal: if \(g=x+\omega\), then \(g^2=(2x+T)g-ac_F\), so multiplication by \(\omega\) preserves the two-generator lattice. The size bounds and gcd filter do not exclude any primitive reduced form; the squarefree flag covers every odd \(B\) because any square divisor has an odd prime square divisor. Conjugation removes the need to enumerate both middle-coefficient signs.

The code's power ideal lattice starts with \(a^e\) and iteratively adds the coordinate vector of \(a^{e-j}g^j\) for \(j=1,\ldots,e\). These products span the power ideal over \(\mathbb{Z}\). Taking first coordinates modulo the current horizontal generator, subtracting integer multiples and swapping the two columns in the Euclidean loop preserve the lattice. On reaching a horizontal vector, its first coordinate replaces the horizontal pivot by their gcd. This is precisely two-dimensional column Hermite reduction; the resulting determinant is checked against \(a^e\). Gauss reduction is by swaps, sign and integral unimodular shears, so it preserves the lattice and yields \(|\cos\angle(u_0,v_0)|\le1/2\), with nonpositive dot product.

## 4. Caps, orientation and completeness of the base cone

For each B, let \(Q_B=\lfloor H/B^3\rfloor+1\). It bounds \(N+1\). The code uses \(L=\lfloor Q_B/4\rfloor\) for mode 1 and \(L=4Q_B\) for the other modes; hence \(M=t^2s^3\le L\). At least one of \(t,s\) is at most \(\lfloor L^{1/5}\rfloor\), since otherwise both fifth powers exceed L. In each orientation fix the corresponding short vector of norm \(m\); if r is the varying exponent (2 for u, 3 for v), the other normalized norm is at most \(\lfloor (L/m^{5-r})^{1/r}\rfloor\). The sequence of integer GMP divisions followed by integer roots produces these exact bounds.

Using a Gauss-reduced basis \(u_0,v_0\) of a given ideal, the rays \(u_0,u_0+v_0,v_0,-u_0\) divide a half-plane into three unimodular cones. Adjacent dot products are nonnegative, and every primitive vector modulo sign has a representative in exactly one of the half-open cones \(j>0,k\ge0,\gcd(j,k)=1\). In a cone the norm \(A j^2+Djk+Ck^2\) has positive diagonal coefficients and \(D\ge0\). These are the exact short loops. The absolute trace makes the omitted opposite half-plane and rightmost ray safe.

For the base long search, test the left ray of each cone. The primitive positive interior pairs have a unique Stern–Brocot path: the mediant inserts \(u_0+v_0\), and each subcone is a unimodular basis; subtract the smaller coefficient from the larger to trace the path backwards. The code's triangular update supplies the polarized trace coefficients for the two medians (Pascal/de Casteljau expansion). If either endpoint norm exceeds the bound, no positive interior combination survives by nonnegative adjacent dot. If the mediant norm exceeds the bound, neither subcone can have a valid interior. If the polarized coefficients all have one weak sign, then for positive integral weights the absolute trace is at least the mediant's absolute trace because all monomials have positive weights at least one. This proves the sign pruning. Ray \(q_0\) checks, emitted mediants, and tail recursion thereby exhaust all primitive partners.

The low-only continued-fraction and prime-square filters are proved in [the low-range prefilter proof](replay/low-prefilters.md). They are exact prefilters, not assumptions about average performance. In particular the CF uses both slope orientations, physical denominator, both finite expansions, certified real-root brackets, and an exact final trace/norm verification. The prime-square tables test existence of some long residue, so they may keep candidates later rejected at that same prime; this is not a false negative.

The original parity test, mode 0 and long r=3, erroneously required m even: it cannot emit a genuinely matching center because \(v_2(M)=3\) in that mode, while \(v_2(m^2)\ge2\) is even and \(v_2(n^3)\) is a multiple of 3. It **does not** cover odd short t. That entire branch is covered separately in the corrected computations; the complementary old mode 0 r=2, mode 1 and mode 2 remain valid. The corrected replay is included in the package.

## 5. The direct-search bounds

Retaining the exact exponent 609/100 gives \(B\le2147730\) using only \(r_0\ge3\). A substantial further saving comes from the local constraint at 3 plus the source proof's 3-adic shortfall.

If \(3\nmid N\), then \(3\mid N^2-1\) and \(P(N^2-1)=1\) forces \(N\equiv\pm1\pmod9\) (the roots of x²=1 mod 9 are precisely these two). Since \(B^3\equiv\pm1\pmod9\), \(r_0^2\equiv\pm1\pmod9\); the minus case is not a square, so \(r_0\equiv\pm1\pmod9\). With \(r_0>1\) odd, the minimum is 17. Therefore \(A_0\log(B^{609/100}17^2)<125/8\), which excludes \(B\ge1215015\).

If \(3\mid N\), the source proof of Weighted bound treats p=3 as active since m≥2. Directly after A:activevalues it bounds that local shortfall (in units of \(\log3\)) by \(\max\{Y,3Y+3.09A_0-2J_4\}\). At \(b=\sqrt3\), \(J_4=(\sqrt{15}-2)/\sqrt3>1.08\), \(Y<0.846\), \(A_0<0.173\). This maximum is below 1, so use \(\log3\), not the paper's common allowance \((R/2)\log3\). This changes only the lower bound on the score, not the already chosen flags, heights, range/stability proof or any coefficients. For \(B\ge735018\), \(N\ge B^3\) implies \(\log N>27.4\); \(D=1\) and \(P(N)=1\) give the other A:range hypotheses. All other contributions are unchanged. Applying the source's unchanged rounded bound A:round yields
\[
 A_0\log W_*(N)<\frac{125}{8}-\left(\frac{7}{2\sqrt3}-1\right)\log3 .
\]
Combining with \(W_*(N)\ge9B^{609/100}\) rules out \(B\ge735018\). So the unconditional reduction for this search may use \(B\le1215014\) globally, and \(B\le735017\) when \(3\mid N\). Keeping the larger original domain is fine. The source's explicit A:range must be verified before reusing the unrounded local proof; the main 132-bit bound directly uses A:progression and does not need this step.

The integer comparisons are in the companion verification script.


## Completed verification

For low kernels \(2\le B\le4097\), both lattice branches were exhaustively replayed on 268 disjoint intervals apiece. They retained 25 distinct centers in total, all excluded by a certified odd prime occurring exactly once in \(N-1\). The two lattice branches were also replayed for \(4098\le B\le401409\), with no centers retained. Both short-factor possibilities in mode 0 are included: the original code alone excluded only the case with the cubed norm short; a corrected replay covers the case with the squared norm short.

For \(B\ge400{,}000\), the arithmetic bounds of Section 5 give exact intervals for \(B\), at each fixed \(r=r_0\). Two independent exact implementations both checked the following counts:

| Case | Integer pairs before squarefree filter | Squarefree pairs | Both odd neighbors powerful |
|:--|--:|--:|--:|
| \(3\nmid N\) | 3,268,138 | 2,980,171 | 0 |
| \(3\mid N\) | 345,159 | 260,208 | 0 |

In this tail \(N+1<2^{75}\). Remove powers of \(2\) and trial-divide both odd parts by all primes below \(32768=2^{15}\). A prime occurring once is a certificate of failure. Each residual cofactor has at most four prime factors counted with multiplicity, and a positive integer with at most four such factors is powerful if and only if it is a square or a cube. The two implementations use different small-prime tests and exact integer square and cube checks. The integer bounds and receipts are independently replayable.

The intervals overlap, so there is no omitted kernel. The even centers were excluded by the existing step-one theorem. This proves the theorem above.

## Scope and credit

The argument is not the theorem that three consecutive integers cannot be *individually* powerful. For an odd center, one neighbor necessarily has \(2\)-adic valuation one, yet the total \(2\)-adic exponent of the product is at least three.

**AI usage.** OpenAI Dot and GPT-6.3 Astra (Max) developed the reduction and the exact searches. **AI review.** A separate GPT-6.3 Astra (Max) agent independently checked the analytic inequality, the computational coverage and candidate certificates, and the arithmetic of the direct tail.

