# Powerful Fibonacci and Lucas numbers (Ribenboim, 2002)

Posted by Alexey Kravatskiy · 16 December 2026  
Assisted by OpenAI Dot.  
Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

## Abstract

The positive powerful Fibonacci numbers are \(1,8,144\), and the positive powerful Lucas numbers are \(1,4\). Consequently, neither sequence contains a powerful term greater than one that is not a proper power. The proof specializes the first-order spectral height inequality on the projective line to a cyclotomic cover of a quadratic-unit orbit. It gives the explicit cutoff \(n<400\); the remaining positive indices are checked with exponent-one prime divisors and deterministic primality certificates. More generally, \(F_n\) or \(L_n\) can be \(b\) times a powerful number only if \(n<400+11\log b\), for any positive integer \(b\).

## 1. The question and statement

A positive integer is **powerful** if no prime occurs in it to exponent exactly one. Put \(F_0=0,F_1=1\), \(L_0=2,L_1=1\), and use the recurrence \(X_{n+2}=X_{n+1}+X_n\) for both. Although a proper power is powerful, there are many powerful integers that are not proper powers. Ribenboim highlighted precisely this distinction for the two classical sequences in §4.2 of [*FFF. Fibonacci: di Fiore in Fiore*, 2002, p.341](https://www.bdim.eu/item?fmt=pdf&id=BUMI_2002_8_5A_2_329_0#page=15):

> Non è noto se esistano numeri di Fibonacci o numeri di Lucas che non siano potenze proprie ma che siano numeri potenti.

That is, it was unknown whether either sequence contains a powerful term that is not a proper power. His Theorem 4.4 shows finiteness conditional on the classical \(abc\) conjecture, which does not give the list or answer this question.

**Theorem 1.** The indices of positive powerful Fibonacci values are exactly \(1,2,6,12\). In the Lucas sequence they are exactly \(1,3\). At \(n=0\), \(F_0=0\) is outside the definition and \(L_0=2\) is not powerful.

**Theorem 2.** Write
\[
 \varphi=\frac{1+\sqrt5}{2},\quad H=n\log\varphi,\quad
 q_*=1-\sqrt{5/8},\quad
 S(N)=\sum_{\substack{p>5\\v_p(N)=1}}\log p .
\]
For \(n\ge400\), and separately for each \(N=F_n,L_n\),
\[
 q_* S(N)\ \ge\ (q_*-1/6)H-q_*(\log n+4)-6\ >\ 0.
\]
If \(N=bM\) with \(b\) a positive integer and \(M\) powerful, then \(n<400+11\log b\).

## 2. The spectral input

The only deep input for the numerical cutoff is OpenAI, [*The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions*, December 14, 2026 version, commit d8a83e95f2784780115951f4e26343f0de305676](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/paper.pdf). Exact pinned TeX links are the [Arithmetic data definition and the Spectral inequality](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L1175-L1323) (labels A:data, A:spectral), the [Wedge estimate and Frame estimate](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L12286-L12428) (A:wedge, A:frame), and [Transfer of first-order bounds](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L12516-L12582) (A:transfer). The prerequisite inequalities and their constants are those of the pinned version, not an unspecified \(abc\) constant.

For clarity, the specialization we shall verify uses \(F=\mathbb Q(\sqrt3)\), \(K=\mathbb Q(\zeta)\) with \(\zeta=\exp(\pi i/6)\), and
\[
 P_0=\begin{pmatrix}1&\zeta\\1&\zeta^{-1}\end{pmatrix},
 \qquad L(t)=(t,1)P_0 .
\]
Write \(h_{\mathrm{sp}}\) for the split height using this coordinate matrix: for a row the archimedean norms are Euclidean norms of the split row, the finite norms are sup norms, and all are weighted by local degrees divided by \([E:\mathbb Q]\). We use \(b_*=1+\sqrt{5/8}\), \(a=3/(8b_*)\), \(B=\log(b_*/a)\), \(R=1/a-1/b_*\), \(\Theta=-0.9752\), \(I=[a,b_*]\). The \(\Theta\)-admissibility criterion is the one in the cited frequency-interval definition, and its check uses the same ratio \(b_*/a\) as in the source. For a totally imaginary \(E\supset F\), Galois over \(\mathbb Q\), write \(k=[E:F]\), \(D_F=(\log|\operatorname{disc}F|)/2\), and \(\omega_v=[E_v:\mathbb Q_p]/[E:\mathbb Q]\) at finite \(v\mid p\). In particular \(\sum_{v\mid p}\omega_v=1\).

The rank-two, stability and first-order conditions of the theorem yield, by the cited frame lemma in the same coordinates,
\[
 \sum_v\omega_v(\Psi_v-w_v\log2)
 \le
 R\big(2h_{\mathrm{sp}}+\log(k/2)+B+2D_F+4\Theta\big)
 +2\epsilon\sum_v\omega_v w_v.                                      \tag{1}
\]
Here
\[
 \Psi_v=\int_I\min(w_v,d_v/u,2c_v/u-w_v)\,\frac{du}{u};
\]
\(\epsilon\le1/2\) bounds the magnitude of the off-diagonal entry in the normalized conjugate frame. The frame lemma applies to points defined over \(E\), not only to points generating \(E\). Its formulation counts all \(k\) conjugates over \(F\) with multiplicity. Every active flag is one of the twelve projective directions \([L(t)]\), \(t^{12}=1\).

## 3. The unit cover and the local data

We use Binet's formulas with \(\varphi'=-\varphi^{-1}\), and choose \(\sigma=1\) for \(N=F_n\) and \(\sigma=-1\) for \(N=L_n\). Let \(\eta\in\{1,i\}\) satisfy \(\eta^2=\sigma(-1)^n\), and choose \(z\) with
\[
 z^6=\eta\varphi^{-n},\qquad z^{12}=\sigma(-1)^n\varphi^{-2n}
            =\sigma(\varphi'/\varphi)^n.                            \tag{2}
\]
Set \(M=K(\sqrt5)\), \(E=M(z)\), and \(\lambda=L(z)\). The Galois conjugates of the right-hand side of the equation for \(z^{12}\) are itself and its inverse. Every conjugate of \(z\) over \(\mathbb Q\) is therefore a member of \(\mu_{12}z\cup\mu_{12}z^{-1}\), all in \(E\). This proves normality; characteristic zero gives separability, and \(i\in E\) makes \(E\) totally imaginary. The sixth-power equation gives \([E:M]\le6\), hence \(2\le k\le24\). Both \(z\) and \(\varphi\) are algebraic units. The matrix \(P_0\) is an integral unimodular matrix over \(K\), because \(\zeta^{-1}-\zeta=-i\). The quadratic equation for \(\zeta\) over the real subfield \(F\) is \(X^2-\sqrt3 X+1=0\), with discriminant \(-1\); consequently \(K/F\) is unramified at every finite place (equivalently the indicated integral quadratic algebra is finite étale). The Minkowski bound for \(F\) is \(\sqrt{12}/2<2\), so its ideal classes are trivial. A direction in \(F^2\) thus has a primitive row over \(\mathcal O_F\) completable to a basis in \(\mathrm{GL}_2(\mathcal O_F)\).

Let \(v\mid p\), normalize \(V_v(p)=1\), and take the first-order ring over the completion \(F_0\) of \(F\) below \(v\), as required in A:data. Write \(\theta\) for its evaluation and \(\xi\) for the generator used in A:transfer. An integral lift is an element of the integral ring \(A_{F_0}\) evaluating to the given algebraic element. The difference of two integral lifts belongs to \(\xi A_{F_0}\), so its first-order coefficient is integral. The canonical lift of an integral unramified element is integral, and the transfer lemma gives valuation at least \(V_v(s)-V_v(\pi_{F_0})\) for its first coefficient relative to any multiplicative lift of \(s\). In particular it has no negative defect. Common bounds on negative defects are preserved by addition, multiplication, and inversion of units (the first-order product and inverse rules).

At \(p>5\), the field \(M/F\) is unramified locally, since \(K/F\) is unramified and \(\mathbb Q(\sqrt5)\) ramifies only at 5. Equation (2) is the sixth-root equation of a unit with unit derivative at every root. Over a strictly henselian unramified integer ring each residue root lifts, so \(z\) is unramified over \(F_0\). Moreover,
\[
 1-z^{12}=\begin{cases}\sqrt5\,F_n/\varphi^n,&\sigma=1,\\
 L_n/\varphi^n,&\sigma=-1.\end{cases}                                \tag{3}
\]
We activate exactly the places \(v\mid p\), \(p>5\), for which \(m=v_p(N)\ge2\), giving each the same weight \(w_v=c_v=m\log p\). The roots of unity \(t^{12}=1\) remain distinct in residue characteristic \(p>5\). Factoring \(z^{12}-1\) therefore gives a unique \(t\in\mu_{12}\subset E\) with \(V_v(z-t)>0\), and its valuation is exactly \(m\). This is an intrinsic test in \(E\) at \(v\), so for every embedding inducing \(v\) the same chosen \(t\) is carried to the unique contact root there.

The direction \([L(t)]\) is over \(F\): complex conjugation sends \(P_0\) to its row swap and sends \(t\) to \(t^{-1}\), hence \(\overline{L(t)}=t^{-1}L(t)\). Choose one primitive \(\alpha_v\in\mathcal O_F^2\) in this direction and complete it to a flag basis \((\alpha_v,\beta_v)\). The rows \(\alpha_v\) and \(L(t)\) are both local primitive and span the same line, so differ by a local unit. The first coefficient in \(L(z)=r_v(\alpha_v+s_v\beta_v)\) is a unit, because \(L(z)\) reduces to \(L(t)\) in this basis. Also
\[
 V_v(s_v)=V_v\big(\det(L(t),L(z))\big)=V_v(z-t)=m .
\]
Since \(s_v\) is unramified and \(V_v(\pi_{F_0})=1\) here, its first coefficient has valuation at least \(m-1\). Thus \(d_v=c_v/2\) is valid. All assertions work simultaneously for the embeddings inducing \(v\); only the choices of local compatible roots for the multiplicative lift need not be the same.

At every inactive place take \(w_v=c_v=0\), and take one of the two standard flag bases, swapping the coordinate axes if necessary to make the first coefficient a unit. Such a unit exists because \(P_0\) is unimodular and \((z,1)\) has sup norm one. Thus \(s_v\) is integral. For \(p>5\) it is still unramified and \(d_v=0\).

For \(p=2,3\), \(\eta\) and \(\varphi\) are unramified over \(F_0\), so \(\eta\varphi^{-n}\) has no defect. If \(z=Z+\xi b_z\) with \(Z=[z^\flat]\), then \(z^6=Z^6+\xi\,6Z^5b_z\) in the first-order quotient. Here \(Z^6\) is the corresponding multiplicative lift of \(\eta\varphi^{-n}\); since \(z\) is a unit, \(V_v(\theta b_z)\ge -V_v(6)=-1\). The entries of \(P_0\) are unramified over \(F_0\), and inversion of the unit first component to form \(s_v\) does not increase this defect. Set \(d_v=-\log p\).

For \(p=5\) one first applies the lift calculation to \(f(X)=X^2-X-1\) at \(\varphi\). For an integral multiplicative lift \(X\) of \(\varphi\), \(f(X)\) evaluates to zero, so \(f(X)/\xi\) has integral evaluation. Expanding \(f(\varphi)=0\) modulo \(\xi^2\) gives
\[
 (2\varphi-1)\theta b_\varphi=-\theta(f(X)/\xi).
\]
The coefficient \(2\varphi-1=\sqrt5\) has normalized valuation \(1/2\). Powers and the inverse of the unit \(\varphi\) preserve the defect bound \(1/2\), as does multiplication by \(\eta\), whose defect is zero. Apply the sixth-power calculation again: \(6\) is now a unit, so \(z\), and then \(s_v\), have defect at most \(1/2\). Set \(d_v=-\tfrac12\log5\). These bounds account for all finite places and all embeddings, including inactive wild places; no discriminant of \(E\) is inserted into the local derivative bound.

## 4. Stability, split frame, and the global inequality

Let \(r=\varphi^{-n/6}=e^{-H/6}\). At every archimedean embedding, the split ratios of the conjugate rows over \(F\) have moduli \(r\) or \(r^{-1}\): for \(\tau\in\mathrm{Gal}(E/F)\), the splitting matrix is unchanged if \(\tau\) fixes \(K\), and its rows are exchanged otherwise, giving split ratios \(\tau z\) and \(1/\tau z\) respectively. At any embedding complex conjugation (transported back to \(E\)) fixes the totally real \(F\), so the multiset is invariant under \(t\mapsto1/\bar t\). Since \(r<1\), the two ratios belonging to the original row and its complex conjugate are distinct, and the conjugate rows have rank two. This also holds after any scalar change of representative. Repetitions among the other directions are allowed by the theorem. The normalized frame therefore has diagonal entries both one and off-diagonal magnitude at most \(\epsilon=2r\). If \(\mathrm{Gal}(E/M)\) is nontrivial, take \(\gamma\) with \(\gamma z=\zeta^j z\), \(\zeta^j\ne1\). Right multiplication \(\tau\mapsto\tau\gamma\) multiplies every split ratio by \(\zeta^j\): if \(\tau\) conjugates \(K/F\), it negates the exponent of \(\zeta\) and also inverts the ratio, giving the same multiplier. The multiset thus has a nontrivial rotation symmetry and one takes \(\epsilon=0\). If \(\mathrm{Gal}(E/M)\) is trivial, \(E=M\), so \(k=4\). The extension \(E/M\) is Galois since \(E/\mathbb Q\) is Galois, so these cases are exhaustive.

At all finite places \(\lambda=L(z)\) has sup norm one. Half of the embeddings of \(E\) send \(\sqrt5\) to the positive square root, and the other half to its negative, so the log average of the split norms is
\[
 h_{\mathrm{sp}}=\frac{H}{12}+\tfrac12\log(1+r^2).                   \tag{4}
\]
Every flag \([L(t)]\) has split height \(\ell=\tfrac12\log2\), since its split coordinates at infinity are a unit-circle root of unity and 1, and its finite norms are one. Computing in \(K\) instead of \(F\) does not change the absolute height.

Put \(W=\sum_{p>5,v_p(N)\ge2}v_p(N)\log p\). Then \(\sum_v\omega_vw_v=W\). If \(W\ge H/2\), we check stability rather than presuming weights are evenly spread. For a fixed active \(F\)-line \(D\) pick one primitive row \(\alpha\) spanning \(D\). At a finite place assigning this line, the flag row is a unit multiple of \(\alpha\); by the local basis and valuation bounds,
\[
 \log|\det(\alpha,\lambda)|_v
 \le \log\|\alpha\|_v+\log\|\lambda\|_v-c_v .
\]
At all other finite places the determinant bound without \(c_v\) holds, and at infinity ordinary Hadamard holds in split coordinates because \(|\det P_0|=1\) at each embedding. The determinant is nonzero (one split ratio has modulus one, the other does not). The product formula thus gives total mass of this fixed line at most \(h_{\mathrm{sp}}+\ell\). This bound is for each actual \(F\)-line and sums simultaneously over all places with that line, including all choices over every embedding of \(F\); it imposes no distinctness assumptions on directions in the archimedean multiset. Consequently
\[
 \rho\ \ge\ W/2-h_{\mathrm{sp}}-\ell\ >\ H/6-1\ >\ R/[F:\mathbb Q].
\]
Indeed \(H\ge192\), \(R<5\), and (4) gives the indicated archimedean bound. This verifies A:data(ii) even in the \(k=4\) case. Since the projective coordinates \(s_v\) do not change with the representative, the frame estimate applies as stated.

At active \(v\), inserting \(w_v=c_v,d_v=c_v/2\) gives
\[
 \frac{\Psi_v-w_v\log2}{c_v}
 =\int_a^{b_*} \min(1,1/(2u),2/u-1)\,\frac{du}{u}-\log2
 =2-\frac2{b_*}=R q_*.
\]
The breakpoints are \(1/2,3/2\), both inside the frequency interval, and the logarithmic term vanishes on using \(ab_*=3/8\). At inactive places, \(\Psi_v=R\min(0,d_v)\), with total (weighted) loss \(R(\log 6+\tfrac12\log5)\). Thus (1) gives
\[
 q_* W
 \le H/6+\log(1+r^2)+\log(k/2)+B+\log12+4\Theta
       +\log6+\tfrac12\log5+2\epsilon W/R .                            \tag{5}
\]
Here \(2D_F=\log12\). If there is a nontrivial rotation, \(\log(k/2)\le\log12\) and \(\epsilon=0\). Otherwise \(k=4\). Binet gives \(W\le\log N\le H+\log2<H+1\); at \(H\ge192\),
\[
 2\epsilon W/R\le 4(H+1)e^{-H/6}/R \le 193 e^{-32}<1<\log6
\]
using \(R>4\) and monotonicity. Hence \(\log(k/2)+2\epsilon W/R\le\log12\) in both cases. Using the explicit bounds in the next paragraph, (5) yields
\[
                       q_* W\ \le\ H/6+6 .                         \tag{6}
\]
If \(W<H/2\) the same inequality is immediate from \(q_*<1/3\), without applying the stability theorem.

The numerical bounds needed here are \(\log\varphi>12/25\), \(4<R<5\), \(\log(1+r^2)<1/1000\) at \(H\ge192\), \(\log12<2.49\), \(B<2.15\), \(\log6<1.80\), and \(\tfrac12\log5<0.805\). With \(4\Theta=-3.9008\) the constant on the right of (5), after subtracting \(H/6\), is at most \(5.8352<6\). The accompanying verifier checks each comparison by rational arithmetic. It also verifies the defining inequality for \(\Theta\), using a lower bound for Euler's constant from the sum through 100 minus \(\log100+1/200\), the monotonicity formula for \(\psi\) in the spectral source, and a Machin-series lower bound for \(\pi\). Logarithms are enclosed by the elementary atanh series with a geometric tail after reduction to \([1,2]\).

## 5. The small primes and the explicit cutoff

The classical local valuations (Lengyel, 1995) give
\[
 \begin{array}{ll}
 v_2(F_n)\le v_2(n)+2,&v_2(L_n)\le v_2(n)+2,\\
 v_3(F_n)\le v_3(n)+1,&v_3(L_n)\le v_3(n)+1,\\
 v_5(F_n)=v_5(n),&v_5(L_n)=0.
 \end{array}
\]
For reference, these inequalities can also be seen directly from the quotient \(\varphi/\varphi'\). At \(p=3\) it has residue order 4 since \(F_1,F_2,F_3\) are nonzero and \(F_4=3\) vanishes modulo 3, and \(\varphi-\varphi'=\sqrt5\) is a unit. Lifting the exponent from \(F_4\) gives \(v_3(F_n)=1+v_3(n)\) if \(4\mid n\), zero otherwise; the identity \(F_{2n}=F_nL_n\) gives the Lucas inequality. At \(p=2\) the residue order is 3 (use \(F_1,F_2,F_3\)), and for \(\theta_2=(\varphi/\varphi')^3\), \(\theta_2-1\) has valuation 1 and \(\theta_2+1\) has valuation 2 from \(F_3=2,L_3=4\). Binomial lifting gives \(v_2(F_n)=1\) for odd multiples of 3 and \(v_2(F_n)=v_2(n)+2\) for even multiples of 3, and zero otherwise. The duplication identity again gives the Lucas bound (indeed \(v_2(L_n)\le2\)). At \(p=5\), \((\varphi/\varphi')-1\) has normalized valuation \(1/2>1/(5-1)\), so binomial lifting yields \(v_5((\varphi/\varphi')^n-1)=1/2+v_5(n)\); division by \(\sqrt5\) yields the Fibonacci formula. The two roots reduce to the same nonzero residue at 5, so their powers do not sum to zero in that residue field. These lifting arguments are all for positive \(n\).

Thus the \(2,3,5\)-part of either term is at most \(12n\). Also Binet implies \(N\ge\varphi^n/(2\sqrt5)\), since \(1-\varphi^{-2n}>1/2\). Hence
\[
 W+S(N)\ \ge\ H-\log n-\log(24\sqrt5)\ >\ H-\log n-4.
\]
Combining with (6) proves the asserted lower bound for \(q_*S(N)\). In fact \(q_*<21/100\) and \(q_*-1/6>17/400\) (pure rational square comparisons). For \(n\ge400\) the lower bound exceeds
\[
 g(n)=\frac{17}{400}\frac{12}{25}\,n-\frac{21}{100}(\log n+4)-6.
\]
Here \(\log400<6\) implies \(g(400)>0.06\); for \(n\ge400\), \(g'(n)\ge 159/8000=0.019875\). In particular \(S(N)>0\). If \(N=bM\) with \(M\) powerful, \(S(N)\le\log b\), so \(0.019875(n-400)<(21/100)\log b\), giving \(n<400+11\log b\). When \(n<400\), that conclusion holds automatically.

## 6. Finite certificate

For the specified positive powerful indices compute the actual values \(1,1,8,144\) and \(1,4\). For every other index \(1\le n<400\), compute \(N\) by the integer recurrence and check one prime \(p_N\) with \(p_N\mid N\), \(p_N^2\nmid N\). There are \(2\cdot399-6=792\) such terms. The sieve of Eratosthenes up to \(2{,}000{,}000\) supplies 735 witnesses. The 57 larger witnesses were extracted as candidates from [Kelly's Fibonacci and Lucas tables](https://mersennus.net/fibonacci/), but their prime status in the proof is not taken from the tables (which, in general, use compositeness tests). Instead every large witness, and every non-small auxiliary prime it needs, has a Pocklington certificate with exact integer modular and gcd checks.

In detail, for a candidate \(p\), the certificate gives distinct already-certified primes \(q\) with exponents \(e_q\ge1\) and witnesses \(a_q\) so that \(D=\prod q^{e_q}\mid p-1\), \(D^2>p\), \(a_q^{p-1}=1\bmod p\), and \(\gcd(a_q^{(p-1)/q}-1,p)=1\). If \(r\) is any prime divisor of \(p\), the multiplicative order of \(a_q\bmod r\) divides \(p-1\) but not \((p-1)/q\). Hence \(q^{e_q}\mid r-1\) for each \(q\), and \(r\ge D+1>\sqrt p\). This proves that \(p\) is prime. The recursion ends with trial division below \(10^6\); all checks are in the Python standard library, with no probabilistic test. All 798 positive terms in the finite range were covered: 735 sieve witnesses, 57 certificate witnesses, and 6 exceptions. \(L_0=2\) is immediate separately. This finishes Theorem 1.

The replay command, with the two companion files under simple names, is `python3 verify.py certificate.json`. Certificate SHA-256: 63497661ab0eae0a3a59292adf63033f60f8a3fc7435972dfc39083312f936eb. Verifier SHA-256: 77b761feb33ad75b146604fa8b025b3f43609ac1dcbb0b128be79a74ae4fdee9.

## Related work

- Silverman, [*Divisor divisibility sequences on tori* (2017), p. 320](https://www.impan.pl/shop/en/publication/transaction/download/product/92070#page=6) distinguishes the open classification of powerful Fibonacci numbers from the known classification of perfect powers.

- Ribenboim, [*FFF. Fibonacci: di Fiore in Fiore* (2002), §§4.2–4.6](https://www.bdim.eu/item?fmt=pdf&id=BUMI_2002_8_5A_2_329_0#page=15) is the explicit historical question. It credits R. A. Mollin, “Masser's conjecture used to prove results about powerful numbers,” *J. Math. Sci.* 7 (1996), 29–32, for an earlier incomplete ABC proof for Fibonacci finiteness, and Ribenboim–Walsh. The [2005 English exposition](https://www.fq.math.ca/Papers1/43-1/paper43-1-1.pdf#page=8), pp. 10–11, repeats the question and the conditional argument.
- Ribenboim and Walsh, [*The ABC Conjecture and the Powerful Part of Terms in Binary Recurring Sequences*](https://www.sciencedirect.com/science/article/pii/S0022314X98923150), *J. Number Theory* 74 (1999), 134–147, prove stronger asymptotic statements about the powerful parts assuming classical \(abc\). Yabuta, [*The ABC-conjecture and the powerful numbers in Lucas sequences*](https://www.fq.math.ca/Papers1/45-4/quartYabuta04_2007.pdf), *Fibonacci Quarterly* 45 (2007), 362–365, gives the broader signed-discriminant conditional finiteness. Walsh's fixed-squarefree-\(b\) conditional statement is reported in Ribenboim, [*My Numbers, My Friends* (2000), p.42, (5.23)](https://nzdr.ru/data/media/biblio/kolxoz/M/MT/Ribenboim%20P.%20My%20Numbers%2C%20My%20Friends..%20Popular%20Lectures%20on%20Number%20Theory%20%28Springer%2C2000%29%28ISBN%200387989110%29%28384s%29_MT_.pdf#page=53). The present numerical proof does not assert that (6) improves their asymptotic exponent, or classify powerful terms in arbitrary Lucas recurrences.
- Bugeaud, Mignotte and Siksek, [*Classical and modular approaches to exponential Diophantine equations I. Fibonacci and Lucas perfect powers*](https://doi.org/10.4007/annals.2006.163.969), *Ann. of Math.* 163 (2006), 969–1018, established the perfect-power lists. That theorem does not exclude mixed prime exponents such as in \(72=2^3 3^2\).
- Brillhart, Montgomery and Silverman, [*Tables of Fibonacci and Lucas factorizations*](https://doi.org/10.1090/S0025-5718-1988-0917832-6), *Math. Comp.* 50 (1988), 251–260; Kelly, [*Fibonacci and Lucas Factorizations*](https://mersennus.net/fibonacci/), current numerical table; and [*When Fibonacci and Lucas Meet Smith*](https://arxiv.org/abs/2609.01955v1), use or supply extensive finite arithmetic data. The present proof freshly checks the needed divisibility and primality certificates and supplies the infinite-to-finite argument.
- Lengyel, [*The Order of the Fibonacci and Lucas Numbers*](https://www.fq.math.ca/Scanned/33-3/lengyel.pdf), *Fibonacci Quarterly* 33 (1995), 234–239.
- The trureturing Lean result [`powerful_fibonacci_support_bound`](https://github.com/the-omega-institute/trureturing/blob/73f1139e9acef2c6aa183f35fc45cc7cfb1021bf/D5/S3/Arith/Primes/PowerfulFibonacciSupportBound.lean#L22-L38) bounds the number of powerful Fibonacci indices whose original odd depth at \(p>5\) is supported in a prescribed finite set \(S\). It proves the same four indices under a separate 5-smooth-index restriction, see [lines 69–71](https://github.com/the-omega-institute/trureturing/blob/73f1139e9acef2c6aa183f35fc45cc7cfb1021bf/D5/S3/Arith/Primes/PowerfulFibonacciSupportBound.lean#L69-L71). Neither restriction is imposed here.
- Bates, Jesubalan, Lee, Lu and Shim, [*Powerful Fibonacci polynomials over finite fields*](https://arxiv.org/abs/2601.02664v1) (2026), classify polynomials over finite fields, not powerful integer terms. Goel, [*Brocard's (1876) Problem Solved*](https://hexagonmath.org/pdf/2612.02373v1) (2026), similarly uses a twelfth-root cover for factorial and rational-power-base shifts. Equation (2), all-integral-unit behavior, small-prime losses and the Fibonacci/Lucas numerical cases are separate. No priority claim beyond these identified scopes is made.

## AI usage

OpenAI Dot (Astra 6.3, Max reasoning) derived the specialization, drafted the proof, and produced and replayed the exact certificate. No Lean formalization is claimed.

## AI Reviewers

A separate OpenAI Dot review checked the first-order local bounds and the hypotheses of the spectral estimate, and replayed the exact finite certificate.
