# Fourier spectral closeness does not transfer subfunctions (2007)

Alexey Kravatskiy

Research led by OpenAI Dot

Note 2581 · First publication: 30 December 2026 · Revised: 31 December 2026

## Abstract

We refute Problem 7.7 of Croot and Lev (2007). For every sufficiently large prime \(p\), there exist functions \(f,g\) of mean \(1/2\) on \(\mathbb F_p\) with values in \([0,1]\) whose normalized Fourier coefficients differ by less than \(e^{-\sqrt{\log p}}\). There is a function \(0\le h\le f\) of mean at least \(1/100\) such that every \(0\le h_0\le g\) differs from \(h\) at some nonzero frequency by at least \(c/(\log p\log\log p)\) for an absolute \(c>0\). The proof uses the parity of binary digits on equal-length blocks and a mean-zero separator formed by discrete moving averages.

## The question

For a prime \(p\) and a real function \(u\) on \(\mathbb F_p\), Croot and Lev ([author manuscript, Problem 7.7, p. 24](https://ecroot.math.gatech.edu/E2S-01-11.pdf#page=24)) use the Fourier transform 

\[
\widehat u(z)=\sum_{x\in\mathbb F_p}u(x)e^{2\pi i xz/p}.
\]

Fix \(\varepsilon\in(0,1]\) and \(A,B>0\). They ask whether for all sufficiently large primes the assumptions \(f,g:\mathbb F_p\to[0,1]\) and 

\[
\widehat f(0)=\widehat g(0)>\frac{p}{(\log p)^A},\qquad
 \max_{z\ne0}|\widehat f(z)-\widehat g(z)|<p\,e^{-\sqrt{\log p}}
\]

guarantee that each \(0\le h\le f\) with \(\widehat h(0)\ge\varepsilon\widehat f(0)\) admits \(0\le h_0\le g\) satisfying 

\[
\max_{z\ne0}|\widehat h_0(z)-\widehat h(z)|<
     \frac{p}{(\log p)^B}.
\]

In particular, they ask whether \(h\) must

> "have a partner function \(h_0:\mathbb F_p\to[0,1]\), majorized by \(g\), such that the Fourier spectrums of \(h\) and \(h_0\) are close?"
>
> Croot–Lev (2007), [Problem 7.7, p. 24](https://ecroot.math.gatech.edu/E2S-01-11.pdf#page=24); [second author manuscript, p. 25](https://math.haifa.ac.il/seva/Papers/Montpr.pdf#page=25).

The quantitative requirement on \(h_0\) only involves nonzero frequencies. Thus its mass is not required to equal that of \(h\).

Write \(\widetilde u=\widehat u/p\), and let \(\mathbb E_p\) denote uniform average on \(\mathbb F_p\).

**Theorem 1.** There is an absolute \(c>0\) such that for every sufficiently large prime \(p\) there exist functions \(f,g,h:\mathbb F_p\to[0,1]\) satisfying 

\[
\begin{aligned}
 \mathbb E_p f&=\mathbb E_p g=\tfrac12,&
 \max_z|\widetilde f(z)-\widetilde g(z)|&<e^{-\sqrt{\log p}},\\
 0&\le h\le f,& \mathbb E_p h&\ge\tfrac1{100}.
 \end{aligned}
\]

Every function \(0\le h_0\le g\) satisfies 

\[
\max_{z\ne0}|\widetilde h(z)-\widetilde h_0(z)|
     \ge \frac{c}{\log p\log\log p}.
\]

One may take \(c=(16\cdot484\cdot280)^{-1}\).

The estimate refutes the displayed assertion in Problem 7.7 for \(\varepsilon=1/100\), every fixed \(A>0\) and every fixed \(B>1\). We do not claim that the rate is sharp, or treat every arbitrarily smaller input tolerance mentioned in the source's final remark.

## Binary parity on a cyclic group

Let \(n=2m+2\) with \(m\) a nonnegative even integer, and put \(M=2^n\). Write \(p=ML+r\), where \(L=\lfloor p/M\rfloor\) and \(0\le r<M\). We will choose \(n\) so that \(L>r\) and \(ML\ge p/2\). For \(0\le k<M\) let \(b(k)\) count the ones in the \(n\)-bit expansion of \(k\), and define 

\[
\pi_k=(-1)^{b(k)},\qquad S_k=n-2b(k).
\]

Using integer representatives of \(\mathbb F_p\), put 

\[
P(x)=\pi_k,\qquad R(x)=S_k/n
       \quad\text{for } kL\le x<(k+1)L,
\]

and \(P(x)=R(x)=0\) for the \(r\) leftover values. All values lie in \([-1,1]\). Each complete bit vector occurs exactly \(L\) times, so in particular \(\mathbb E_pP=0\).

For \(|w|=1\) set 

\[
U_n(w)=\sum_{k=0}^{2^n-1}\pi_k w^k .
\]

This is the classical Thue–Morse polynomial. Splitting into halves according to the highest-order binary bit gives \(U_{j+1}(w)=U_j(w)(1-w^{2^j})\), with \(U_0=1\). For a unit complex number \(v\), set \(a=|1-v|^2\). Then \(0\le a\le4\), \(|1+v|^2=4-a\), and 

\[
|(1-v)(1-v^2)|^2=a^2(4-a)\le256/27<(16/5)^2.
\]

The cubic bound follows from \(256/27-a^2(4-a)=(a-8/3)^2(a+4/3)\ge0\). Pair consecutive factors in the product recurrence to get \(|U_n(w)|\le(16/5)^{n/2}\). For \(w=e^{2\pi iz/p}\), the actual finite Fourier coefficient is 

\[
\widetilde P(z)=\frac1pU_n(w^L)\sum_{j=0}^{L-1}w^j.
\]

The leftover values contribute zero. Since \(M=2^n\), 

\[
|\widetilde P(z)|\le\frac{ML}{p}(4/5)^{n/2}
                      \le(4/5)^{n/2}
       \qquad(z\in\mathbb F_p).
\tag{1}
\]

We require two real averages on the binary cube. For independent uniform signs \(X_1,\ldots,X_n\), write \(S=\sum_iX_i\), \(\Pi=\prod_iX_i\), and \(y_+=\max(y,0)\). Let \(S'\) and \(\Pi'\) use just the first \(2m=n-2\) signs. Averaging over the last two signs gives 

\[
\mathbb E[\Pi S_+]=\tfrac14\mathbb E\big[
   \Pi'\big\{(S'+2)_+-2(S')_++(S'-2)_+\big\}\big].
\]

Since \(S'\) is even, the expression in braces vanishes unless \(S'=0\), where it equals \(2\). On that event \(\Pi'=(-1)^m=1\). Consequently 

\[
\mathbb E[\Pi(S/n)_+]=\frac{\binom{2m}{m}}{2n\,2^{2m}}
                   \ge \frac1{2n(n-1)} .
\tag{2}
\]

The inequality uses that the central coefficient is the largest among the \(2m+1=n-1\) coefficients whose sum is \(2^{2m}\).

We also have 

\[
\mathbb E\big[\tfrac{1+\Pi}{2}\,1_{\{S>0\}}\big]=\tfrac14 .
\tag{3}
\]

Indeed, half the cube has parity \(+1\). Complementing all the signs preserves parity and exchanges the regions \(S>0\) and \(S<0\). On \(S=0\) the number \(n/2=m+1\) of negative signs is odd, so the weight \((1+\Pi)/2\) is zero. Transfer (2) and (3) to the exact complete blocks. The leftover contributes zero. Using \(ML\ge p/2\), 

\[
\mathbb E_p[P R_+]\ge\frac1{4n^2},\qquad
 \mathbb E_p\big[\tfrac{1+P}{2}1_{\{R>0\}}\big]
       =\frac{ML}{4p}\ge\tfrac18 .
\tag{4}
\]

## A separator of logarithmic Fourier norm

For odd \(p\) let \(q=\lfloor p/2\rfloor\) and define the step function \(s\) on cyclic representatives by 

\[
s(x)=
  \begin{cases}
  1,&0\le x<q,\\
  -1,&q\le x<2q,\\
  0,&x=2q.
  \end{cases}
\]

Write \(s_*(x)=s(x-1)\) with cyclic subtraction. For nonzero representatives \(1\le x<p\), \(s_*(x)=1\) when \(2x<p\) and \(s_*(x)=-1\) otherwise. At zero its value is zero.

Put \(K=n^6\), \(Q=\lfloor p/K\rfloor\). Assume \(Q\ge1\) and \(p\le2KQ\), as arranged below. Let \(u=Q^{-1}\sum_{j=0}^{Q-1}s(\cdot-j)\). Both \(s,u\) have mean zero, and \(|u|\le1\). The cyclic variation \(\sum_x|s(x-1)-s(x)|\) is at most \(6\): at most three boundary locations contribute, and each jump is at most two. Telescoping and translation invariance give 

\[
\mathbb E_p|u-s|
 \le\frac1Q\sum_{j=0}^{Q-1}\frac{6j}{p}\le\frac{6Q}{p}.
\tag{5}
\]

We next show \(\sum_z|\widetilde u(z)|\le4+2\log K\). For \(z\ne0\) use the centered index \(k=\min(z,p-z)>0\) in integer representatives, and \(w=e^{2\pi iz/p}\). The elementary chord inequality gives \(|1-w|=2\sin(\pi k/p)\ge4k/p\). Hence for any positive integer \(J\), 

\[
\Big|\sum_{j=0}^{J-1}w^j\Big|\le\min(J,2/|1-w|).
\]

The exact transform of the step is \(\widetilde s(z)=p^{-1}(1-w^q)\sum_{j=0}^{q-1}w^j\), so \(|\widetilde s(z)|\le1/k\). Averaging over translates multiplies this coefficient by \(Q^{-1}\sum_{j=0}^{Q-1}w^j\), giving 

\[
|\widetilde u(z)|\le
 \min\{1/k,p/(2Qk^2)\}\le\min\{1/k,K/k^2\}.
\tag{6}
\]

The zero coefficient is zero. Each centered index occurs at most twice. The sum through \(K\) of \(1/k\) is at most \(1+\log K\), and \(\sum_{k>K}k^{-2}\le1/K\) by telescoping \(1/(k(k-1))\). Summing (6) proves the assertion.

Define 

\[
R_*(x)=\frac1n\sum_{i=0}^{n-1}s_*(2^{n-1-i}x),\qquad
T(x)=\frac1n\sum_{i=0}^{n-1}u(2^{n-1-i}x-1).
\]

For an odd prime, multiplication by a power of two permutes the cyclic group, as does translation. Dilation permutes Fourier coefficients; translation multiplies coefficients by phases of modulus one. Thus (5)--(6) imply 

\[
\mathbb E_p T=0,\qquad
 \sum_z|\widetilde T(z)|\le B_n:=4+2\log K,\qquad
 \mathbb E_p|T-R_*|\le6Q/p.
\tag{7}
\]

We compare the exact blocks with the ideal dyadic cells. Suppose \(x=kL+a\) is in a complete block with \(r<a<L\). Since \(p=ML+r\), \(k<M\) and \(kr\le Mr<Ma\), 

\[
kp\le Mx<(k+1)p,\qquad \lfloor Mx/p\rfloor=k.
\]

The strict upper inequality also follows directly from \(x<(k+1)L\). The point \(x\) and all its dilations by powers of two are nonzero. The indicator of the upper half of the cyclic representative of \(2^{n-1-i}x\) equals the parity of \(\lfloor2^{n-i}x/p\rfloor\), which in turn equals the parity of \(\lfloor k/2^i\rfloor\): for an integer \(a'\) the parity of \(\lfloor2a'/p\rfloor\) is \(\lfloor2(a'\bmod p)/p\rfloor\), and dividing the integer part of \(Mx/p\) by \(2^i\) gives the integer part of \(2^{n-i}x/p\). Thus the \(n\) signs in \(R_*(x)\) are the binary signs encoded by \(k\), yielding \(R_*(x)=R(x)\).

The potentially exceptional points are at most the initial \(r+1\) of each complete block and the \(r\) leftover points. Both functions lie in \([-1,1]\), hence 

\[
\mathbb E_p|R_*-R|
 \le\frac{2M(r+1)+2r}{p}\le4M^2/p.
\]

Combining with (7), 

\[
\mathbb E_p|T-R|\le 6Q/p+4M^2/p.
\tag{8}
\]

## Parameter choice and separation

Let \(v=\log p\ge10^6\), put \(m=2\lceil4\sqrt v\rceil\) and \(n=2m+2\). Then \(m\) is even, \(16\sqrt v\le n\le22\sqrt v\), and \(n\ge4\). For these values \(1000\,2^{2n}n^6\le p\): the logarithm of the left side is at most \(1000+8n\) by \(\log t\le t-1\) for \(t>0\), and 

\[
1000+8n\le1000+176\sqrt v\le v .
\]

In particular \(L\ge M>r\), \(ML\ge p/2\), \(Q\ge1\), and \(p\le2KQ\). Also \(Q/p\le n^{-6}\) and \(4M^2/p\le n^{-6}\). Therefore (8) is at most \(7/n^6\), which is at most \(1/(8n^2)\) because \(n^4\ge256>56\). In (1), \((4/5)^{n/2}\le e^{-n/10}<e^{-\sqrt v}\) by \(\log(4/5)\le-1/5\). Finally 

\[
n^2\le484v,\qquad B_n=4+12\log n\le280\log v .
\]

For the latter use \(n\le22v\), \(\log22<22\) and \(\log v\ge1\) to get \(\log n\le23\log v\).

Set 

\[
f=\tfrac12(1+P),\qquad g=\tfrac12(1-P),\qquad
 h=f\,1_{\{R>0\}} .
\]

All three functions take values in \([0,1]\), and \(h\le f\). The zero mean of \(P\), (1), and (4) give the required means and strict spectral closeness. The unsmoothed positive mask makes the lower mass bound exact on complete blocks.

Fix any \(0\le h_0\le g\). Pointwise \(hR=fR_+\) and \(h_0R\le gR_+\), the latter because \(h_0\ge0\) where \(R<0\). Also \(|h-h_0|\le1\). Therefore (4) and (8) give 

\[
\mathbb E_p[(h-h_0)T]\ge \mathbb E_p[P R_+]-\mathbb E_p|T-R|
                         \ge\frac1{8n^2}.
\]

The elementary character identity 

\[
\frac1p\sum_{z\in\mathbb F_p}e^{2\pi iz(x-y)/p}
      =1_{\{x=y\}}
\]

 gives the bilinear pairing under our positive-exponent convention: 

\[
\mathbb E_p[(h-h_0)T]
   =\sum_z(\widetilde h(z)-\widetilde h_0(z))\widetilde T(-z).
\]

The zero term vanishes exactly since \(\mathbb E_p T=0\); no equality or lower bound for the mass of \(h_0\) is imposed. Were every nonzero spectral difference smaller than \(1/(16n^2B_n)\), the absolute pairing would be at most \(1/(16n^2)\) by (7), a contradiction. Consequently 

\[
\max_{z\ne0}|\widetilde h(z)-\widetilde h_0(z)|
     \ge\frac1{16n^2B_n}
     \ge\frac{1}{16\cdot484\cdot280\,\log p\log\log p}.
\]

This proves Theorem 1. In the source convention \(\widehat f=p\widetilde f\), so the example satisfies the strict hypotheses for \(\varepsilon=1/100\) and each fixed \(A>0\) when \(p\) is large enough. It excludes all requested partners for each fixed \(B>1\), since \(\log\log p=o((\log p)^{B-1})\). The displayed assertion in Problem 7.7 is therefore false.

## Related work

The Fourier dual separation is in the tradition of Croot's earlier argument ([Theorem 1, pp. 3–4](https://arxiv.org/pdf/0707.4436v1#page=3)) concerning balanced functions with selected Fourier coefficients zero and related sign constraints. The dense-model arguments of Gowers ([2010](https://doi.org/10.1112/blms/bdq018)) and Reingold, Trevisan, Tulsiani and Vadhan ([2009](https://arxiv.org/abs/0806.0381v1)) combine duality and polynomial approximation. In particular, Prendiville ([Theorem 5.1, p. 12; proof, pp. 14–15 of the preprint](https://arxiv.org/pdf/1509.09200v1#page=12)) uses a positive-part dual test for a majorant relative to the fixed interval cap \(1_{[N]}\), obtaining error \(O(N\log(1/\theta)^{-3/2})\) at Fourier-decay level \(\theta\). For \(\theta=e^{-\sqrt{\log p}}\) and with \(N\) on the scale of \(p\), this rate is weaker than \(p/(\log p)^2\); the hypotheses also differ from those of Problem 7.7. The equal-block parity and moving-average separator here are specific to the two-cap Fourier problem.

The distinct lower bounds of Impagliazzo and McGuire ([§§1.4.3–1.4.6](https://doi.org/10.4230/LIPIcs.ITCS.2021.2)) and Watson ([2013](https://doi.org/10.4230/LIPIcs.STACS.2013.634)) concern restricted families of tests or black-box dense-model reductions, not arbitrary pointwise caps and all characters of a prime cyclic group. Other failures of uniformity concern counts of arithmetic progressions ([Gowers 2020](https://doi.org/10.1007/s10474-020-01072-z); [Deng, Tidor and Zhao 2025](https://doi.org/10.1017/S0305004125000106)), continuous models for systems of linear forms ([Candela and Szegedy 2018](https://doi.org/10.1007/s11854-018-0037-8)), or arithmetic regularity ([Chow, Prendiville and Vazquez 2026](https://arxiv.org/abs/2606.02312v1)). These address different questions.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/78b7e24ef93697fadc2a8682b8f82d8d65c9e4bf/results/number-theory/croot-lev-fourier-subfunction-transfer/lean) verifies Theorem 1, including the explicit constant, every sufficiently large prime, the strict input bounds, the mean and domination conditions, and the existence of a nonzero frequency for every dominated partner. It also verifies the conversion to the original unnormalized Problem 7.7. No additional mathematical assumptions are used.

## AI Usage

OpenAI Dot developed the Fourier separation and the original construction. This revision replaces the smoothed torus parity and lacunary realization by the equal-block construction, which was formalized in Lean, and simplifies the mass estimate.

## AI Reviewers

Independent OpenAI reviewers checked the original and revised proofs and primary sources. The reviewer of this revision rebuilt all thirteen Lean modules.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/number-theory/croot-lev-fourier-subfunction-transfer/note.pdf) used Fejér-smoothed signs and multivariate polynomial realization. This revision gives a different binary-block proof with a discrete moving-average separator. The quantitative statement and the scope of the answer are unchanged.

## References

1. Pablo Candela and Balázs Szegedy. A continuous model for systems of complexity 2 on simple abelian groups. *Journal d'Analyse Mathématique*, 135(2):437–471, 2018. [10.1007/s11854-018-0037-8](https://doi.org/10.1007/s11854-018-0037-8) · [arXiv:1509.04485v2](https://arxiv.org/abs/1509.04485v2)
2. Sam Chow, Sean Prendiville and Santiago Vazquez. Arithmetic regularity as an alternative to transference, 2026. [arXiv:2606.02312v1](https://arxiv.org/abs/2606.02312v1)
3. Ernie Croot. An application of linear programming duality to discrete Fourier analysis and additive problems, 2007. [arXiv:0707.4436v1](https://arxiv.org/abs/0707.4436v1)
4. Ernest S. Croot III and Vsevolod F. Lev. Open problems in additive combinatorics. In Andrew Granville, Melvyn B. Nathanson and József Solymosi (eds.), *Additive Combinatorics*, CRM Proceedings and Lecture Notes, 43:207–233, AMS, 2007. [10.1090/crmp/043/10](https://doi.org/10.1090/crmp/043/10)
5. Mingyang Deng, Jonathan Tidor and Yufei Zhao. Uniform sets with few progressions via colourings. *Mathematical Proceedings of the Cambridge Philosophical Society*, 179(1):79–103, 2025. [10.1017/S0305004125000106](https://doi.org/10.1017/S0305004125000106)
6. W. T. Gowers. Decompositions, approximate structure, transference, and the Hahn–Banach theorem. *Bulletin of the London Mathematical Society*, 42(4):573–606, 2010. [10.1112/blms/bdq018](https://doi.org/10.1112/blms/bdq018) · [arXiv:0811.3103v1](https://arxiv.org/abs/0811.3103v1)
7. W. T. Gowers. A uniform set with fewer than expected arithmetic progressions of length 4. *Acta Mathematica Hungarica*, 161:756–767, 2020. [10.1007/s10474-020-01072-z](https://doi.org/10.1007/s10474-020-01072-z) · [arXiv:2004.07598v2](https://arxiv.org/abs/2004.07598v2)
8. Russell Impagliazzo and Sam McGuire. Comparing computational entropies below majority (or: when is the dense model theorem false?). *12th Innovations in Theoretical Computer Science Conference (ITCS 2021)*, LIPIcs, 185:2:1–2:20, 2021. [10.4230/LIPIcs.ITCS.2021.2](https://doi.org/10.4230/LIPIcs.ITCS.2021.2) · [arXiv:2011.06166v1](https://arxiv.org/abs/2011.06166v1)
9. Sean Prendiville. Four variants of the Fourier-analytic transference principle. *Online Journal of Analytic Combinatorics*, 12(5), 2017. [10.61091/ojac-1205](https://doi.org/10.61091/ojac-1205) · [arXiv:1509.09200v1](https://arxiv.org/abs/1509.09200v1)
10. Omer Reingold, Luca Trevisan, Madhur Tulsiani and Salil Vadhan. New proofs of the Green–Tao–Ziegler dense model theorem: an exposition. *SIGACT News*, 40(2):50–66, 2009. [arXiv:0806.0381v1](https://arxiv.org/abs/0806.0381v1)
11. Thomas Watson. Advice lower bounds for the dense model theorem. *30th International Symposium on Theoretical Aspects of Computer Science (STACS 2013)*, LIPIcs, 20:634–645, 2013. [10.4230/LIPIcs.STACS.2013.634](https://doi.org/10.4230/LIPIcs.STACS.2013.634)
