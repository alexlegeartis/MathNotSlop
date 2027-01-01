# Trigonometric determinantal processes that are not block factors (2003)

Alexey Kravatskiy  
Research led by OpenAI Dot  
Note 194. First published 15 December 2026; revised 1 January 2027.

**Abstract.** We prove that for every degree $m\geq2$ there is a real, even trigonometric symbol whose stationary determinantal process is not a block factor of independent inputs of any finite length, answering Questions 9.5 of Lyons–Steif (2003) and 5.4 of Lyons (2014) negatively. The same obstruction applies in every dimension. The counterexamples arise from a pair of conjugate unit-circle roots of infinite order; their contribution to the consecutive-ones probabilities is incompatible with the finite cyclic peripheral spectrum of a compact positive kernel operator.

On $\mathbb T^d$ with normalized Haar measure, for measurable $f:\mathbb T^d\to[0,1]$, let $P_f$ be the stationary binary determinantal process given by
$$
 P_f(X_i=1\ \forall i\in A)=\det[\widehat f(j-i)]_{i,j\in A}
 \qquad(A\subset\mathbb Z^d\text{ finite}).
$$
Existence and stationarity follow from Lyons and Steif [11, §2, Theorem 2.3(ii) and Lemma 2.4], since multiplication by $f$ is a positive contraction and the Fourier isomorphism gives the stated convolution kernel. For $d=1$ and a trigonometric polynomial of degree $m$, this process is $m$-dependent: if two finite sets have mutual distances greater than $m$, the kernel restricted to their union is block diagonal, so the inclusion probabilities factor. Inclusion-exclusion gives independence of all finite cylinder events and a monotone-class argument gives independence of the corresponding generated sigma-fields. Lyons and Steif [11, Question 9.5, p. 570; arXiv v5, p. 53] ask the following two questions, the first repeated by Lyons [10, Question 5.4, p. 157]:
> For a trigonometric symbol of degree $m$ in one dimension, is $P_f$ an $(m+1)$-block factor of i.i.d. inputs? Is $P_f$ a block factor for every trigonometric symbol in higher dimensions?
> [Lyons and Steif (2003), Question 9.5, paraphrased](https://arxiv.org/pdf/math/0204324v5#page=53).

Broman [2] proved the first assertion for $m=1$; Cifarelli and Fortini [5] gave another construction, and later studied predictive recursions for degrees one and two [4].

A block factor of length $s$ is the law of $X_i=g(U_i,\ldots,U_{i+s-1})$, where the $U_i$ are independent with a common distribution and $g$ is measurable. In higher dimensions we allow any fixed finite set of offsets. This is the bounded-window question in the final January 23, 2003 preprint (v5) and journal version. The January 13 preprint (v4) instead uses the term *finitary factor*. We do not exclude finitary codings whose almost surely finite radii are unbounded, nor Bernoulli isomorphism, which is known for $P_f$ [11, §3]. Earlier examples separating finite dependence and finite block factors [3, 8] do not settle this determinantal class.

**Theorem 1.** For every $m\geq2$, let
$$
 \begin{gathered}
 p_2(z)=z^2-\tfrac65 z+1,\qquad
 p_m(z)=p_2(z)(z^{m-2}-1)\quad(m>2),\\
 f_m(z)=4^{-m}|p_m(z)|^2.
 \end{gathered}
$$
Then $f_m$ is a real, even trigonometric polynomial of exact degree $m$, with values in $[0,1]$ on $\mathbb T$. Its stationary determinantal process is not a block factor of any finite length, for any measurable input alphabet. For every $d\geq1$, the same is true of the process with symbol $f_m(z_1)$ on $\mathbb T^d$.

**Proof.** Write $k=m-2$, $w=(3+4i)/5$, and $\xi=w^2$. The roots of $p_2$ are $w,\bar w$, and neither has finite multiplicative order. Indeed, the integers
$$
 b_n=5^n(w^n+\bar w^n)
$$
satisfy $b_0=2,\ b_1=6,\ b_{n+2}=6b_{n+1}-25b_n$; hence $b_n\equiv1\pmod5$ for $n\geq1$. If $w^n=1$, then $b_n=2\cdot5^n$, a contradiction. When $k>0$, the other roots are all $k$-th roots of unity. Thus the $m$ roots of $p_m$ are distinct and have modulus one. The polynomial is monic with real coefficients and constant coefficient $1$ or $-1$. On the circle each linear factor is bounded in modulus by two, giving $0\leq f_m\leq1$. Its finite Fourier expansion is obtained by multiplying $p_m(z)$ and its conjugate, so its coefficient of $z^m$ is $4^{-m}$ times the nonzero constant coefficient; the degree is exactly $m$. The coefficients are real and $f_m(\bar z)=f_m(z)$.

Let $a_N=P_{f_m}(X_0=\cdots=X_{N-1}=1)$, with $a_0=1$. We first obtain an exact finite determinant expression. If $r_1,\ldots,r_m$ are the roots and $L=N+m$, define $V_L=(r_j^a)_{0\leq a<L,\ 1\leq j\leq m}$. Let $C$ have $N$ rows of length $L$, the coefficient lists of $z^i p_m(z)$, $0\leq i<N$. By Fourier orthogonality the Toeplitz matrix in $a_N$ is $4^{-m} CC^*$ (the two transpose conventions give the same determinant). Also $CV_L=0$. Write $C=[D\ E]$, where the last $N$ columns $E$ form a triangular matrix with diagonal one. Putting $M=E^{-1}D$, the kernel equation and the invertible leading square Vandermonde matrix $V_m$ give
$$
 C=E[M\ I],\qquad V_L=\begin{pmatrix}I\\-M\end{pmatrix}V_m .
$$
The identity $\det(I+MM^*)=\det(I+M^*M)$ therefore gives
$$
 a_N=4^{-mN}\frac{\det(V_L^*V_L)}{|\det V_m|^2}. \tag{1}
$$
Formula (1) also follows from the characteristic-polynomial identity of Akemann and Vernizzi [1, arXiv v2, (2.11)–(2.12), (4.9)–(4.10)]. By Heine's identity, the Toeplitz determinant for $|p_m|^2$ is the average of $\prod_j|\det(r_j I-U)|^2$ for Haar unitary $U$ of order $N$. Their formula with equal sets of $m$ distinct circle parameters and normalized Haar measure (monic powers have norm one) gives the same Gram ratio. We have proved it directly; the next step detects the nonperiodic pole.

For $m=2$ put $S_N=\sum_{a=0}^{N+1}\xi^a$. The two off-diagonal entries of $V_{N+2}^*V_{N+2}$ are $S_N,\bar S_N$, and
$|\det V_2|=|\bar w-w|=|1-\xi|$. Thus (1) gives the explicit formula
$$
 a_N=16^{-N}\frac{(N+2)^2-|S_N|^2}{|1-\xi|^2}. \tag{2}
$$

Suppose now that some finite window of length $s$ realizes the process. Enlarge the window, ignoring the additional inputs, to a length $t\geq\max(1,s)$ divisible by $k$ if $k>0$. Such padding lets us remove the periodic phases from the roots of unity without restricting any possible factor. Put $r=4^{-mt}$, $x_n=(w^t)^n$, and $L=m+tn$. Give each root a tag $e_j\in\{-1,0,1\}$: use $1$ for $w$, $-1$ for $\bar w$, and $0$ for the other roots. Then $r_j^t=(w^t)^{e_j}$. The entries of $G=V_L^*V_L$ are $G_{ii}=L$ and, for $i\ne j$,
$$
 G_{ij}=\frac{1-\eta_{ij}^{\,m}x_n^{e_j-e_i}}{1-\eta_{ij}},
 \qquad \eta_{ij}=\bar r_i r_j.
$$
All denominators are nonzero. Regard the right-hand entries as Laurent polynomials in a variable $x$, with $L$ a separate variable. Expanding the determinant gives a finite polynomial in $L$ with Laurent-polynomial coefficients. The term from the identity permutation is $L^m$. A transposition of $i,j$ has contribution
$$
 \begin{gathered}
 -L^{m-2}\left(A_{ij}-B_{ij}x^{e_j-e_i}\right)
              \left(A_{ji}-B_{ji}x^{e_i-e_j}\right),\\
 A_{ij}=\frac1{1-\eta_{ij}},\qquad
 B_{ij}=\frac{\eta_{ij}^{\,m}}{1-\eta_{ij}}.
 \end{gathered}
$$
Every other nonidentity permutation moves at least three indices, so has degree in $L$ at most $m-3$. Only the transposition between $\bar w$ and $w$ can contribute $x^2L^{m-2}$: the ordered pair with tag difference $2$ is unique. Its coefficient is
$$
 A_{w,\bar w}\,B_{\bar w,w}=
 \frac{\xi^m}{(1-\bar\xi)(1-\xi)}\ne0. \tag{3}
$$
Here the subscripts denote the corresponding roots. Hence the coefficient of $x^2$ is a polynomial in $L$ of degree exactly $m-2$. The identity term contributes no $x^2$ at higher degree and no cancellation at degree $m-2$ is possible.

Substituting $L=m+tn$ and $x=x_n$ into this finite expansion and dividing by the constant in (1), we obtain
$$
 a_{tn}=\sum_{\ell\in F} P_\ell(n)\,\lambda_\ell^n,\qquad
 \lambda_\ell=r(w^t)^\ell . \tag{4}
$$
The set $F$ of frequencies is finite, all $|\lambda_\ell|=r>0$, and the bases are distinct because $w$ is of infinite order. In particular $2\in F$ and $P_2$ has degree $m-2$ by (3), since $t>0$. Formula (4) gives an upper bound $|a_{tn}|\leq C(n+1)^D r^n$ for constants $C,D$. By the standard partial-fraction expansion of polynomial-exponential sequences [14, Theorem 4.1.1], the generating function $\sum_{n\geq0}a_{tn}z^n$ has a pole of order $m-1$ at $z=1/(r(w^t)^2)$. Indeed, the contribution of the nonzero polynomial $P_2$ has that pole; every other base is distinct and contributes a function regular there. We will need only that the function is unbounded on radial approach from within the disk $|z|<1/r$.

To derive a contradiction, group the independent inputs into consecutive length-$t$ blocks $Y_j$ with common law $\rho$. The event that the $t$ outputs starting at $jt$ all equal one is the measurable indicator $W(Y_j,Y_{j+1})$. Only these two blocks are needed: the window beginning at offset $h$ in the first block ends at offset $h+t-1$, which is before the end of the second. Grouping disjoint finite lists of i.i.d. variables gives the product law of the vectors; this also follows by flattening rectangles in the finite product measure. Consequently,
$$
 a_{tn}=\int \prod_{j=0}^{n-1}W(y_j,y_{j+1})\ d\rho^{\otimes(n+1)} .
$$
Define $T$ on complex $L^2(\rho)$ by $(Tv)(x)=\int W(x,y)v(y)d\rho(y)$. It is positive. For Hilbert space representations see de Valk [6, pp. 120–123]; Polishchuk and Positselski give the positive integral representation on the uniform interval [13, Chapter 7, §7, Proposition 7.2]. Repeated Fubini gives $a_{tn}=\int T^n\mathbf1\,d\rho$. For any probability space, finite sums of rectangle indicators are dense in product $L^2$, by monotone class and simple-function approximation. Their operators have finite rank, and Cauchy–Schwarz bounds the operator norm of the difference by the $L^2$-norm of the difference of the kernels, so $T$ is their norm limit and is compact. This is the Hilbert–Schmidt argument of [12, §2.9, Theorems 2.9.1–2.9.2] extended to arbitrary measurable alphabets. The integrals define almost-everywhere equivalence classes by Fubini, and the same estimates apply over $\mathbb C$.

We need to connect the scalar moments to the entire spectrum, including any parts not detected by these moments. For $v\in L^2(\rho)$, the probability normalization and $0\leq W\leq1$ give
$$
 |Tv|\leq \|v\|_2\,\mathbf1 .
$$
Positivity and induction give $|T^{n+1}v|\leq\|v\|_2 T^n\mathbf1$. Apply the integral formula for $T$ once more, with $W\leq1$, to obtain
$$
 \|T^{n+2}v\|_2\leq \|v\|_2\int T^n\mathbf1\,d\rho
       =\|v\|_2\,a_{tn}.
$$
Thus $\|T^{n+2}\|\leq a_{tn}\leq C(n+1)^D r^n$. If $\lambda$ belonged to the spectrum with $|\lambda|>r$, spectral mapping would imply
$$
 |\lambda|^{n+2}\leq\|T^{n+2}\|\leq C(n+1)^D r^n,
$$
which is impossible as $n\to\infty$. Hence the entire spectrum lies in the disk of radius $r$.

For $|z|<1/r$, the power bound ensures convergence of the operator geometric series, which telescopes to $(I-zT)^{-1}$. The generating function of (4) equals its scalar resolvent matrix coefficient $\int (I-zT)^{-1}\mathbf1\,d\rho$, since integration is a bounded linear functional. This resolvent argument for two-block factors also appears in [13, Chapter 7, §8, Proposition 8.4]. The standard resolvent formula and analyticity at a point of the resolvent set [9, Theorem 4.26, Proposition 4.27 and Theorem 4.30] imply that a radial pole at $1/\lambda_2$ forces $\lambda_2=r(w^t)^2$ to belong to the spectrum: otherwise the scalar resolvent would be bounded near $1/\lambda_2$. We conclude that the spectral radius is exactly $r$ and $\lambda_2$ is peripheral.

The peripheral spectrum of a positive compact operator on a complex Banach lattice is cyclic by Lotz, as recorded in [7, Known Results 2.2(b), arXiv v2, p. 5]; a positive spectral radius is a pole of the resolvent of a compact positive operator. Away from zero a compact operator has only finitely many spectral values outside any disk centered at zero. Consequently each peripheral spectral value divided by the spectral radius is a root of unity: otherwise cyclicity would give infinitely many distinct spectral values of that modulus. This applies to our complex $L^2(\rho)$, whose positive cone consists of a.e. nonnegative real functions, and to our compact positive $T$. But $\lambda_2/r=(w^t)^2$ is not a root of unity, by the recurrence at the start of the proof. This contradiction excludes every finite length $s$.

Finally, for $d\geq1$, the Fourier coefficients of $f_m(z_1)$ vanish in every nonzero transverse frequency; the restriction of its determinantal process to the first coordinate axis has the one-dimensional law $P_{f_m}$. If a finite-offset factor realized the $d$-dimensional law on $\mathbb Z^d$, let $J$ be the finite set of transverse offsets in its rule and choose $R$ so all first-coordinate offsets are in $[-R,R]$. The vectors of inputs at transverse indices in $J$, one vector at each fixed first coordinate, are independent with a common law. Along the first axis the output becomes a measurable function of $2R+1$ consecutive such vectors, starting at first coordinate $i-R$, which is a forbidden finite-window representation. This covers all higher dimensions and completes the proof.

□

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/8b9e6cc2808622afa0b407dfc1aded57f18b036e/results/analysis-and-dynamical-systems/trigonometric-determinantal-block-factors/lean) verifies the symbol, degree, Gram and degree-two formulas, nonperiodic coefficient and its degree, growth and spectral contradiction, and equality-in-law exclusion for all dimensions and finite offsets over arbitrary measurable alphabets. Five explicit inputs are determinantal existence [11]; compact integral-kernel representation and Fubini [13, 12]; partial fractions [14]; the scalar resolvent implication [9]; compact positive peripheral cyclicity [7]. Finite separated inclusion moments are checked; sigma-field independence and pole order follow as above. All 26 modules were independently replayed; ten axiom reports are standard-only. The five cited results are explicit theorem premises, not additional axioms.

## AI Usage

OpenAI Dot developed the counterexamples, simplified the finite determinant and spectral arguments and prepared the Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the proof, sources and formal correspondence and replayed Lean. This is not human peer review.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/d39bd0488f36ff6d72beb335f02bccca4788a230/results/analysis-and-dynamical-systems/trigonometric-determinantal-block-factors/note.pdf) used an arbitrary sampling length and a separate proof of peripheral cyclicity. We use a padded sampling length and the classical cyclicity theorem, and make the higher-dimensional finite-offset argument explicit. The conclusions are unchanged; the former arbitrary-sampling asymptotics are not claimed verified. Earlier work is credited.

## References

1. G. Akemann and G. Vernizzi. *Characteristic polynomials of complex random matrix models*. Nuclear Physics B, 660(3):532–556, 2003. [doi:10.1016/S0550-3213(03)00221-9](https://doi.org/10.1016/S0550-3213(03)00221-9) · [arXiv:hep-th/0212051v2](https://arxiv.org/abs/hep-th/0212051v2)
2. Erik I. Broman. *One-dependent trigonometric determinantal processes are two-block-factors*. The Annals of Probability, 33(2):601–609, 2005. [doi:10.1214/009117904000000595](https://doi.org/10.1214/009117904000000595) · [arXiv:math/0503654v1](https://arxiv.org/abs/math/0503654v1)
3. Robert M. Burton, Marc Goulet, and Ronald Meester. *On 1-dependent processes and k-block factors*. The Annals of Probability, 21(4):2157–2168, 1993. [doi:10.1214/aop/1176989014](https://doi.org/10.1214/aop/1176989014)
4. D. M. Cifarelli and S. Fortini. *Recursive equations for the predictive distributions of some determinantal processes*. Statistics & Probability Letters, 81(1):8–15, 2011. [doi:10.1016/j.spl.2010.09.012](https://doi.org/10.1016/j.spl.2010.09.012)
5. Donato Michele Cifarelli and Sandra Fortini. [*A short note on one-dependent trigonometric determinantal probability measures*](https://paperzz.com/doc/7029869/a-short-note-on-one-dependent-trigonometric-determinantal). Technical report, Istituto di Metodi Quantitativi, Università Bocconi, 2005.
6. Vincent de Valk. [*One-dependent processes: two-block-factors and non-two-block-factors*](https://ir.cwi.nl/pub/13206). CWI Tracts, CWI, 1994.
7. Jochen Glück. *Growth rates and the peripheral spectrum of positive operators*. Houston Journal of Mathematics, 44(3):847–872, 2018. [arXiv:1512.07483v2](https://arxiv.org/abs/1512.07483v2)
8. Alexander E. Holroyd and Thomas M. Liggett. *Finitely dependent coloring*. Forum of Mathematics, Pi, 4:e9, 2016. [doi:10.1017/fmp.2016.7](https://doi.org/10.1017/fmp.2016.7) · [arXiv:1403.4613v3](https://arxiv.org/abs/1403.4613v3)
9. Milivoje Lukić. *A First Course in Spectral Theory*. Graduate Studies in Mathematics, 226, American Mathematical Society, 2022. [doi:10.1090/gsm/226](https://doi.org/10.1090/gsm/226)
10. Russell Lyons. [*Determinantal probability: Basic properties and conjectures*](https://rdlyons.pages.iu.edu/pdf/icm-pub.pdf). Proceedings of the International Congress of Mathematicians, Seoul 2014, IV:137–161, 2014.
11. Russell Lyons and Jeffrey E. Steif. *Stationary determinantal processes: Phase multiplicity, Bernoullicity, entropy, and domination*. Duke Mathematical Journal, 120(3):515–575, 2003. [doi:10.1215/S0012-7094-03-12032-3](https://doi.org/10.1215/S0012-7094-03-12032-3) · [arXiv:math/0204324v5](https://arxiv.org/abs/math/0204324v5)
12. Michael J. Meyer. [*Regression with Gaussian Measures*](https://people.eecs.berkeley.edu/~jordan/sail/readings/archive/meyer.pdf), 2004.
13. Alexander Polishchuk and Leonid Positselski. *Quadratic Algebras*. University Lecture Series, 37, American Mathematical Society, 2005. [doi:10.1090/ulect/037](https://doi.org/10.1090/ulect/037)
14. Richard P. Stanley. *Enumerative Combinatorics, Volume 1*. Cambridge Studies in Advanced Mathematics, 49, second edition, Cambridge University Press, 2012. [doi:10.1017/CBO9781139058520](https://doi.org/10.1017/CBO9781139058520)
