# An explicit Dirichlet integral for generalized translation on a simplex (2004)

## Original question

> “One interesting question is to find such a formula for the classical weight function” (2004, §4.2, p.18, referring to Wκ^T in (1.9).)

**Status:** Proof via reduction. **Significance:** ★★★★.

Part of [SLOP: Small and Large Open Problems in Mathematics with AI at scale](https://mathnotslop.github.io/).

## Original sources and exact scope

Yuan Xu, *Generalized translation operator and approximation in several variables*, arXiv:math/0401417v1 (29 Jan 2004), J. Comput. Appl. Math. 178(1–2) (2005), 489–512, DOI 10.1016/j.cam.2004.02.029. Exact open question p18, §4.2 following Proposition 4.5 in v1:
https://arxiv.org/pdf/math/0401417v1#page=18
“One interesting question is to find such a formula for the classical weight function” \(W_\kappa^T\) in (1.9). Direct author revised manuscript 26 February 2004:
https://pages.uoregon.edu/yuan/paper/JCAM.pdf#page=22. Eq. (1.9) on p3 and Proposition 4.5 on p21, proof and question on p22 visually verified. Original Eq. (1.9) is
\[
W_\kappa^T(x)=\prod_{i=1}^{d}x_i^{\kappa_i-1/2}\,(1-\sum_{i=1}^{d}x_i)^{\kappa_{d+1}-1/2},
\quad \kappa_i\ge 0,
\]
with \(h_\kappa=\prod_{i=1}^d |y_i|^{\kappa_i}\) and \(\kappa_{d+1}=\mu\). The spectral multiplier from Proposition 4.5(2) is \(c_n(\theta)=P_n^{(\lambda-1/2,-1/2)}(\cos2\theta)/P_n^{(\lambda-1/2,-1/2)}(1)\), \(\lambda=\sum_{i=1}^{d+1}\kappa_i+(d-1)/2\), for the projection onto orthogonal exact-degree-\(n\) polynomials, NOT all degree-at-most-\(n\).

Reposed by Xu in L. Baratchart, A. Martínez-Finkelshtein, D. Jimenez, D. S. Lubinsky, H. N. Mhaskar, I. Pritsker, M. Putinar, N. Stylianopoulos, V. Totik, P. Varjú, Y. Xu, *Open Problems in Constructive Function Theory*, Electronic Transactions on Numerical Analysis 25 (2006), 511–525, §12 pp522–523.
https://emis.de/ft/18860#page=13
The exact source asks for the integral formula for the same \(T_\theta^\kappa\), refers to the same 2005 article as [42], and prints the weighted sphere \(h_\kappa^2(y)=\prod_{i=1}^{d+1}|y_i|^{2\kappa_i}\) and weight on the ball \(\prod_{i=1}^d|y_i|^{2\kappa_i}(1-\|y\|^2)^{\kappa_{d+1}-1/2}\). The display for \(W_\kappa\) on p522 has several typographical slips (missing \(-1/2\), repeated last index, inconsistent |x|1); the 2004 explicit definition Eq. (1.9) and the displayed sphere/ball weights identify the intended source operator unambiguously. This note solves the actual operator defined in Xu 2004/05 and repeated in 2006, not an unrelated multiplier built by treating these typographical slips as new definitions.

## Theorem

Use homogeneous simplex coordinates \(x=(x_1,\ldots,x_{d+1})\), \(x_i\ge0,\ \sum_i x_i=1\), omitting the last coordinate when considering a polynomial/function on \(T^d\). Set \(a=(\sqrt{x_1},\ldots,\sqrt{x_{d+1}})\), \(K=\sum_{i=1}^{d+1}\kappa_i\), and \(\lambda=K+(d-1)/2\). Let \(U\) have normalized uniform surface measure on the unit sphere of \(a^\perp\subset\mathbf R^{d+1}\) (dimension \(d\), so for \(d=1\) two equally likely points). Independently sample
\[
(R_0,R_1,\ldots,R_{d+1})\sim\operatorname{Dirichlet}(d/2,\kappa_1,\ldots,\kappa_{d+1});
\]
coordinates with zero parameter are identically zero, and if all \(\kappa_i=0\) then \(R_0=1\). For \(0\le\theta\le\pi\), put \(c=\cos\theta,s=\sin\theta\) and
\[
\boxed{Y_i=(c\sqrt{x_i}+s\sqrt{R_0}U_i)^2+s^2R_i,\qquad
T_\theta^\kappa f(x)=\mathbb E[f(Y_1,\ldots,Y_d)].}
\]
Every \(Y_i\ge0\), and \(\sum_iY_i=c^2+s^2(R_0+\sum_iR_i)+2cs\sqrt{R_0}\,a\cdot U=1\). This is an explicit integral on a fixed-dimensional real sphere and a Dirichlet simplex. When every \(\kappa_i>0\), the Dirichlet density with respect to \(dr_1\cdots dr_{d+1}\) on \(r_i>0,\sum_i r_i<1\), \(r_0=1-\sum_i r_i\), is
\[
\frac{\Gamma(d/2+K)}{\Gamma(d/2)\prod_i\Gamma(\kappa_i)}
r_0^{d/2-1}\prod_i r_i^{\kappa_i-1}.
\]
Use the analogous lower-dimensional density for zero parameters. The formula holds pointwise on the closed simplex for all polynomial and continuous inputs; for all \(L^p(W_\kappa^T),1\le p<\infty\), it holds almost everywhere and gives the contractive extension of Xu's operator (in particular the original \(L^2\) problem). It is positivity preserving, preserves normalized Dirichlet\((\kappa_i+1/2)\) measure, and works at \(\theta=0,\pi\) and every simplex face. No general reflection-group weight or Dunkl translation on Euclidean space is claimed.

## Proof

**1. Genuine sphere model for nonnegative half-integers.** Assume \(\kappa_i\in\frac12\mathbf Z_{\ge0}\). Let \(m_i=2\kappa_i+1\), \(N=\sum_i m_i=d+1+2K\), and split Euclidean \(\mathbf R^N\) into orthogonal blocks \(\mathbf R^{m_i}\). For \(z\in S^{N-1}\), define \(q_i(z)=\|z^{(i)}\|^2\). The pushforward of normalized Haar surface measure under \(q\) is Dirichlet\((m_i/2)=\operatorname{Dirichlet}(\kappa_i+1/2)\), since a normalized standard Gaussian in \(\mathbf R^N\) is uniform and its independent block norm squares are gamma variables with these shapes and common scale.

Fix \(v\in S^{N-1}\) with block \(v^{(i)}=(\sqrt{x_i},0,\ldots,0)\), and let \(w\) be normalized uniform in the unit sphere of \(v^\perp\). Ordinary spherical translation at \(v\) is the mean over \(cv+sw\). Decompose \(v^\perp\) as orthogonal sum of its longitudinal \(d\)-dimensional subspace (one first coordinate in each block, constrained by orthogonality to \(a\)), naturally isometric to \(a^\perp\), and transverse subspaces of dimensions \(m_i-1=2\kappa_i\) in each block. This remains true if some \(x_i=0\), since a first coordinate is still designated in each block and \(a^\perp\) has dimension \(d\).

The normalized-Gaussian description of \(w\) now gives the longitudinal vector \(\sqrt{R_0}U\) and transverse squared lengths \(R_i\) with exactly the independent angular/Dirichlet law above. The squared norm of block \(i\) of \(cv+sw\) is precisely \(Y_i\). Thus the displayed mean equals ordinary spherical translation of \(f\circ q\) at \(v\).

**2. Orthogonal eigenspaces.** Let \(\mu_\kappa\) denote normalized Dirichlet\((\kappa_i+1/2)\). Write \(\mathcal P_{\le n}\) for polynomials of total degree at most \(n\) in \(x_1,\ldots,x_d\), and \(\mathcal V_n=\mathcal P_{\le n}\ominus\mathcal P_{\le n-1}\) in \(L^2(\mu_\kappa)\), with \(\mathcal P_{\le -1}=0\). For \(f\in\mathcal V_n\), \(F=f\circ q\) is the restriction to \(S^{N-1}\) of an ambient polynomial of degree at most \(2n\) and is invariant under the compact group \(G=\prod_iO(m_i)\).

For any ambient polynomial \(H\) of degree \(<2n\), average \(H\) over \(G\). Its average is a polynomial of degree \(<2n\) invariant under every block rotation, hence a polynomial in the squared block radii of total degree at most \(n-1\). To see this directly, restrict invariant polynomial to \(z^{(i)}=t_i e_1\), use reflection in each coordinate to see only even powers of the \(t_i\), and rotate arbitrary blocks onto these axes. Restriction to sphere replaces \(q_{d+1}\) by \(1-\sum_{i=1}^d q_i\) without increasing degree. Thus by pushforward and orthogonality,
\(\int_{S^{N-1}}F(z)\overline{H(z)}\,dz=0\).
The standard orthogonal spherical harmonic decomposition of polynomial restrictions then places \(F\) in the exact spherical harmonic space of degree \(2n\).

The spherical mean at inner product \(c=\cos\theta\) acts on spherical harmonics of degree \(2n\) by the normalized Gegenbauer \(C_{2n}^{(N-2)/2}(c)/C_{2n}^{(N-2)/2}(1)\) (Funk–Hecke or harmonic addition formula). Here \((N-2)/2=K+(d-1)/2=\lambda\). The standard quadratic identity converts this to \(\eta_n(\kappa,\theta)=P_n^{(\lambda-1/2,-1/2)}(\cos2\theta)/P_n^{(\lambda-1/2,-1/2)}(1)\). For \(N=2\), the ordinary circle mean acts at degree \(2n\) by \(\cos(2n\theta)\), exactly the Jacobi ratio at \(\lambda=0\). This includes \(n=0\) multiplier 1. Consequently, for every polynomial \(f\) of degree \(M\), the claimed formula is Xu's spectral operator \(\sum_{n=0}^M\eta_n\Pi_n^\kappa f\) for the half-integer grid, including every boundary face of \(x\).

**3. Rational continuation, not a density assumption about dimensions.** Fix an arbitrary polynomial \(f\), \(x\) on the closed simplex and \(\theta\). Expand \(f(Y)\) into finitely many monomials in \(U_i\), \(\sqrt{R_0}\), and \(R_i\). For each term, the power of \(\sqrt{R_0}\) equals the total power of the angular coordinates, because every factor \(U_i\) entered in \(\sqrt{R_0}U_i\). The angular law is invariant by \(U\mapsto-U\); odd total powers integrate to zero. At even angular power, the exponent of \(R_0\) becomes a nonnegative integer. The remaining Dirichlet moments are
\[
\mathbb E R_0^{\ell_0}\prod_i R_i^{\ell_i}
=\frac{(d/2)_{\ell_0}\prod_i(\kappa_i)_{\ell_i}}
{(d/2+K)_{\ell_0+\cdots+\ell_{d+1}}}
\]
with all \(\ell_i\) nonnegative integers. This also applies by the zero-coordinate convention and \((0)_0=1\). Hence for fixed \(f,x,\theta\), the explicit mean is a rational function of the \(\kappa_i\), denominators nonzero on \([0,\infty)^{d+1}\).

Likewise all normalized \(\mu_\kappa\) monomial moments are rational, with factors \((\kappa_i+1/2)_{\ell_i}\) and denominator \((K+(d+1)/2)_{\sum\ell_i}\). The orthogonal projection \(Q_n f\) onto \(\mathcal P_{\le n}\) is calculated by solving its monomial Gram system; the Gram matrix is positive definite because the density is strictly positive in the open simplex, so its inverse entries are rational with denominators nonzero throughout this orthant. \(\Pi_n=Q_n-Q_{n-1}\) is the exact-degree projector. The normalized Jacobi multiplier has finite hypergeometric expression
\[
\eta_n(\kappa,\theta)=\sum_{j=0}^n
\frac{(-n)_j(n+\lambda)_j}{(\lambda+1/2)_j j!}(\sin^2\theta)^j,
\]
so it is rational and non-singular on the entire parameter orthant, even at \(\lambda=0\).

Subtracting the two candidate polynomial-output evaluations produces a rational function of \(\kappa\) whose numerator polynomial vanishes on the Cartesian grid \((\frac12\mathbf Z_{\ge0})^{d+1}\). A polynomial vanishing there is identically zero (fix all but one coordinate, use infinitely many roots, then induct on the number of coordinates). Equality therefore holds for every real \(\kappa_i\ge0\), every polynomial \(f\), every \(x\), every \(\theta\). This argument does not invoke invalid analytic continuation from isolated half-integers.

**4. All inputs.** The random formula gives a genuine Borel probability kernel on the compact simplex, e.g. choose the angular vector via \(U=(Z-(Z\cdot a)a)/\|Z-(Z\cdot a)a\|\) using a standard Gaussian \(Z\in\mathbf R^{d+1}\); the exceptional zero denominator has probability zero for every \(x\), because \(d\ge1\). For continuous \(f\), polynomial uniform approximation yields uniform convergence of the explicit means; for measurable \(f\), ordinary Markov kernel integration applies. For every polynomial \(f\), the identity with the spectral formula and the zero means of all positive-degree orthogonal terms show \(\int T_\theta^\kappa f\,d\mu_\kappa=\int f\,d\mu_\kappa\). Since equality of finite Borel measures on this compact simplex is determined by their polynomial moments, the kernel preserves \(\mu_\kappa\). Jensen (and positivity at \(p=1\)) then yields \(\|T_\theta^\kappa f\|_{L^p(\mu_\kappa)}\le\|f\|_{L^p(\mu_\kappa)}\) for all \(1\le p<\infty\) and supplies an a.e. well-defined operator for equivalence classes. It is the same bounded \(L^2\) operator as Xu's by dense polynomials and the exact calculated eigenvalues. The continuous representative follows from the same uniform approximation and the polynomial identity, and the extension to endpoints and boundary is built into the formula.

## Related Work and scope

Xu's original 2004 Theorem 3.6/Corollary 3.7 and the question paragraph already establish a ball formula and hence the simplex special case with only one nonzero \(\kappa_i\); explicitly credit this. In particular his proof lifts functions on the ball to a sphere of integer codimension, so the foundational spherical lift mechanism is already present; the new part is the simultaneous block-radial lift, the explicit angular/Dirichlet probability kernel, and the rational extension to every real set of multiplicities.

Dai and Xu, *Approximation Theory and Harmonic Analysis on Spheres and Balls*, Springer 2013 DOI 10.1007/978-1-4614-6660-4, pp338–339, §13.2 Def.13.2.5/Prop.13.2.6 read in the indexed book scan: gives same Jacobi spectral multiplier, ball/simplex relation and implicit convolution formula, and positivity/Lp bounds, but no explicit angular/Dirichlet kernel there. Positivity and contractivity are thus not claimed new; their proof here is for completeness. The book’s §13.1 reproducing kernel is an orthogonal projection kernel, not the spectral translation integral. Generalized translation for Dunkl transforms on \(\mathbf R^d\) (Thangavelu–Xu 2005) and Gegenbauer/Jacobi one-variable operators are different; no broad claim about them. Searches by title/arXiv/DOI, “simplex generalized translation Dirichlet spherical means”, exact formula and later author book chapters returned no exact full explicit integral. No absolute priority is claimed.

## AI Usage and Reviewers

An OpenAI Dot research agent derived the formula and proof; a separate OpenAI Dot parent independently reviewed the primary sources and complete argument. No human verification or formalization is claimed.