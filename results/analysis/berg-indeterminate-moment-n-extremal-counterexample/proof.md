# Indeterminate moment sequences without N-extremal representatives (2025)

## Original question

Christian Berg, in [*Selected gems from the mathematics of Bent Fuglede – a centenary tribute*](https://doi.org/10.1007/s10476-025-00124-2), Analysis Mathematica 51 (2025), 1117–1154, [Section 1.3, p. 1123](https://link.springer.com/content/pdf/10.1007/s10476-025-00124-2.pdf#page=7), asks whether every indeterminate moment sequence in dimension n>1 admits a positive representative whose \(L^2\) space has dense polynomials, giving “analogues of the N-extremal solutions.”

For a moment sequence s, write \(V_s\) for the set of its positive Borel representing measures on \(\mathbb R^n\). An indeterminate sequence has more than one such measure.

**Theorem.** For every \(n\ge3\), there exists a strictly positive definite indeterminate moment sequence s such that for every \(\rho\in V_s\),
\[
\overline{\mathbb C[x_1,\ldots,x_n]}^{\,L^2(\rho)}\ne L^2(\rho).
\]
One fixed nonzero orthogonal witness depending only on the first \(n-1\) coordinates works for every representative.

All representing measures are finite positive Borel measures with all absolute mixed moments finite. Strict positive definiteness means \(s(|P|^2)>0\) for every nonzero polynomial P. This answers the universal existence question negatively, without settling the separate fixed-dimensional case n=2.

## A determinate marginal with a density defect

Put \(d=n-1\). Berg–Thill, [*Rotation invariant moment problems*](https://doi.org/10.1007/BF02392450), Acta Mathematica 167 (1991), [Theorem 4.4, p. 222](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6462-11511_2006_Article_BF02392450.pdf#page=16), construct for every d>1 a rotation-invariant determinate measure μ on \(\mathbb R^d\) for which complex polynomials are not dense in \(L^2(\mu)\). The measures in their theorem have the form
\[
\mu=\sum_{j=1}^\infty a_j\omega_{r_j},\qquad a_j>0,\quad r_j\to\infty,
\]
where \(\omega_r\) is the uniform probability measure on the sphere of radius r. Normalize μ to a probability. By Hilbert-space orthogonal projection choose a nonzero real \(h\in L^2(\mu)\) orthogonal to all real polynomials (take a nonzero real or imaginary part of a complex witness). Fix a measurable representative.

The measure μ is strictly positive definite. A polynomial P vanishing μ-almost everywhere must by continuity and the full support of each sphere vanish on all those spheres. For every unit vector u, the univariate polynomial \(P(tu)\) vanishes at infinitely many distinct radii \(r_j\), so is identically zero. Thus P vanishes throughout \(\mathbb R^d\).

## An indeterminate scalar factor

Let ν be the law of \(Y=e^Z\) with Z standard normal. The distinct positive measure
\[
d\nu'(y)=\bigl(1+\tfrac12\sin(2\pi\log y)\bigr)d\nu(y),\qquad y>0,
\]
has identical nonnegative integer moments, since
\[
\mathbb E[e^{kZ}\sin(2\pi Z)]
=\operatorname{Im}\exp((k+2\pi i)^2/2)
=e^{k^2/2-2\pi^2}\sin(2\pi k)=0
\]
for every integer \(k\ge0\). In particular ν' is a probability; both measures have all absolute moments, and ν has strictly positive density on \((0,\infty)\).

Define \(s_{\alpha,k}=\mu_\alpha\nu_k\), where \(\mu_\alpha=\int x^\alpha\,d\mu\) and \(\nu_k=\int y^k\,d\nu\). Both distinct products \(\mu\otimes\nu\) and \(\mu\otimes\nu'\) represent s. Thus s is indeterminate. It is also strictly positive definite: a polynomial \(P(x,y)\) vanishing \((\mu\otimes\nu)\)-almost everywhere has all coefficients as a polynomial in y vanishing μ-almost everywhere by Fubini and the positive scalar density. Strict positive definiteness of μ makes every polynomial coefficient zero.

## Weighted marginals

Let \(\rho\in V_s\) be arbitrary, possibly not a product. For the projection \(\pi(x,y)=x\), moments with k=0 and determinacy give \(\pi_*\rho=\mu\).

For every real polynomial q in y let \(M_q\) be the finite positive measure defined by
\[
M_q(A)=\int_{\pi^{-1}(A)}q(y)^2\,d\rho(x,y).
\]
Its moments satisfy
\[
\int x^\alpha\,dM_q=\int x^\alpha q(y)^2\,d\rho
=c_q\mu_\alpha,\qquad c_q=\int q(y)^2\,d\nu\ge0.
\]
All are absolutely finite. If \(c_q>0\), determinacy of μ applies to \(M_q/c_q\); if \(c_q=0\), positivity and zero mass imply \(M_q=0\). In either case \(M_q=c_q\mu\).

For each \(k\ge0\), let
\[
N_k(A)=\int_{\pi^{-1}(A)}y^k\,d\rho.
\]
This finite signed measure is the difference of the two positive weighted measures \(M_{y^k+1}\) and \(M_{y^k-1}\), divided by four. Indeed \((y^k+1)^2-(y^k-1)^2=4y^k\). Hence \(N_k=\nu_k\mu\). The proof therefore uses determinacy only of positive measures. Moment factorization is not assumed to imply independence.

## A persistent orthogonal witness

Set \(H(x,y)=h(x)\). Its squared \(L^2(\rho)\) norm equals \(\int |h|^2\,d\mu>0\). For any monomial \(x^\alpha y^k\),
\[
\int H(x,y)x^\alpha y^k\,d\rho
=\int h(x)x^\alpha\,dN_k
=\nu_k\int h(x)x^\alpha\,d\mu=0.
\]
Cauchy–Schwarz ensures absolute integrability of the first integrand, because H and every monomial belong to \(L^2(\rho)\); thus the signed pushforward identity applies. We obtain a nonzero orthogonal element for the entire complex polynomial subspace in \(L^2(\rho)\). For every real polynomial \(q\), put \(H_q(x,y)=h(x)q(y)\). From \(M_q=c_q\mu\) we obtain \(\|H_q\|^2_{L^2(\rho)}=c_q\|h\|^2_{L^2(\mu)}\), where \(c_q=\int q^2\,d\nu\). Expanding \(q\) and applying \(N_k=\nu_k\mu\) shows that \(H_q\) is orthogonal to all monomials. Integrability follows from Cauchy–Schwarz. Every nonzero \(q\) has \(c_q>0\), so these witnesses span an infinite-dimensional subspace for every representative. The theorem follows.

## Related Work and scope

Berg's [1987 survey, Remark 2, p. 117](https://www.researchgate.net/profile/Christian-Berg-13/publication/268497310_The_multidimensional_moment_problem_and_semigroups/links/5be95430a6fdcc3a8dd039de/The-multidimensional-moment-problem-and-semigroups.pdf#page=8) raised the broader question via commuting self-adjoint extensions on the polynomial Hilbert space. The determinate case was already answered negatively by Berg–Thill (1991). The present statement concerns the specifically indeterminate class in the 2025 question. [Petersen (1982), Theorem 4](https://journals.msp.org/mscand/article/download/1660/1659) relates polynomial density for an actual product of scalar factors to density for its factors. The present argument treats every representative of the product moment sequence, whether or not the representative is a product measure. It uses the classical 1991 existence theorem and the familiar lognormal moment perturbation; the additional argument establishes persistence across every representing measure of the combined sequence. It works with any additional moment sequence, not only the scalar lognormal factor. This is an \(L^2\)-density result, not a claim about ordinary extreme points of \(V_s\), which concern \(L^1\)-density.

## AI Usage

The construction, proof, and source investigation were carried out by OpenAI Dot.

## AI Reviewers

A separate OpenAI Dot researcher independently checked the mathematics, primary-source scope, and final priority search. No human review or formal verification is claimed.

[References](refs.bib)
