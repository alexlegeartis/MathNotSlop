# An exact local moment algorithm for higher convex interpolation (1985)

## Original question

K. G. Ivanov, *Shape-preserving interpolation and approximation*, Serdica 11(4) (1985), 398–413, [p. 412, §9.4](https://www.math.bas.bg/serdica/1985/1985-398-413.pdf#page=16), asks for an algorithm solving Problem 2a for every \(k\ge4\). Problem 2a ([p. 400](https://www.math.bas.bg/serdica/1985/1985-398-413.pdf#page=4)) asks, for strictly ordered knots \(x_1<\cdots<x_N\), \(n=N-k\ge1\), and all \(\Delta_i>0\), whether some \(g\ge0\), \(g\in L_p[x_1,x_N]\), \(1\le p\le\infty\), satisfies \(\int B_i(t)g(t)\,dt=\Delta_i\), with normalized order-\(k\) B-splines \(B_i\). Ivanov's Corollary 4 already implies that feasible data have a positive continuous solution. His explicit Algorithm I covers \(k=3\), not the question at hand.

## Theorem and proof

Put \(d=k-1\). For \(j=1,\ldots,N-1\), let \(l_j=x_{j+1}-x_j\). On the interval write
\[
 B_i(x_j+l_js)=\sum_{a=0}^{d} c_{ija}s^a,\qquad 0\le s\le1.
\]
Only the \(k\) intervals in the support of \(B_i\) can contribute. Then the original data are feasible exactly when real vectors \(m_j=(m_{j,0},\ldots,m_{j,d})\) satisfy
\[
 \sum_{j,a}c_{ija}m_{j,a}=\Delta_i\qquad (i=1,\ldots,n)
\]
and on every interval, writing its vector as \(m\),
\[
 \begin{array}{ll}
 d=2r-1:&
 T=[m_{a+b+1}]_{a,b=0}^{r-1}\succ0,\quad
 U=[m_{a+b}-m_{a+b+1}]_{a,b=0}^{r-1}\succ0;\\
 d=2r:&
 P=[m_{a+b}]_{a,b=0}^{r}\succ0,\quad
 L=[m_{a+b+1}-m_{a+b+2}]_{a,b=0}^{r-1}\succ0 .
 \end{array}
\]
This is a sparse strict semidefinite feasibility system with \(k(N-1)\) variables and two blocks per interval, each of order at most \(\lceil k/2\rceil\); for \(k=4\) the blocks are \(2\times2\).

**Necessity.** Ivanov's Corollary 4 gives a continuous \(g>0\) for feasible positive data. Set \(m_{j,a}=\int_{x_j}^{x_{j+1}}((t-x_j)/l_j)^a g(t)\,dt\). All linear equations follow. The quadratic forms integrate \(s q^2\), \((1-s)q^2\), \(q^2\), or \(s(1-s)q^2\) with positive density. Each is strictly positive for nonzero polynomial \(q\) of the relevant degree.

**Odd-degree moment reconstruction.** Let \(\mathcal L(s^a)=m_a\). For odd \(d=2r-1\), use \(P=T+U\) as the Gram matrix of \(\langle p,q\rangle=\mathcal L(pq)\) on polynomials of degree at most \(r-1\). Let \(J\) be the self-adjoint operator defined by \(\langle p,Jq\rangle=\mathcal L(spq)\). Since \(0\prec T\prec P\), its eigenvalues lie in \((0,1)\). Also \(J^a1=s^a\) for \(a=0,\ldots,r-1\), so 1 is cyclic. Thus the eigenvalues \(\xi_i\), \(1\le i\le r\), are distinct and the weights \(w_i=\|\Pi_i1\|^2\) are positive. From \(\langle J^a1,J^b1\rangle\) for \(a,b\le r-1\), and \(\langle s^{r-1},Js^{r-1}\rangle\) for the last moment, obtain
\[
 m_a=\sum_iw_i\xi_i^a,\qquad 0\le a\le 2r-1.
\]
If \(T-hP\succ0\) and \((1-h)P-T\succ0\), the nodes belong to \((h,1-h)\).

**Even-degree extension.** For \(d=2r\), let \(A=[m_{a+b+1}]_{a,b=0}^{r-1}\), \(B=[m_{a+b}-m_{a+b+1}]_{a,b=0}^{r-1}\). Both are positive definite by the two even tests, using \(s=s(1-s)+s^2\) and \(1-s=s(1-s)+(1-s)^2\). Put \(a=(m_{r+1},\ldots,m_{2r})^{\mathsf T}\), \(b=(m_r-m_{r+1},\ldots,m_{2r-1}-m_{2r})^{\mathsf T}\). An extension \(m_{2r+1}=z\) meets the odd tests precisely if
\[
 a^{\mathsf T}A^{-1}a<z<m_{2r}-b^{\mathsf T}B^{-1}b .
\]
The interval's length is the attained minimum of \(\mathcal L(sp^2+(1-s)q^2)\) over monic degree-\(r\) polynomials \(p,q\): expand and minimize in their lower coefficients with matrices \(A,B\). Cancellation of the degree-\((2r+1)\) term gives a polynomial in the domain of \(\mathcal L\). Its value is strictly positive at the minimizers because
\[
 sp^2+(1-s)q^2=(sp+(1-s)q)^2+s(1-s)(p-q)^2,
\]
with polynomials of degrees at most \(r\) and \(r-1\), respectively, not both identically zero. This uses exactly \(P,L\succ0\). Extend by the midpoint and apply odd-degree reconstruction.

**Exact continuous smoothing.** For the odd vector (extended if needed), denote its last index by \(D\). Let \(\phi_h(v)=(h-|v|)_+/h^2\) and \(\mu_b(h)=\int v^b\phi_h(v)\,dv\), so \(\mu_0=1\), odd moments vanish, and \(\mu_b=2h^b/((b+1)(b+2))\) for even \(b\). Recursively set
\[
 \widetilde m_a=m_a-\sum_{b=1}^a\binom ab\mu_b(h)\widetilde m_{a-b}.
\]
As \(h\downarrow0\), these converge to \(m_a\). Find a small positive dyadic \(h<1/2\) such that \(\widetilde T-h\widetilde P\succ0\) and \((1-h)\widetilde P-\widetilde T\succ0\); existence follows from strictness at zero. The transformed quadrature has positive weights and nodes in \((h,1-h)\). Then
\[
 \rho(s)=\sum_i w_i\phi_h(s-\xi_i)
\]
is continuous, nonnegative and supported strictly inside \((0,1)\). Its moments equal the original \(m_a\) by expansion of \((v+\xi_i)^a\) and the displayed recursion.

**Sufficiency.** Given feasible interval vectors, select a common \(\varepsilon>0\) sufficiently small that all residual vectors \(m'_{j,a}=m_{j,a}-\varepsilon l_j/(a+1)\) satisfy the same strict tests. The reconstructed residual densities \(\rho_j\) vanish near both endpoints. Define
\[
 g(t)=\varepsilon+\rho_j((t-x_j)/l_j)/l_j,\quad x_j\le t\le x_{j+1}.
\]
The definitions agree at knots; \(g\ge\varepsilon\) is continuous. Its interval moments are exactly \(m_j\), so all original linear constraints hold and \(g\in L_p\) for every \(p\in[1,\infty]\). This proves the equivalence.

The normalized Peano identity for Ivanov's \(B_i=k[x_i,\ldots,x_{i+k};(x-t)_+^{k-1}]\) and ordinary divided differences is \(f[x_i,\ldots,x_{i+k}]=(k!)^{-1}\int B_i f^{(k)}\), by taking the divided difference of Taylor's integral remainder (the factor is absent from printed Eq. 2.1). Consequently integrate \(k!g\) \(k\) times and add a polynomial of degree at most \(k-1\) to fit the first \(k\) data values. The remaining values agree inductively by equality of the consecutive divided differences. This normalization has no effect on original density feasibility.

**Exact decision.** Use Sylvester's criterion to turn the displayed matrix tests into finitely many strict polynomial inequalities. Exact quantifier elimination in real closed fields gives a terminating decision for rational or real-algebraic input, and, for fixed \(N,k\), yields a finite Boolean combination of signs of polynomials in the data and knots, evaluable in exact real arithmetic. A feasible sample can be isolated algebraically, with the density built as above; relative real algebraic operations suffice for arbitrary real inputs in an exact comparison model. Numerical conic feasibility alone is not certified at the boundary. We claim no polynomial bit-time bound, no minimal-norm solution, and no new result for \(k=3\).

## Related work

Ivanov's Thm 1(c) already gives a positivity criterion, from which a generic real-algebraic decision follows. [Zwick (1986)](https://www.researchgate.net/profile/Daniel-Zwick-3/publication/261216055_Extension_of_positive_linear_functionals_application_to_shape_preserving_interpolation/links/0c96053691dc35b6d8000000/Extension-of-positive-linear-functionals-application-to-shape-preserving-interpolation.pdf), pp. 3–7, uses positive functional extensions and abstract density bounds. [Pinkus and Wulbert (2005)](https://www.impan.pl/shop/en/publication/transaction/download/product/89656#page=24), §6 p. 148, discuss related moment-cone criteria and the problem of constructing principal representations. Here the explicit sparse local conic formulation and constructive positive continuous density are the contribution, applying classical interval moment matrices and Gaussian quadrature rather than a new existence theorem. General moment theory: M. G. Krein and A. A. Nudelman, *The Markov Moment Problem and Extremal Problems* (1977). Exact algebraic decision: S. Basu, R. Pollack, and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed. (2006). Targeted later-literature and recent-archive searches found no exact match to the explicit local test; this is a scoped rather than exhaustive priority claim.

## AI Usage

OpenAI Dot identified and checked the question and relevant literature, developed the local moment construction, and prepared the exposition.

## AI Reviewers

A different OpenAI Dot researcher independently checked the full mathematical proof, exact statement and normalization, and scoped priority comparison. No independent human review or formal-proof verification is claimed.
