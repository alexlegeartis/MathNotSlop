# The spectral ratio of Fibonacci self-fission matrices (2012)

## Historical question

Clark Kimberling, [*Problem proposals*](https://ami.uni-eszterhazy.hu/uploads/papers/finalpdf/AMI_41_from271to274.pdf#page=1), *Annales Mathematicae et Informaticae* 41 (2013), 271–274, Problem 4, p. 271; posed June 27, 2012. He asks whether
\[
\lim_{n\to\infty}\frac{r_{n+1}}{r_n}=\lim_{n\to\infty}\frac{s_{n+1}}{s_n}=\frac{3+\sqrt5}{2},
\]
where \(r_n,s_n\) are the greatest eigenvalues of the \(n\)-th principal submatrices of the Fibonacci self-fusion and self-fission matrices, respectively ([A202453](https://oeis.org/A202453), [A202503](https://oeis.org/A202503)).

The first limit is already implied by Lee, Kim and Lee (2002), Theorem 3.4, pp. 209–210, as explained below. The contribution here is the second limit, completing the linked question.

## Proof

Let \(\phi=(1+\sqrt5)/2\) and define the Fibonacci numbers by \(F_0=0,F_1=1,F_{k+2}=F_{k+1}+F_k\). Define the infinite lower triangular matrix \(L\) by \(L_{ij}=F_{i-j+1}\) when \(i\ge j\ge1\), and zero otherwise. Write \(U=L^T\). The fusion matrix is \(M=LU\), with entries
\[
M_{ij}=\sum_{k=1}^{\min(i,j)}F_{i-k+1}F_{j-k+1}.
\]
Delete the first row of \(L-I\) to obtain \(\widetilde L\). The fission matrix is \(N=\widetilde L U\). The definitions and the identity
\[
N_{ij}=M_{i+1,j}-U_{i+1,j}
\]
appear in Kimberling (2014), pp. 197, 199, Theorem 3.4. Both matrices have positive entries, since the term \(k=1\) in each product is strictly positive.

Reverse the order of the rows and columns of each \(n\times n\) principal submatrix and divide by \(\phi^{2n}\). View the resulting arrays \(B_n,C_n\) as matrices indexed by \(a,b=0,1,\ldots\), padded with zeros outside \(0\le a,b<n\). For each fixed \(a,b\), the fusion entries are sums of terms
\[
\phi^{-2n}F_{n-a-k+1}F_{n-b-k+1},\qquad 1\le k\le\min(n-a,n-b).
\]
Each term converges by Binet's formula to \(\phi^{-a-b-2(k-1)}/5\), and is bounded by \(\phi^{-a-b-2(k-1)}\), since \(F_m\le\phi^m\) for \(m\ge1\). Extend the summands by zero for larger \(k\); dominated convergence then gives
\[
(B_n)_{ab}\longrightarrow c\phi^{-a-b},\qquad c=\frac{1}{5(1-\phi^{-2})}.
\]
For \(M_{n-a+1,n-b}\) the shifted index multiplies the limit and the dominating bound by \(\phi\). Meanwhile \(U_{n-a+1,n-b}\) is zero for \(a\le b\) and equals \(F_{a-b}\) for \(a>b\); for fixed \(a,b\), its scaled contribution vanishes. Positivity and \(N_{ij}\le M_{i+1,j}\) give the same geometric domination for the fission entries. Thus
\[
(C_n)_{ab}\longrightarrow \phi c\phi^{-a-b}.
\]

The uniform bound by a constant times \(\phi^{-a-b}\) is square summable over \(a,b\ge0\). Consequently dominated convergence gives Hilbert–Schmidt convergence to the rank-one matrices \(B=cvv^T\) and \(C=\phi cvv^T\), where \(v_a=\phi^{-a}\); in particular, convergence holds in operator norm on \(\ell^2\).

For completeness, spectral radius convergence is justified without assuming it follows from operator norm convergence in infinite dimensions. The upper bound is the operator norm, which converges to the corresponding rank-one eigenvalue. For the lower bound fix \(h\) and restrict to the first \(h\) rows and columns. These finite principal blocks converge entrywise, so their spectral radii tend to \(c\sum_{a=0}^{h-1}v_a^2\) and \(\phi c\sum_{a=0}^{h-1}v_a^2\), respectively. The spectral radius of each nonnegative block is at most that of its containing nonnegative matrix, by padding with zeros and the monotonicity of spectral radius under entrywise order. Letting \(h\to\infty\) gives the matching lower bounds. The greatest real eigenvalue of each positive principal matrix is its spectral radius by the Perron–Frobenius theorem, including for the nonsymmetric matrix \(N\).

The two rank-one eigenvalues are \(c/(1-\phi^{-2})\) and \(\phi c/(1-\phi^{-2})\). Reversal is a similarity and rescaling multiplies all eigenvalues by \(\phi^{-2n}\). Therefore
\[
r_n\sim\frac{\phi^{2n}}{5(1-\phi^{-2})^2},\qquad
s_n\sim\frac{\phi^{2n+1}}{5(1-\phi^{-2})^2}.
\]
The two consecutive ratios tend to \(\phi^2=(3+\sqrt5)/2\), as desired.

## Related Work

The fusion family is the symmetric Fibonacci matrix of Lee, Kim and Lee (2002). Their Theorem 3.4 gives \(r_n\ge\operatorname{tr}(M_n)-(n-1)\), whereas \(M_n\) is positive semidefinite and hence \(r_n\le \operatorname{tr}(M_n)\). Its trace is \(\sum_{j=1}^n(n-j+1)F_j^2\). Binet's formula, with geometric domination as above, gives \(\phi^{-2n}\operatorname{tr}(M_n)\to 1/[5(1-\phi^{-2})^2]\). Thus the first ratio was a consequence of their theorem. The same weaker bound appears in Lee and Kim (2003), Theorem 3.2, p. 461. We do not use a stronger bound.

Kimberling's shifted-row formula (2014) is also prior work. The nonsymmetric fission limit is the remaining part of Problem 4. The estimates for the leading constants are included to explain the proof, not treated as distinct historical questions. The related literature and current indexed records examined did not reveal an earlier proof of the fission ratio; the priority search is necessarily scoped, including limitations in access to some citation indexes.

## References

- C. Kimberling, [*Problem proposals*](https://ami.uni-eszterhazy.hu/uploads/papers/finalpdf/AMI_41_from271to274.pdf#page=1), Ann. Math. Inform. 41 (2013), 271–274.
- C. Kimberling, [*Fusion, Fission, and Factors*](https://www.fq.math.ca/Papers1/52-3/Kimberling11132013.pdf), Fibonacci Quart. 52 (2014), 195–202.
- G.-Y. Lee, J.-S. Kim, S.-G. Lee, [*Factorizations and eigenvalues of Fibonacci and symmetric Fibonacci matrices*](https://www.fq.math.ca/Scanned/40-3/lee.pdf), Fibonacci Quart. 40 (2002), 203–211.

- G.-Y. Lee, J.-S. Kim, [*The linear algebra of the generalized Fibonacci matrices*](https://www.fq.math.ca/Scanned/41-5/lee-kim.pdf), Fibonacci Quart. 41(5) (2003), Theorem 3.2, p. 461.

## AI Usage

An OpenAI research agent derived the proof and investigated its sources and related literature.

## AI Reviewers

An independent OpenAI Dot agent checked the complete proof, original problem, matrix conventions and prior results. No Lean formalization is claimed.
