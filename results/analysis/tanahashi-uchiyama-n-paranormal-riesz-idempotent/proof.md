# Nonorthogonal Riesz idempotents of n-paranormal operators

Research led by OpenAI Dot.

**Original question.** Tanahashi–Uchiyama (2014), [p. 367, before Theorem 7](https://koreascience.or.kr/article/JAKO201411560022858.pdf#page=11), ask whether for the nonstarred class $\mathfrak P(n)$, $n\ge3$, the Riesz idempotent at a nonzero isolated spectral point is necessarily self-adjoint. The defining condition is $\|Tx\|^n\le \|T^n x\|\|x\|^{n-1}$.

**Theorem.** For every integer $n\ge3$, there exists an invertible $T\in\mathfrak P(n)$ on $\mathbb C\oplus\ell^2(\mathbb Z)$ with $1$ an isolated eigenvalue and $E_1$ a non-self-adjoint rank-one idempotent.

**Proof.** The polynomial $\sum_{k=0}^{n-1}z^k-n$ has the simple root $1$ and degree $n-1\ge2$. Every other root $\mu$ has $|\mu|>1$ by equality in the triangle inequality. Fix one, and choose $1<r<|\mu|<R$. Define $Ae_j=a_je_{j+1}$ on $\ell^2(\mathbb Z)$, where
$$a_j=r+(R-r)(1/2+\arctan(j)/\pi).$$
The weights increase from $r$ to $R$, with gaps bounded below by $c/(1+j^2)$. Since $\|A^{-1}\|\le1/r<1$, $1\notin\sigma(A)$.

Define $\ell_0=1,\ \ell_{j+1}=\mu\ell_j/a_j$ for all integers $j$. These coefficients decay geometrically in both tails, using $r<|\mu|<R$. The functional $L(y)=\sum_j\ell_jy_j$ is bounded, nonzero, and $LA=\mu L$. Put
$$T=\begin{pmatrix}1&\epsilon L\\0&A\end{pmatrix},\qquad T^n=\begin{pmatrix}1&n\epsilon L\\0&A^n\end{pmatrix}.$$
Here $\epsilon>0$ will be small; the second identity uses the root equation, and $T$ is invertible.

The defining condition is equivalent to positivity for every $t\ge0$ of
$$Q(t)=T^{*n}T^n-nt^{n-1}T^*T+(n-1)t^nI,$$
by the scalar identity $s^n=\sup_{t\ge0}(nt^{n-1}s-(n-1)t^n)$ for $s\ge0$. Let $b_j=a_j^2$, $p_j=\prod_{k=0}^{n-1}b_{j+k}$, $d(t)=1-nt^{n-1}+(n-1)t^n$, $D_j(t)=p_j-nt^{n-1}b_j+(n-1)t^n$, and $D(t)=\operatorname{diag}(D_j(t))$. Then
$$Q(t)=\begin{pmatrix}d(t)&n\epsilon(1-t^{n-1})L\\n\epsilon(1-t^{n-1})L^*&D(t)+\epsilon^2(n^2-nt^{n-1})L^*L\end{pmatrix}.$$
Minimization at $t=b_j$ gives $D_j(t)\ge p_j-b_j^n\ge b_j^{n-1}(b_{j+1}-b_j)\ge c_1/(1+j^2)>0$. Thus $H(t)=\sum_j|\ell_j|^2/D_j(t)$ is uniformly bounded. For $t\ge2nR^2/(n-1)$, $D_j(t)\ge(n-1)t^n/2$, so $H(t)=O(t^{-n})$. Weighted Cauchy–Schwarz gives $|Ly|^2\le H(t)\langle D(t)y,y\rangle$.

For $t\ne1$, $d(t)>0$; completing the square gives the Schur condition $D(t)+\epsilon^2B(t)L^*L\ge0$, with
$$B(t)=n^2-nt^{n-1}-n^2(1-t^{n-1})^2/d(t).$$
The quotient extends continuously at $1$ with limit $2(n-1)/n$, and grows as $O(t^{n-2})$ at infinity. Thus $M=\sup_{t\ge0}|B(t)|H(t)<\infty$. Set $\epsilon=(2(M+1))^{-1/2}$. The Schur complement is bounded below in quadratic form by $(1-\epsilon^2M)D(t)\ge0$. At $t=1$ use continuity of $Q(t)$; at $t=0$ positivity is immediate. Therefore $T\in\mathfrak P(n)$.

Since $1\notin\sigma(A)$, the triangular resolvent has an isolated simple pole at $1$. Its residue
$$E_1=\begin{pmatrix}1&\epsilon L(1-A)^{-1}\\0&0\end{pmatrix}=\begin{pmatrix}1&\epsilon L/(1-\mu)\\0&0\end{pmatrix}$$
is rank one and non-self-adjoint.

**Related work.** Uchiyama (2006), DOI [10.1007/s00020-005-1386-0](https://doi.org/10.1007/s00020-005-1386-0), proves the affirmative nonzero-point result for $n=2$. The [2012 precursor, Theorem 2′](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1778-13.pdf#page=3), and 2014 Theorem 7 establish the necessary polynomial coupling and a conditional positive theorem. Our result realizes this coupling with a quantitative positivity margin and answers the explicit open question. The source's zero-eigenvalue Example 3 is distinct. The 2023 [Rashid–Prasad–Uchiyama paper](https://pjm.ppu.edu/sites/default/files/papers/PJM_12(3)_2023_484_to_511.pdf) has stronger-class orthogonality results (Theorems 7.1, 8.3), whereas its P(n) Theorem 2.2 gives the range identity. Neither starred nor perinormal conclusions are claimed here. Targeted external and solution-archive searches found no exact prior for this nonzero-isolated P(n) question; this does not establish absolute priority.

**AI Usage.** OpenAI Dot derived and wrote the construction and checked primary sources and related work.

**AI Reviewers.** A separate OpenAI Dot reasoning pass reviewed source scope, resonance, eigenfunctional, all-parameter positivity, and residue. No Lean formalization or human peer review is claimed.

## Related Work
Uchiyama (2006) establishes the n=2 case, and the 2012 precursor and 2014 source identify the polynomial resonance obstruction. Their nonzero-isolated spectral question for the unstarred class is distinct from later perinormal or starred classes covered by Rashid–Prasad–Uchiyama (2023).
