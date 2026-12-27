# Analytic Hilbert spaces with arbitrary cyclic multiplicity (2005)

[Original question (2005)](https://ems.press/content/serial-article-files/46010?nt=1#page=44). Aleman’s Problem 5, August 2005 Oberwolfach Report 36/2005, printed p.2086. Answers exactly the request for a Hilbert space not finitely generated under polynomial multiples, with the stipulated spectrum, continuous compact-open inclusion, and local codimension one. The finite multiplicities are a companion to that one question. No contractivity assertion or claim about the particular unpublished Sundberg or Aleman–Sundberg weighted-Bergman examples.

For every finite positive cyclic multiplicity or countably infinite multiplicity, there is a Hilbert space of analytic functions on the unit disc whose bounded coordinate multiplier has spectrum the closed disc and interior range codimension one. In the infinite case the space has no finite polynomial generating set. The multiplier can have norm arbitrarily close to one and is a trace-class perturbation of a unilateral shift direct-summed with an identity operator.

The original question follows earlier examples of Banach spaces with infinite cyclic multiplicity due to Atzmon (see atzmon). Aleman also describes unpublished Hilbert-space examples with noncyclic multiplication for which finite generation was unknown. The following explicit construction answers the general Hilbert-space question.

### Theorem
For each $m\in\mathbb N\cup\{\infty\}$ and $\varepsilon>0$, there exists a separable Hilbert space $H_m$ of analytic functions on $\mathbb D$, continuously included in the compact-open space, containing $H^2(\mathbb D)$ as a closed Hilbert subspace, such that
$$
 \|M_z\|\le1+\varepsilon,\qquad
 \sigma(M_z)=\overline{\mathbb D},\qquad
 \operatorname{codim}(M_z-\lambda)H_m=1\quad(\lambda\in\mathbb D).
$$
Each of these interior ranges is closed. The cyclic multiplicity of $M_z$ is exactly $m$ for finite $m$, and is countably infinite for $m=\infty$. Moreover, $M_z$ is unitarily equivalent to a trace-class perturbation of $S\oplus I$ on $H^2\oplus\ell^2_m$, where $S$ is the unilateral shift.

### A space of boundary singularities
Let $J=\{1,\ldots,m\}$ if $m$ is finite, and $J=\mathbb N$ otherwise. Choose a strictly decreasing sequence
$$
 \tfrac12<\beta_j<1,\qquad j\in J,
$$
for example $\beta_j=1/2+1/[2(j+1)]$. Use the analytic logarithm of $1-z$ equal to zero at $z=0$, and put $f_j(z)=\kappa 2^{-j}(1-z)^{-\beta_j}$ for a fixed $\kappa>0$ to be chosen. Define
$$
 U(h,a)=h+\sum_{j\in J}a_j f_j,\qquad
 (h,a)\in H^2(\mathbb D)\oplus\ell^2(J).
$$
For $|z|\le r<1$ we have $|(1-z)^{-\beta_j}|\le(1-r)^{-1}$. Cauchy--Schwarz gives locally uniform convergence of the series, and the Hardy evaluation bound
$$
 |h(z)|\le \|h\|_{H^2}(1-|z|^2)^{-1/2}
$$
shows that $U$ is continuous into the compact-open space.

We claim that $U$ is one-to-one. If $a\ne0$, let $j_0$ be its least nonzero index. Multiplying $U(h,a)(t)$ by $(1-t)^{\beta_{j_0}}$ for $0<t<1$, the Hardy contribution tends to zero as $t\uparrow1$ because $\beta_{j_0}>1/2$. When the tail is nonempty, its absolute value is bounded by
$$
 \kappa(1-t)^{\beta_{j_0}-\beta_{j_0+1}}
       \sum_{j>j_0}2^{-j}|a_j|\longrightarrow0.
$$
The remaining summand is $\kappa 2^{-j_0}a_{j_0}\ne0$. Thus $U(h,a)$ cannot vanish identically if $a\ne0$, and if $a=0$, injectivity is immediate. Set $H_m=\operatorname{ran}U$ with the transported direct-sum norm, making $U$ a unitary map. Completeness and continuous inclusion among holomorphic functions follow, and $H^2=U(H^2,0)$ is a closed subspace.

### The multiplication operator
Each function
$$
 (z-1)f_j(z)=-\kappa2^{-j}(1-z)^{1-\beta_j}
$$
belongs to $H^\infty$ with norm at most $2\kappa2^{-j}$. Hence the operator
$$
 B:\ell^2(J)\longrightarrow H^2,\qquad Ba=\sum_{j\in J}a_j(z-1)f_j
$$
is bounded with $\|B\|\le2\kappa(\sum_{j\in J}2^{-2j})^{1/2}$. Its column operators are rank one, with summable trace norms, so $B$ is trace class. Choosing $\kappa$ small enough gives $\|B\|\le\varepsilon$. The definition of $U$ gives
$$
 T=U^{-1}M_z U=
 \begin{pmatrix}S&B\\0&I\end{pmatrix}
 \quad\text{on }H^2\oplus\ell^2(J).
$$
Therefore $M_z$ is bounded with the asserted norm and trace-class perturbation properties.

For $\lambda\notin\overline{\mathbb D}$, both diagonal blocks of $T-\lambda I$ are invertible, so the block triangular matrix is invertible. For $\lambda\in\mathbb D$, multiplication on the left by
$$
 \begin{pmatrix}I&-B/(1-\lambda)\\0&I\end{pmatrix}
$$
gives the block diagonal operator $\operatorname{diag}(S-\lambda I,(1-\lambda)I)$. On $H^2$, multiplication by $z-\lambda$ is the product of the isometric Blaschke multiplier $(z-\lambda)/(1-\bar\lambda z)$ and the bounded invertible multiplier $1-\bar\lambda z$. Its range consists of the functions vanishing at $\lambda$, a closed hyperplane. This proves that $T-\lambda I$ has closed range of codimension one. In particular every $\lambda\in\mathbb D$ belongs to the spectrum. Since the spectrum is closed and excludes the complement of the closed disc, it equals $\overline{\mathbb D}$.

### Exact multiplicity
The closed invariant subspace $H^2$ has quotient $H_m/H^2\simeq\ell^2(J)$, on which the induced multiplication operator is the identity. If $q$ vectors generated $H_m$ under polynomial multiples, their quotient images would have to span a dense subspace there: each polynomial acts on this quotient by the scalar $p(1)$. For finite $q$, their span is closed, so $q\ge m$ if $m$ is finite and finite generation is impossible if $m=\infty$.

Conversely, let $L$ be the closed span in $H_m$ of all polynomial multiples of the $f_j$. It contains $(1-z)f_1$, a nonzero constant multiple of $g(z)=(1-z)^\alpha$ with $\alpha=1-\beta_1\in(0,1/2)$. This function is cyclic in $H^2$: for $1/2\le s<1$, the function $h_s(z)=(1-sz)^{-\alpha}$ is holomorphic near the closed disc, and uniform polynomial approximation to $h_s$ there puts $g h_s$ in the closed span of polynomial multiples of $g$ in $H^2$. On the unit circle,
$$
 |1-sz|^2=(1-s)^2+s|1-z|^2,\qquad
 |g(z)h_s(z)|\le s^{-\alpha/2}\le2^{\alpha/2}.
$$
As $s\uparrow1$, $g h_s$ tends pointwise to $1$ except at $z=1$. Dominated convergence gives $g h_s\to1$ in $H^2$. The closed invariant span therefore contains $1$, then all polynomials and all of $H^2$. The norm of $H_m$ agrees with the Hardy norm on $H^2$, so $H^2\subset L$. Since $L$ also contains every $f_j$, truncation in $\ell^2(J)$ shows that $L=H_m$. The family $(f_j)_{j\in J}$ is consequently a generating family of the prescribed cardinality. The theorem follows.

### Related work and scope
The Banach-space antecedent in (see atzmon) concerns invariant subspaces of the unilateral shift on $\ell^1$, corresponding to ideals in the Wiener algebra. The Hilbert examples mentioned in (see owr, p.~2086) use a different construction from weighted Bergman spaces and were not known there to require infinitely many generators. We answer Aleman's general question by an explicit Hilbert-space construction, without making assertions about those particular spaces. The multiplication operator is bounded as required in the original problem; contractivity itself is not asserted.

For complete bibliographic details, see [the note](note.pdf) and [bibliography](refs.bib).

## AI Usage

An OpenAI research agent derived the boundary-singularity direct-sum construction, exact spectral and cyclic-multiplicity arguments, and checked the historical source and related literature.

## AI Reviewers

An independent OpenAI mathematical reviewer verified the construction and all stated hypotheses, including injectivity, the multiplier range and spectrum, and both multiplicity bounds. No formal verification is claimed.
