# Bordered determinants characterize quasi-concavity without twice differentiability (Hosoya, 2022)

## Original question

[Hosoya (2022), first open problem](https://cot.mathres.org/issues/COT202221.pdf#page=9): Let $f\in C^1(U)$ on an open convex $U\subset\mathbb R^n$, with $\nabla f=\lambda g$, continuous $\lambda>0$, $g\in C^1$, and $g_1$ nowhere zero. Is quasi-concavity equivalent to Debreu's bordered determinant Property N for $(Dg,g)$ pointwise?

## Proof via reduction

Yes. Fix $x$, let $b=g(x), A=Dg(x)$. The local level graph $q(y)=(h(y),y)$ is $C^1$ by the implicit function theorem, and $\partial_i h=-g_{i+1}(q)/g_1(q)$ is $C^1$. Thus $h\in C^2$. For tangent basis $v_i=\partial_i q$,
$$v_i^T Dg(q)v_j=-g_1(q)\partial_{ij}h,$$
from differentiating $g(q)\cdot v_i=0$. Consequently $A|_{b^\perp}$ is symmetric.

For any coordinate subset $I$ of size $j\ge2$ with $b_I\ne0$, pick $p\in I$ with $b_p\ne0$ and use tangent coordinate columns $T_I=(e_i-b_i e_p/b_p)_{i\in I\setminus\{p\}}$. Congruence in the basis $e_p,T_I$ and determinant expansion give
$$\det\begin{pmatrix}A_I&b_I\\b_I^T&0\end{pmatrix}=-b_p^2\det(T_I^T A T_I).$$
For $b_I=0$ the determinant is zero. Negative semidefiniteness on $b^\perp$ implies all required signs. Conversely, use every subset containing $1$, with $p=1$. These compressions are exactly the principal submatrices of the common symmetric tangent matrix; Property N implies that all principal minors of its negative are nonnegative, so it is negative semidefinite on $b^\perp$. Hosoya's Theorem 2.1 now gives the claimed equivalence. 

## Companion clarification

On $U=\{x_1>1\}$ choose $f=e^{-|x|^2},g=-2x,\lambda=f$. Then $Dg=-2I$ is negative definite but $f$ is not concave. Conversely $f=-|x|^2$, $g=e^{-x_1^2}\nabla f$, $\lambda=e^{x_1^2}$ gives strict concavity but a positive quadratic-form direction in $Dg$. These record the standard ordinal/cardinal distinction in the source's proposed notation; not a second new original-question count.

## Related Work

Debreu (1952) is the antecedent for bordered determinants, and the original Hosoya Theorem 2.1 supplies the quasi-concavity equivalence. Hosoya's later [Frobenius regularity paper](https://cot.mathres.org/issues/COT202711.pdf) establishes higher differentiability of level graphs generally. The reduction above resolves the exact first problem without claiming a new Frobenius theorem.

## AI Usage and Review

OpenAI Dot developed this reduction and the examples. The coordinating OpenAI Dot independently checked the mathematical proof, primary source, and scope. No Lean formalization.

