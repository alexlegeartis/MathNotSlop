# Firey's kinematic contact measure determines arbitrary convex bodies (1974)

Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale.

## Original question

William J. Firey, *Some Open Questions on Convex Surfaces*, ICM Vancouver 1974, vol. 1, pp. 479–484, asks on [printed p. 484](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM1974.1/ICM1974.1.ocr.pdf#page=540) whether the kinematic contact measure in Eq. (9) with a fixed second convex probe and its whole sphere determines the first convex surface up to translation. He reports the smooth three-dimensional case known.

In ambient \(\mathbb R^{n+1}\), with unit ball \(B\), write \(S_j(K)=S(K[j],B[n-j])\) for the \(j\)th area measure; \(S_0\) is independent of \(K\). For a full-dimensional fixed probe \(P\), the kinematic formula, up to a common normalization, is
\[
\mu_n(K,P,\cdot)=\sum_{j=0}^n\binom nj W_{j+1}(P)S_j(K,\cdot),
\qquad W_q(P)=V(P[n+1-q],B[q]).
\]
See [Cabezas-Moreno (2026), Eqs. (1.5)–(1.7)](https://arxiv.org/html/2609.10238v1). The coefficients \(\alpha_j=\binom nj W_{j+1}(P)\), \(1\le j\le n\), are positive and strictly log-concave at the interior indices, by Alexandrov–Fenchel log-concavity of quermassintegrals and strict log-concavity of binomial coefficients. The \(j=0\) term cancels.

## Theorem

Let \(K,L\) be compact convex bodies with nonempty interior in \(\mathbb R^{n+1}\). If \(\alpha_1,\ldots,\alpha_n>0\), \(\alpha_j^2>\alpha_{j-1}\alpha_{j+1}\) for \(2\le j\le n-1\), and
\[
\sum_{j=1}^n\alpha_j S_j(K)=\sum_{j=1}^n\alpha_j S_j(L),
\]
then \(K\) and \(L\) differ by a translation. Consequently every full-dimensional fixed convex probe determines the unknown body in Firey's question, without a smoothness assumption. For \(n=1\) the statement is classical first-area-measure uniqueness.

## Generalized mixed-volume form

For positive log-concave coefficients \(a=(a_1,\ldots,a_n)\), define
\[
s_a(x,y,z)=\sum_{j=1}^n a_j\sum_{r=0}^{j-1}x^ry^{j-1-r}z^{n-j}.
\]
It is dually Lorentzian by [Cabezas-Moreno, Proposition 3.1](https://arxiv.org/html/2609.10238v1#S3). For support functions, and by Minkowski multilinearity also differences, set
\[
T_j(X,Y)=\sum_{r=0}^{j-1}V(X,Y,K[r],L[j-1-r],B[n-j]),\qquad
Q_a(X,Y)=\sum_j a_jT_j(X,Y).
\]
The generalized Alexandrov–Fenchel inequality of [Ross–Süß–Wannerer, Theorem 8.8](https://arxiv.org/html/2304.08399v3#S8) asserts \(Q_a(X,Y)^2\ge Q_a(X,X)Q_a(Y,Y)\) for convex bodies \(X,Y\), including nonsmooth bodies. Only its inequality is required.

For every finite-dimensional span \(F\) of full-dimensional support functions containing \(1=h_B\), sum a spanning collection to obtain \(C\). For any \(X\in F\), \(C+tX\) is a full-dimensional support function for all sufficiently small \(|t|\), by positivity of the coefficients in that collection. Expanding the inequality for \(C+tX,C\) gives \(Q_a(X,C)^2\ge Q_a(X,X)Q_a(C,C)\). Since \(Q_a(C,C)>0\), the form has exactly one positive eigenvalue and is negative semidefinite on the orthogonal hyperplane of every vector of positive square. In particular
\[
Q_a(X,1)^2\ge Q_a(X,X)Q_a(1,1).\tag{1}
\]
If also \(Q_a(X,X)=Q_a(X,1)=0\), the negative semidefinite restriction shows that \(X\) belongs to the kernel on \(F\): it is orthogonal to that hyperplane and to \(1\). Enlarging \(F\) proves the same statement against any support function.

## Coefficient perturbation

Set \(w=h_K-h_L\). Telescoping the mixed area measures gives
\[
(n+1)T_j(w,h_X)=\int h_X\,d(S_j(K)-S_j(L)).
\]
The hypothesis implies \(Q_\alpha(w,h_X)=0\) for every test body and thus \(Q_\alpha(w,w)=Q_\alpha(w,1)=0\).

Strict positive log-concavity is an open condition. Apply (1) with \(a=\alpha+t e_j\) for small positive and negative \(t\):
\[
t^2T_j(w,1)^2\ge t\,T_j(w,w)\,Q_a(1,1).
\]
Letting \(t\to0\) from both sides yields \(T_j(w,w)=0\) for every \(j\).

Put \(d_j=T_j(w,1)\). For any \(\delta\perp d\), the form with \(a=\alpha+t\delta\) has \(Q_a(w,w)=Q_a(w,1)=0\) for sufficiently small nonzero \(t\). The null-kernel statement gives \(Q_a(w,X)=0\) for every test support function \(X\). Subtract \(Q_\alpha(w,X)=0\) and divide by \(t\):
\[
\sum_j\delta_jT_j(w,X)=0.
\]
Thus the vector \((T_j(w,X))_{j=1}^n\) lies in the span of \(d\). If \(d_1=0\), then \(T_1(w,X)=0\) for every \(X\), so Christoffel uniqueness implies translation. Otherwise set \(\lambda_j=d_j/d_1\); \(\lambda_1=1\) and
\[
S_j(K)-S_j(L)=\lambda_j\bigl(S_1(K)-S_1(L)\bigr).\tag{2}
\]
To see this as equality of signed measures, recall that each smooth function on the sphere is the difference of two support functions after adding a large constant, and smooth functions uniformly approximate continuous functions.

## Parallel bodies force the signs

If \(K,L\) are not translates, put \(\Delta=S_1(K)-S_1(L)\ne0\). Mixed-area multilinearity implies
\[
S_j(K+tB)-S_j(L+tB)=\left(\sum_{r=1}^j\binom jr t^{j-r}\lambda_r\right)\Delta,\quad t\ge0.
\]
The polynomial has leading term \(j t^{j-1}\), since \(\lambda_1=1\). For \(j\ge2\), if \(\lambda_j\le0\), the polynomial has a nonnegative real root (including zero). At such a root the \(j\)th area measures of the parallel bodies agree. Ordinary Alexandrov–Fenchel–Jessen uniqueness for the \(j\)th area measure of arbitrary convex bodies (Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd edition, §8.1) makes these bodies translates. Cancel the common added support term \(t\); then \(K,L\) are translates, contradiction. It follows that \(\lambda_j>0\) for every \(j\). But the original equality and (2) give \((\sum_j\alpha_j\lambda_j)\Delta=0\), impossible because all coefficients and ratios are positive. This completes the proof.

## Related work and scope

Schneider, *Bestimmung eines konvexen Körpers durch gewisse Berührmaße*, Arch. Math. 27 (1976), 99–105, settled the general three-dimensional case. [Ivaki (2023)](https://arxiv.org/abs/2307.06252) treated the even smooth isotropic case. [Cabezas-Moreno (2026), Theorem 1.1](https://arxiv.org/html/2609.10238v1#S1) establishes the smooth positively curved result for weakly log-concave coefficients with no internal zeros. The present proof uses his algebraic result and the general mixed-volume inequality, but bypasses the smooth equality case. Strict log-concavity and positivity suffice for every original convex probe. No claim is made for nonsmooth bodies with arbitrary positive coefficients or weak log-concavity at the boundary, or for existence.

## AI Usage

OpenAI Dot developed the coefficient perturbation and parallel-body argument, identified the primary ICM question and screened prior work.

## AI Reviewers

Independent OpenAI Dot review checked the source kinematic formula, generalized inequality, mixed-volume difference form, perturbation and sign argument. No external or formal verification is claimed.

[PDF](note.pdf) · [TeX](note.tex) · [Bibliography](refs.bib)
