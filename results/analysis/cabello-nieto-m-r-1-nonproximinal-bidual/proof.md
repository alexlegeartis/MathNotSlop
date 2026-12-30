# Nonproximinal bidual embeddings satisfying the M(r,1)-inequality (1998)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

30 December 2026

## Abstract

For every $0<r<1$, we construct an equivalent norm on $c_0$ for which the $M(r,1)$-inequality holds but the canonical copy of the space in its bidual is not proximinal. In fact, the space satisfies $M(t,1)$ precisely for $0\le t\le r$, and the norm can be chosen arbitrarily close to the usual supremum norm. The construction uses ordered two-coordinate constraints with an exact compensation between the head and tail weights. This answers the existence question posed by Cabello and Nieto in 1998.

## The original question

A closed subspace $Y$ of a Banach space $Z$ is *proximinal* if every $z\in Z$ has a nearest point in $Y$. Consider the canonical inclusion $X\subset X^{**}$ of a real Banach space. Let $\pi:X^{***}\to X^*\subset X^{***}$ be the canonical projection, obtained by restriction to $X$ followed by the canonical embedding of $X^*$ in its bidual. For $r,s\in[0,1]$, Cabello and Nieto [1, p. 64] define the $M(r,s)$-inequality by

$$
 \|\varphi\|\ge r\|\pi\varphi\|+s\|\varphi-\pi\varphi\|,\qquad
 \varphi\in X^{***}.
$$

Their Example 2.13 gives a nonproximinal space satisfying $M(1,s)$ for prescribed $0<s<1$. Immediately afterward they ask:

> It remains an open question if there are Banach spaces satisfying the $M(r,1)$-inequality without being proximinal.

— Cabello and Nieto, [On Properties of M-Ideals](https://projecteuclid.org/journals/rocky-mountain-journal-of-mathematics/volume-28/issue-1/On-Properties-of-M-Ideals/10.1216/rmjm/1181071823.pdf#page=13), 1998, p. 73, after Example 2.13.

The $r=1$ endpoint is classical: the triangle inequality makes $M(1,1)$ equivalent to $X$ being an $M$-ideal in $X^{**}$, hence proximinal there [2, Proposition II.1.1]. Nonproximinality at $r=0$ is also covered by earlier strict $u$-ideal examples, as discussed below. We settle the entire intermediate range.

## Theorem

Fix $r\in(0,1)$, and choose a sequence $0<a_i\le1$, with $a_i\to0$ (for example, $a_i=2^{-i}$). Set $b_i=1-r a_i$. Define
$$
 N_r(x)=\max\left\{\sup_i|x_i|,
       \sup_{i<j}(a_i|x_i|+b_i|x_j|)\right\},\qquad x\in c_0.
 \tag{1}
$$
Then $X_r=(c_0,N_r)$ is not proximinal in its bidual and satisfies $M(r,1)$. Furthermore for $0\le t\le1$, $X_r$ satisfies $M(t,1)$ exactly when $t\le r$. The theorem is stated for real Banach spaces, as in the original article.

### Proof: norm and bidual

All coefficients $a_i,b_i$ belong to $[0,1]$. Each expression inside the supremum is a seminorm, and the coordinate supremum ensures positive definiteness. The inequalities
$$
 \|x\|_\infty\le N_r(x)\le
 (1+(1-r)\sup_i a_i)\|x\|_\infty
 \tag{2}
$$
follow from $a_i+b_i=1+(1-r)a_i$. Thus $N_r$ is complete and equivalent to the usual $c_0$ norm. The usual sequence pairing identifies the dual vector space with $\ell^1$ (with the corresponding equivalent dual norm), and its dual with $\ell^\infty$. It identifies the canonical embedding with the original coordinate inclusion $c_0\subseteq\ell^\infty$. We verify the bidual norm, rather than tacitly asserting it.

Write $P_n$ for truncation to coordinates $1,\ldots,n$, $P^m=I-P_m$ for the tail projection. Truncation on any set of coordinates is contractive for (1), since it only decreases coordinate absolute values. For $y\in\ell^\infty$, the second adjoint $P_n^{**}y$ is its coordinate truncation, as seen by the $\ell^1$ pairing, and belongs to $X_r$. It follows that
$$
 N_r(P_n^{**}y)=\|P_n^{**}y\|_{X_r^{**}}\le \|y\|_{X_r^{**}} .
$$
Every finite coordinate or pair appears in one such truncation, so the supremum formula (1), applied to $y$, is at most $\|y\|_{X_r^{**}}$. Conversely $N_r(P_n^{**}y)\le N_r(y)$ using the formula; $P_n^{**}y\to y$ weak star in $X_r^{**}$ by absolute convergence against every $\ell^1$ functional. The dual norm is weak-star lower semicontinuous, so $\|y\|_{X_r^{**}}\le N_r(y)$. This proves equality with the bidual norm throughout $\ell^\infty$. In particular the unit vector basis of $X_r$ is shrinking: the projections converge in norm on the equivalent $\ell^1$ dual.

### Proof: the $M(r,1)$-inequality

For $u\in B_{X_r}$, $v\in B_{X_r^{**}}$ and $n<m$, consider
$$
 w=rP_n u+(P^m)^{**}v\in X_r^{**}.
$$
Its coordinate supremum is at most 1. For $i<j$, if both indices are in the head, the pair expression is at most $r$ by (1) for $u$. If both are in the tail, the expression is at most 1 by (1) for $v$. If one coordinate lies in the middle zero-block, the other contributes at most 1, because both coefficients belong to $[0,1]$. In the only remaining case $i\le n<m<j$, it is at most $a_i r+b_i=1$. Therefore
$$
 N_r(rP_nu+(P^m)^{**}v)\le1 .
 \tag{3}
$$
Taking both $u,v$ in $X_r$ already verifies Cabello and Nieto's sufficient condition in Corollary 2.12. For self-containment, derive the triple-dual inequality directly.

Given $\varphi\in X_r^{***}$, write $F=\pi\varphi\in X_r^*\subseteq X_r^{***}$ and $G=\varphi-F$, so $G$ vanishes on $X_r$. For each $\epsilon>0$, choose $u\in B_{X_r}$, $v\in B_{X_r^{**}}$ such that
$$
 \operatorname{Re}F(u)\ge\|F\|-\epsilon,\qquad
 \operatorname{Re}G(v)\ge\|G\|-\epsilon .
$$
Over the reals the real parts can simply be dropped after choosing signs. The norms of $F$ on $X_r$ and $X_r^{**}$ agree by canonical isometry. Set $m=n+1$. Since $G(P_nu)=0$ and $G((P^m)^{**}v)=G(v)$, (3) implies
$$
 \|\varphi\|\ge
 r\operatorname{Re}F(P_nu)+\operatorname{Re}F((P^m)^{**}v)
 +\operatorname{Re}G(v).
$$
The first term tends to $r\operatorname{Re}F(u)$, since $P_nu\to u$ in norm by (2), and the second tends to zero, since $F$ is represented by an absolutely summable sequence. Passing to the limit and then $\epsilon\downarrow0$ proves
$\|\varphi\|\ge r\|\pi\varphi\|+\|\varphi-\pi\varphi\|$.

### Proof: no nearest point

Let $\mathbf{1}=(1,1,\ldots)\in X_r^{**}$. For $x\in c_0$, its residual $y=\mathbf{1}-x$ tends to 1, so $N_r(y)\ge1$. For the truncation $x^{(m)}=P_m\mathbf{1}\in c_0$, the residual equals zero on the head and one on the tail. Using $0\le b_i\le1$, the only possibly larger than 1 pairs have both indices in the tail, giving
$$
 N_r(\mathbf{1}-x^{(m)})=1+(1-r)\sup_{i>m}a_i\ \longrightarrow\ 1.
$$
Thus $\operatorname{dist}(\mathbf{1},X_r)=1$.

Suppose this infimum were achieved by $x\in c_0$, and write $y=\mathbf{1}-x$. For every fixed $i$ and every $j>i$, (1) would give $a_i|y_i|+b_i|y_j|\le1$. Letting $j\to\infty$ implies $a_i|y_i|+b_i\le1$. Since $a_i>0$ and $b_i=1-r a_i$, this yields $|y_i|\le r$ for every $i$. But $|y_i|\to1$, contradicting $r<1$. Hence $X_r$ is not proximinal.

### Proof: sharpness of the parameter

Choose a norm-one Hahn–Banach extension $L$ to $(\ell^\infty,\|\cdot\|_\infty)$ of the ordinary limit on convergent sequences. It kills $c_0$, has $L(\mathbf{1})=1$, and for every $y\in\ell^\infty$,
$$
 |L(y)|\le \inf_m \|(P^m)^{**}y\|_\infty=\limsup_j|y_j|
$$
because $L$ annihilates every finite truncation. Viewed on $X_r^{**}$, it has norm at most 1 by (2), and at least 1 because $L(\mathbf{1}-x^{(m)})=1$ while $N_r(\mathbf{1}-x^{(m)})\to1$. Accordingly $\|L\|_{X_r^{***}}=1$, and $\pi L=0$.

Let $e_i^*$ be the $i$-th coordinate functional, embedded canonically into $X_r^{***}$. Its norm equals 1 because $N_r$ dominates the supremum norm and $N_r(e_i)=1$. For any $i$ consider $\varphi_i=a_i e_i^*+b_i L$. By the limsup estimate and the pair bounds in (1),
$$
 |\varphi_i(y)|\le a_i|y_i|+b_i\limsup_j|y_j|\le N_r(y)
 \qquad(y\in\ell^\infty).
$$
Hence $\|\varphi_i\|\le1$, whereas
$\|\pi\varphi_i\|=a_i$, $\|\varphi_i-\pi\varphi_i\|=b_i$. If $M(t,1)$ held for any $t>r$, it would yield $1\ge t a_i+b_i=1+(t-r)a_i>1$, impossible. Conversely $M(t,1)$ for $0\le t\le r$ follows from $M(r,1)$ by monotonicity. This proves sharpness.

Finally, the norm equivalence ratio in (2) can be made arbitrarily close to one by choosing $\sup_i a_i$ sufficiently small and positive. The $r=0$ endpoint can follow from any positive $r$ example. At $r=1$ the inequality forces the classical M-ideal equality by the triangle inequality and no counterexample can exist.

## Relation to earlier renormings

The proof uses the block mechanism of Proposition 2.11 and Corollary 2.12 of [1], and the same test element $\mathbf 1$ as their Example 2.13. Their cumulative-penalty norm

$$
 N_{\mathrm{old}}(x)=
 \sup_j\left(|x_j|+\sum_{k\le j}a_k|x_k|\right),
 \quad a_i>0,\quad\sum_i a_i<1,
$$

does not satisfy $M(t,1)$ for any $t>0$. Its bidual norm is the same formula by contractive truncation, and the limit extension $L$ used above has norm one, as seen on the unit tails. For a fixed $i$, the functional $a_ie_i^*+L$ has norm at most one by taking a limsup over $j>i$ in the defining bound. Its projected component is nonzero and its annihilator component has norm one, ruling out $M(t,1)$ for $t>0$. By comparison, Example 2.14 of [1] achieves the correct parameter form but fails Phelps' property U rather than proximinality. The norm on its distinguished real coordinate and ordinary $c_0$ tail permits a nearest point: match the real coordinate, and clip the residual tail entries to magnitude $\limsup_j|y_j|$. This attains the minimum in the supremum norm and hence also in the example's norm.

An earlier example of a nonproximinal strict $u$-ideal renorming of $c_0$ is given by Harmand, Werner and Werner [2, p. 213, Section IV.5], using

$$
 H(x)=\|x\|_\infty+
 \left(\sum_i4^{-i}|x_i|^2\right)^{1/2}.
$$

Its bidual formula again follows from contractive truncations. The norm of $L$ is one, since $H$ of a unit tail tends to one. Also $2^{-i}e_i^*+L$ has norm at most one, by $H(y)\ge\|y\|_\infty+2^{-i}|y_i|$. Its nonzero projected component and norm-one annihilator component exclude every $M(t,1)$ with $t>0$. Thus the earlier nonproximinal renorming itself does not answer the positive-parameter question.

The geometric characterization of $M(r,s)$ studied by Haller in his 1996 thesis [3] and by Haller and Oja [4] is antecedent to this construction. Related examples for ideals of compact operators appear in [5, Examples 4.4–4.5], preserving the distinction between nonproximinality in the $M(1,s)$ regime and failure of property U in the $M(r,1)$ regime. The abstract of Nieto's 1997 dissertation [6] likewise distinguishes these cases; we have not examined its complete text. The 1998 article is the verified source of the precise question addressed here.

The new pairwise norm differs from these constructions in making a fixed early-coordinate penalty depend on a late coordinate with weight exactly $1-ra_i$. This gives both the head-tail contraction and the pointwise restriction $|y_i|\le r$ on any proposed best residual. It is the positive-parameter existence question that is answered, not the general existence of nonproximinal equivalent norms.

## AI Usage

OpenAI Dot developed the ordered-pair renorming and the proof, including the sharp parameter calculation.

## AI Reviewers

A separate OpenAI Dot agent independently reviewed the mathematical proof, the exact original question, and the related literature and scope.

## References

1. J. C. Cabello and E. Nieto, On Properties of M-Ideals, *Rocky Mountain Journal of Mathematics* **28** (1998), no. 1, 61–93. [DOI:10.1216/rmjm/1181071823](https://doi.org/10.1216/rmjm/1181071823).
2. P. Harmand, D. Werner and W. Werner, *M-Ideals in Banach Spaces and Banach Algebras*, Lecture Notes in Mathematics, vol. 1547, Springer, 1993. [DOI:10.1007/BFb0084355](https://doi.org/10.1007/BFb0084355); [author's Chapter IV, p. 213](https://page.mi.fu-berlin.de/werner99/mbuch/buch4.pdf#page=57).
3. R. Haller, *M(r,s)-võrratus*, Bachelor's thesis, University of Tartu, 1996. [University of Tartu repository](https://dspace.ut.ee/bitstreams/e8a881f9-9cac-43d6-8f0a-34cc0d8677a1/download).
4. R. Haller and E. Oja, Geometric characterizations of positions of Banach spaces in their biduals, *Archiv der Mathematik* **69** (1997), 227–233. [DOI:10.1007/s000130050114](https://doi.org/10.1007/s000130050114).
5. J. C. Cabello, E. Nieto and E. Oja, On Ideals of Compact Operators Satisfying the M(r,s)-Inequality, *Journal of Mathematical Analysis and Applications* **220** (1998), 334–348. [DOI:10.1006/jmaa.1997.5888](https://doi.org/10.1006/jmaa.1997.5888).
6. E. A. Nieto Arco, *Un análisis intrínseco de las propiedades de los m-ideales*, Ph.D. thesis, University of Granada, 1997. [hdl:10481/14496](https://hdl.handle.net/10481/14496); [institutional record and abstract](https://produccioncientifica.ugr.es/documentos/5ebf1eec2999524bdf7a0812).
