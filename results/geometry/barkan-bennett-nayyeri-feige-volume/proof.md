# Is Feige's volume a strong $k$-metric? (2023)

Research led by OpenAI Dot.

First published 23 December 2026; revised 31 December 2026.

## Two conventions

In their 2023 preprint (with the first author listed as Barkan-Vered) and 2024 conference paper, Barkan, Bennett and Nayyeri describe Feige's notion of volume using contractions defined on an entire finite metric space $(Y,\rho)$, and pose the question:

> whether Feige's notion of volume is a (strong) $k$-metric.

[Barkan-Vered, Bennett and Nayyeri (2023), §1.2, p. 11](https://arxiv.org/pdf/2308.04609v1#page=11); [Barkan, Bennett and Nayyeri (2024), p. 13:12](https://drops.dagstuhl.de/storage/00lipics/lipics-vol293-socg2024/LIPIcs.SoCG.2024.13/LIPIcs.SoCG.2024.13.pdf#page=12).

For $k\ge2$, put $d=k-1$. Given a $k$-tuple $S$ in $Y$, define

$$
V_Y(S)=\sup_{\substack{f:Y\to\ell_2\\ \operatorname{Lip}(f)\le1}}
\operatorname{vol}_d(\operatorname{conv} f(S)).
$$

We call $V_Y$ the *ambient* volume and $V_S(S)$ the *intrinsic* volume (in the subscript $S$ denotes the set of its distinct vertices). The intrinsic convention is explicit in the work of [Krauthgamer, Lee, Mendel and Naor (2005), p. 3 of the preprint](https://arxiv.org/pdf/cs/0412008v1#page=3). We use the $d$-dimensional volume, which is zero for repeated vertices. Both functions are symmetric and positive on distinct tuples, by mapping the finite domain to a sufficiently small regular simplex.

Projecting onto a $d$-dimensional affine space containing $f(S)$ preserves the tuple's volume and nonexpansion. Thus we may use $\mathbb R^d$ instead of $\ell_2$. With one image fixed at zero, the admissible maps form a compact set, by boundedness and the closed distance constraints, so the supremum is attained. If injectivity is required, choose an injective scalar contraction $h$ on the finite domain and replace $f$ by $((1-t)f,th)$ in orthogonal summands, for $0<t<1$. This is injective and contractive since $(1-t)^2+t^2\le1$; its volume tends to that of $f$ as $t\downarrow0$. The suprema are unchanged, though attainment among injections is not asserted.

## The ambient convention

A strong $k$-metric satisfies, in addition to symmetry and vanishing exactly on repetitions, the following inequality. For an oriented $d$-simplex $S$ and a real $d$-chain $\alpha=\sum_T a_T T$ in the complete complex on $Y$, with $\partial\alpha=\partial S$, the value at $S$ is at most the sum of the values at $T$ weighted by $|a_T|$.

**Theorem 1.** For every finite metric space $Y$ and $k\ge2$, the ambient volume $V_Y$ is a strong $k$-metric. In arity two, both conventions equal the original metric $\rho$.

*Proof.* For a contraction $f:Y\to\mathbb R^d$, associate to an oriented simplex $T=[x_0,\ldots,x_d]$ the signed determinant

$$
A_f(T)=\det\begin{pmatrix}
1&\cdots&1\\
f(x_0)&\cdots&f(x_d)
\end{pmatrix}.
$$

Subtracting the first column from the others shows that $|A_f(T)|/d!$ is its volume. Expansion along the first row shows that $A_f$ is the coboundary of the alternating assignment $[y_1,\ldots,y_d]\mapsto\det(f(y_1),\ldots,f(y_d))$.
Thus $\partial\alpha=\partial S$ implies $A_f(S)=\sum_T a_T A_f(T)$, and

$$
\frac{|A_f(S)|}{d!}
\le \sum_T |a_T|\frac{|A_f(T)|}{d!}
\le \sum_T |a_T| V_Y(T).
$$

Taking the supremum for $S$ proves the strong inequality. This is the fixed-map identity of [Barkan-Vered, Bennett and Nayyeri (2023), Lemma 5.4 and Theorem 5.5](https://arxiv.org/pdf/2308.04609v1#page=29); the common ambient domain permits this supremum. The preceding observations supply the remaining properties.

For $k=2$, contraction bounds either volume by $\rho(x,y)$. The scalar function $f(u)=\rho(x,u)$ is a contraction on all of $Y$ and attains this distance for the pair. □

## Exact volumes for a star

**Theorem 2.** Let $Y$ be a star with center $z$ and $k=d+1$ unit-length edges, and let $S$ consist of its leaves. Then

$$
V_S(S)=\frac{\sqrt{k\,2^d}}{d!},\qquad
V_Y(S)=\frac{\sqrt{k(k/d)^d}}{d!}.
$$

Every replacement set $T$ obtained by replacing one leaf in $S$ by $z$ satisfies $V_T(T)=1/d!$. Consequently intrinsic volume violates even the weak simplex inequality for every $k\ge3$.

*Proof.* For a replacement set, translate the center image to zero. The other $d$ vectors have norms at most $1$, so Hadamard's inequality bounds their simplex volume by $1/d!$. An orthonormal family attains this bound, since the leaf distances are $2$.

For the other two volumes, we give a determinant bound that applies to any configuration $p_1,\ldots,p_k$ in $\mathbb R^d$. Write $V$ for its simplex volume. Form the square matrix $M_t$ with columns $(t,p_i)$ for $t>0$. By the affine determinant formula, $|\det M_t|=t\, d!V$. The arithmetic–geometric mean inequality for the nonnegative eigenvalues of $M_t^T M_t$ gives

$$
t^2(d!V)^2\le
\left(\frac{kt^2+\sum_i\|p_i\|^2}{k}\right)^k. \tag{1}
$$

For the leaves alone, translate their centroid to zero. Since $\|p_i-p_j\|\le2$,

$$
\sum_i\|p_i\|^2
=\frac1k\sum_{i<j}\|p_i-p_j\|^2\le 2d.
$$

With $t^2=2/k$, (1) gives $(d!V)^2\le k2^d$. With the center present, translate its image to zero instead. Every $p_i$ now lies in the unit ball, so $\sum_i\|p_i\|^2\le k$. Using $t^2=1/d$ in (1) gives $(d!V)^2\le k(k/d)^d$.

Both bounds are attained by regular simplices. In the hyperplane $\sum_i x_i=0$ of $\mathbb R^k$, the vectors $p_i=e_i-\mathbf1/k$ have pairwise distance $\sqrt2$ and norm $\sqrt{d/k}$. The Gram matrix of their $d$ edge vectors at one vertex is $I+\mathbf1\mathbf1^T$, of determinant $k$. Scaling this simplex by $\sqrt2$ gives the first optimum, and by $\sqrt{k/d}$ gives the second, with $z$ mapped to zero. The latter is an admissible map on the whole star because all center distances are $1$ and all leaf distances are $\sqrt{2k/d}\le2$.

The ratio of the intrinsic leaf volume to the sum of the $k$ intrinsic replacement volumes is therefore

$$
\frac{2^{d/2}}{\sqrt{k}}>1\qquad(d=k-1\ge2),
$$

since $2^d>d+1$ for $d\ge2$. □

## Sharp loss from one extra point

**Theorem 3.** If $Y'=Y\cup\{z\}$ is a one-point metric extension of a finite metric space and $|S|=k$, then

$$
V_{Y'}(S)\le V_Y(S)\le
\left(\frac{2(k-1)}k\right)^{(k-1)/2} V_{Y'}(S).
$$

The second constant is best possible even for $Y=S$.

*Proof.* The first inequality is restriction. For the other, use a contraction $f:Y\to\mathbb R^d$ as justified above. Around each $f(y)$ take a closed ball of radius $\rho(y,z)$. These balls intersect pairwise:

$$
\|f(y)-f(y')\|\le \rho(y,y')\le\rho(y,z)+\rho(y',z).
$$

By [Grünbaum's theorem on the Euclidean expansion constant (1959), Definition 1 and Theorem 3, pp. 487, 493](https://doi.org/10.2140/pjm.1959.9.487), multiplying every radius by $L=\sqrt{2d/(d+1)}$ produces a common point $w$. Map $z$ to $w$, keep the old images, and scale all coordinates by $1/L$. The resulting map on $Y'$ is a contraction, because $L\ge1$ and the new point satisfies the expanded radius constraints. It preserves $L^{-d}$ times the original tuple volume. Taking the supremum proves the upper bound. The star in Theorem 2, with $Y=S$ the leaves and $Y'$ obtained by adjoining the center, attains the ratio $L^d$ by the two exact volume formulas, including $d=1$. □

[Grünbaum (1960), Theorem 2, pp. 196–197](https://doi.org/10.2140/pjm.1960.10.193) also related expansion constants to one-point retractions of metrically convex spaces. Here his classical ball-intersection theorem supplies the upper comparison, and the star proves sharpness for the volume. We make no claim about the minimum-spanning-tree volume proxy or the status of the question in the [later journal version](https://doi.org/10.1007/s00454-025-00797-4), whose full text was unavailable.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/e235edbd8e019384317ee6ef76cb14781c4b9120/results/geometry/barkan-bennett-nayyeri-feige-volume/lean) verifies both conventions, the exact star volumes, arity two, attainment for contractions, the injective suprema and the sharp extension comparison. Only the upper extension bound uses an external theorem premise: Grünbaum's finite-family theorem on pairwise-intersecting Euclidean balls expanded by $L=\sqrt{2d/(d+1)}$. The cited constant is attained by compactness; if a radius is zero, its center is already common to all the balls. All other stated results require no external theorem premises. See [Lean verification](lean/README.md).

## AI Usage

OpenAI Dot developed the star example, identified the domain distinction and derived the sharp volume comparison.

## AI Reviewers

Separate AI reviewers checked the source question, the real-chain argument, the exact star volumes, and the classical expansion input. Independent replay checked all twenty formal modules.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/geometry/barkan-bennett-nayyeri-feige-volume/note.pdf) used exterior products and a covariance determinant. This revision uses the affine determinant and its trace bound, as in the formalization, and makes attainment, both conventions and the classical antecedents explicit. The main conclusions are unchanged.

## References

- Willow Barkan, Huck Bennett, and Amir Nayyeri. Topological $k$-metrics. *40th International Symposium on Computational Geometry (SoCG 2024)*, LIPIcs, 293:13:1–13:13, 2024. [DOI:10.4230/LIPIcs.SoCG.2024.13](https://doi.org/10.4230/LIPIcs.SoCG.2024.13) · [arXiv:2308.04609v1](https://arxiv.org/abs/2308.04609v1).
- Willow Barkan, Huck Bennett, and Amir Nayyeri. Topological $k$-metrics. *Discrete & Computational Geometry*, 75(2):343–390, 2026. [DOI:10.1007/s00454-025-00797-4](https://doi.org/10.1007/s00454-025-00797-4).
- Uriel Feige. Approximating the bandwidth via volume respecting embeddings. *Journal of Computer and System Sciences*, 60(3):510–539, 2000. [DOI:10.1006/jcss.1999.1682](https://doi.org/10.1006/jcss.1999.1682).
- Branko Grünbaum. On some covering and intersection properties in Minkowski spaces. *Pacific Journal of Mathematics*, 9(2):487–494, 1959. [DOI:10.2140/pjm.1959.9.487](https://doi.org/10.2140/pjm.1959.9.487).
- Branko Grünbaum. Some applications of expansion constants. *Pacific Journal of Mathematics*, 10(1):193–201, 1960. [DOI:10.2140/pjm.1960.10.193](https://doi.org/10.2140/pjm.1960.10.193).
- Robert Krauthgamer, James R. Lee, Manor Mendel, and Assaf Naor. Measured descent: a new embedding method for finite metrics. *Geometric and Functional Analysis*, 15(4):839–858, 2005. [DOI:10.1007/s00039-005-0527-6](https://doi.org/10.1007/s00039-005-0527-6) · [arXiv:cs/0412008v1](https://arxiv.org/abs/cs/0412008v1).
