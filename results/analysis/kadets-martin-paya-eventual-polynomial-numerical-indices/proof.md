# Eventual intermediate polynomial numerical indices (2006)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

30 December 2026.

## Abstract

Every number in $(0,1/2]$ occurs as the eventual constant value of the homogeneous polynomial numerical indices of a two-dimensional complex Banach space. For the norm $\|(z_1,z_2)\|_s=\max\{|z_1|,|z_2|,s|z_1+z_2|\}$, $s\geq1$, the index of degree $k$ is exactly $1/(2s)$ for all sufficiently large $k$. A complex-line maximum-modulus argument gives a degree-independent lower bound; a rank-one polynomial gives the matching eventual upper bound. This answers Problem 45 of Kadets, Martín and Payá.

## The original question

For a Banach space $X$ and a positive integer $k$, a continuous $k$-homogeneous polynomial $P:X\to X$ is the diagonal of a continuous $k$-linear map from $X^k$ to $X$. Its norm and numerical radius are
$$
 \|P\|=\sup_{\|x\|\leq1}\|P(x)\|,
 \qquad
 v(P)=\sup_{(x,x^*)\in\Pi(X)}|x^*(P(x))|,
$$
where
$$
 \Pi(X)=\{(x,x^*):x\in X,\ x^*\in X^*,\
       \|x\|=\|x^*\|=x^*(x)=1\}.
$$
The polynomial numerical index of order $k$ is
$$
 n^{(k)}(X)=\inf\{v(P): P\text{ is }k\text{-homogeneous},\ \|P\|=1\}.
$$
The indices lie in $[0,1]$ and decrease with $k$, by [Choi, García, Kim and Maestre (2006), Proposition 2.5](https://doi.org/10.1017/S0013091502000810), so the limit always exists. Kadets, Martín and Payá asked:

> Is there any Banach space $X$ for which $\displaystyle\lim_{k\to\infty}n^{(k)}(X)\ne0,1$?

[Problem 45, published p. 178](https://dmle.icmat.es/pdf/RACSAM_2006_100_01-02_11.pdf#page=24); [arXiv:math/0605781v1, p. 24](https://arxiv.org/pdf/math/0605781v1#page=24).

The question concerns a fixed Banach space and arbitrarily large polynomial degrees, not the range of values of a fixed-degree index under renorming. The construction below is complex.

## Result and proof

For $s\geq1$, let $X_s=\mathbb C^2$ with norm
$$
 \|(z_1,z_2)\|_s=\max\{|z_1|,|z_2|,s|z_1+z_2|\}.
$$
Write
$$
 r_s=\sqrt{1-\frac{1}{4s^2}},\qquad
 K_s=\left\lceil\frac{\log(2s)}{-\log r_s}\right\rceil .
$$

**Theorem.** For every real $s\geq1$ and integer $k\geq1$,
$$
 \frac{1}{2s}\leq n^{(k)}(X_s)
 \leq \max\left\{\frac{1}{2s},r_s^k\right\}.
$$
Consequently $n^{(k)}(X_s)=1/(2s)$ whenever $k\geq K_s$. In particular,
$$
 n^{(k)}(X_1)=\frac12\quad (k\geq5).
$$

**Proof.** Set $\ell_1(z)=z_1$, $\ell_2(z)=z_2$, and $\ell_3(z)=s(z_1+z_2)$. The maximum of their moduli defines a norm because the first two separate points. The resulting space is complete by finite dimensionality, and its unit ball is
$$
 B_s=\{z:|\ell_i(z)|\leq1,\ i=1,2,3\}.
$$
All three forms have dual norm one: the first two attain modulus one at $(1,-1)$, and the third attains one at $y=(1/(2s),1/(2s))$. Both points belong to $B_s$. At a boundary point $z$ put $A(z)=\{i:|\ell_i(z)|=1\}$.

*The supporting functionals.* For each $i\in A(z)$, the functional $\overline{\ell_i(z)}\,\ell_i$ has norm one and takes value one at $z$. Conversely, the dual unit ball is the convex hull of $\{\omega\ell_i:|\omega|=1,\ i=1,2,3\}$. Indeed, this hull is compact and its polar, in the real pairing $\operatorname{Re}f(z)$, is $B_s$; the bipolar theorem gives the assertion.

If $f$ has norm one and $f(z)=1$, write it as a convex combination of such phase multiples. Each summand has real part at most one at $z$, while their average has real part one. Every summand of positive weight must therefore take the value one at $z$. Its form is active and its phase is determined by $z$. The triangle inequality, and the supporting functionals already exhibited, now give
$$
 v(P)=\max_{z\in\partial B_s}\max_{i\in A(z)}
       |\ell_i(P(z))|. \tag{1}
$$
The maximum exists because the three active sets are compact.

*A common norm maximizer with two active forms.* Let $P\ne0$ be $k$-homogeneous. Choose $z_0\in B_s$ and $j$ such that $|\ell_j(P(z_0))|=\|P\|$, using compactness. Homogeneity forces $z_0\in\partial B_s$; otherwise radial scaling would increase this positive value.

If at least two forms are active at $z_0$, keep it. If only $\ell_i$ is active, take a nonzero complex vector $w\in\ker\ell_i$. The set
$$
 D=\{t\in\mathbb C:z_0+tw\in B_s\}
$$
is compact and contains a disk about zero, since the other two constraints are strict at zero and the active form is constant along the line. The one-variable polynomial $t\mapsto\ell_j(P(z_0+tw))$ has modulus at most $\|P\|$ on $D$ and attains that value at zero. By the maximum-modulus principle it is constant on the disk, hence identically constant. At a boundary point $t_1$ of $D$, at least one of the remaining constraints becomes active; otherwise $t_1$ would be interior. Thus $z=z_0+t_1w$ satisfies $\|P(z)\|_s=\|P\|$ and has at least two active forms. Any two of the three forms are linearly independent.

*The lower bound.* At this $z$, every active form satisfies $|\ell_i(P(z))|\leq v(P)$ by (1). If forms 1 and 2 are active, then $\ell_3=s(\ell_1+\ell_2)$ yields $|\ell_3(P(z))|\leq2s\,v(P)$. If forms 1 and 3 are active, then $\ell_2=\ell_3/s-\ell_1$ yields $|\ell_2(P(z))|\leq(1+1/s)v(P)\leq2s\,v(P)$. The pair 2 and 3 is symmetric, and with all three active the bound is immediate. In every case
$$
 \|P\|=\|P(z)\|_s\leq2s\,v(P).
$$
This holds for $P=0$ as well, and proves the lower bound for all degrees.

*The upper bound.* Define $p(z)=(z_1-z_2)/2$ and $P_k(z)=p(z)^k y$, where $y$ was defined above. Since $|p(z)|\leq1$ on $B_s$, $\|y\|_s=1$, and $p(1,-1)=1$, the $k$-homogeneous polynomial $P_k$ has norm one. For $i=1,2$, $|\ell_i(P_k(z))|\leq1/(2s)$ throughout $B_s$. On the active set of form 3, $|z_1+z_2|=1/s$. The complex parallelogram identity gives
$$
 |z_1-z_2|^2+|z_1+z_2|^2
   =2(|z_1|^2+|z_2|^2)\leq4.
$$
Hence $|p(z)|\leq r_s$ there. As $\ell_3(y)=1$, we have $|\ell_3(P_k(z))|\leq r_s^k$ on that active set. Equation (1) gives
$$
 v(P_k)\leq\max\{1/(2s),r_s^k\},
$$
as required.

Finally $0<r_s<1$, and $k\geq K_s$ implies $r_s^k\leq1/(2s)$. For $s=1$, $r_s=\sqrt3/2$ and $(3/4)^5=243/1024<1/4$. This proves the claimed eventual equality, including $s=1$. $\square$

Given any $a\in(0,1/2]$, choose $s=1/(2a)$. Its index sequence is eventually equal to $a$. This proves the entire existential Problem 45 and the stated family of examples; it does not determine the set of all possible limits.

## Related Work

The numerical radius for holomorphic maps goes back to [Harris (1971)](https://doi.org/10.2307/2373743). The universal complex lower bound $n^{(k)}(X)\geq k^{-k/(k-1)}$ for $k\geq2$ is sharp as a bound across spaces; see [Choi et al. (2006), Theorem 2.3](https://doi.org/10.1017/S0013091502000810). It tends to zero as the degree increases. In the 2006 survey, the [published Example 8(c), p. 176](https://dmle.icmat.es/pdf/RACSAM_2006_100_01-02_11.pdf#page=22), gives bounds on $n^{(2)}(H)$ for a complex Hilbert space, whereas the [May 2006 arXiv preprint](https://arxiv.org/pdf/math/0605781v1#page=22) prints $n^{(k)}(H)$ in that formula. This distinction matters: for $H=\mathbb C^2$ with its Euclidean norm, the polynomial $P(z)=z_1^k e_2$ has norm one and numerical radius
$$
 \max_{0\leq t\leq1}t^k\sqrt{1-t^2}
       =\frac{k^{k/2}}{(k+1)^{(k+1)/2}}\longrightarrow0.
$$
The same test uses an orthonormal pair in every complex Hilbert space of dimension at least two. Kim's study of the indices of $\ell_p$ spaces also gives a degree-dependent upper bound of this kind [Kim (2016), Theorem 3.10](https://doi.org/10.2989/16073606.2015.1068236). Thus the Hilbert-space example in the published survey does not answer Problem 45.

The norming role of complex extreme points is classical. [Arenson (1981)](https://www.mathnet.ru/eng/znsl3948) identified the Choquet boundary of the polynomial algebra on a convex compact set with its complex extreme points. [Choi, Han and Lee (2007), Propositions 1.1 and 1.4](https://arxiv.org/pdf/0708.4068v1#page=3), give the corresponding finite-dimensional unit-ball boundary and its complex-face maximum-modulus principle. In the present geometry, a point is complex extreme exactly when its active forms span the dual space: a nonzero common kernel allows an entire sufficiently small complex disk, and an active form must be constant on every complex disk in the ball through the point. The proof above gives the requisite boundary reduction directly. It does not introduce a new general boundary principle.

[Lee (2008), Proposition 2.5 and Theorem 2.6](https://arxiv.org/pdf/0708.0055v1#page=4), explicitly relates his characterization of polynomial numerical index one to Problem 45, using strongly norm-attaining polynomials and extreme dual functionals. His [later work (2019)](https://doi.org/10.1155/2019/9080867) studies analytic and polynomial numerical indices of function algebras. Neither characterization gives the intermediate eventual values here. Kim's [renorming theorem (2016), Section 3](https://doi.org/10.4134/BKMS.2016.53.1.119), concerns a prescribed fixed order, rather than a single norm with an intermediate limit. [Falcó et al. (2020), Theorem 13 and Corollary 15](https://doi.org/10.1007/s00009-020-01597-1), give all-degree symmetric multilinear index one on lush spaces and a degree-dependent lower bound for homogeneous polynomial indices; the latter tends to zero. [Bertoloto and Santos (2025)](https://arxiv.org/abs/2512.20439v1) study a relative numerical index of a pair of spaces with respect to a specified norm-one polynomial, a different object.

The distinctive quantitative step here is to choose three complex-linear constraints with a uniform lower estimate from every spanning active pair and a polynomial whose numerical radius approaches, and eventually attains, that estimate. This gives a fixed norm and exact nonzero, nonunit limiting index.

## AI Usage

OpenAI Dot developed the construction and the mathematical proof.

## AI Reviewers

A separate OpenAI Dot agent independently checked the frozen proof, the precise published question and its preprint variant, and the related literature and scope. This is AI review, not human peer review or formal verification.

## References

1. V. Kadets, M. Martín and R. Payá. [Recent progress and open questions on the numerical index of Banach spaces](https://dmle.icmat.es/pdf/RACSAM_2006_100_01-02_11.pdf). *RACSAM*, 100(1–2):155–182, 2006. [arXiv:math/0605781v1](https://arxiv.org/abs/math/0605781v1).
2. Y. S. Choi, D. García, S. G. Kim and M. Maestre. The polynomial numerical index of a Banach space. *Proc. Edinburgh Math. Soc.*, 49:39–52, 2006. [doi:10.1017/S0013091502000810](https://doi.org/10.1017/S0013091502000810).
3. L. A. Harris. The numerical range of holomorphic functions in Banach spaces. *Amer. J. Math.*, 93:1005–1019, 1971. [doi:10.2307/2373743](https://doi.org/10.2307/2373743).
4. E. L. Arenson. [Gleason parts and Choquet boundary of a function algebra on a convex compactum](https://www.mathnet.ru/eng/znsl3948). *Zap. Nauchn. Sem. LOMI*, 113:204–207, 1981. English translation: *J. Soviet Math.*, 22(6):1832–1834, 1983.
5. Y. S. Choi, K. H. Han and H. J. Lee. Boundaries for algebras of holomorphic functions on Banach spaces. *Illinois J. Math.*, 51(3):883–896, 2007. [doi:10.1215/ijm/1258131108](https://doi.org/10.1215/ijm/1258131108); [arXiv:0708.4068v1](https://arxiv.org/abs/0708.4068v1).
6. H. J. Lee. Banach spaces with polynomial numerical index 1. *Bull. London Math. Soc.*, 40:193–198, 2008. [doi:10.1112/blms/bdm113](https://doi.org/10.1112/blms/bdm113); [arXiv:0708.0055v1](https://arxiv.org/abs/0708.0055v1).
7. H. J. Lee. Generalized numerical index of function algebras. *J. Function Spaces*, 2019:9080867, 2019. [doi:10.1155/2019/9080867](https://doi.org/10.1155/2019/9080867).
8. S. K. Kim. Some observations on the numerical index and the polynomial numerical index. *Bull. Korean Math. Soc.*, 53(1):119–126, 2016. [doi:10.4134/BKMS.2016.53.1.119](https://doi.org/10.4134/BKMS.2016.53.1.119).
9. S. G. Kim. Three kinds of numerical indices of a Banach space II. *Quaest. Math.*, 39(2):153–166, 2016. [doi:10.2989/16073606.2015.1068236](https://doi.org/10.2989/16073606.2015.1068236).
10. J. Falcó, D. García, S. K. Kim, H. J. Lee and M. Maestre. Polarization constant for the numerical radius. *Mediterr. J. Math.*, 17:153, 2020. [doi:10.1007/s00009-020-01597-1](https://doi.org/10.1007/s00009-020-01597-1).
11. F. J. Bertoloto and E. R. Santos. Polynomial numerical index with respect to a norm-one polynomial. Preprint, 2025. [arXiv:2512.20439v1](https://arxiv.org/abs/2512.20439v1).
