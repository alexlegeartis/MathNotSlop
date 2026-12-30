# Mean affine surface area of projections: an elementary spectral formula (2010)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

For a convex body $K\subset\mathbb R^n$, Reitzner ([*Affine invariant notions of surface area*, 2010](https://publications.mfo.de/bitstream/handle/mfo/3162/OWR_2010_04.pdf?isAllowed=y&sequence=1#page=10), p. 150, second open-question bullet) considered

$$
\Phi_i(K)=\int_{G(n,i)}\Omega_i(K|E)\,dE,
$$

where $\Omega_i(K|E)$ is the affine surface area of the orthogonal projection onto the $i$-dimensional Euclidean subspace $E$. This is an upper semicontinuous, translation- and rotation-invariant valuation vanishing on polytopes. Reitzner asked whether $\Phi$ could be determined more explicitly.

We work in the classical dimensions $2\le i\le n$, with invariant probability on the Grassmannian and unnormalized usual spherical surface measure. The spectral representation follows from classical curvature and matrix-function identities; our evaluation uses finite polynomial coefficients involving only factorials and supplies an integrated truncation error for arbitrary convex bodies.

## The formula

Put $m=n-1$, $r=i-1$, $\alpha=i/(i+1)$, and let $s_d$ be the surface area of the unit sphere $S^{d-1}$. The homogeneous support function $h_K$ has an Alexandrov second derivative in almost every direction $u\in S^{n-1}$. Denote the restriction of $D^2h_K(u)$ to $u^\perp$ by $A(u)$ and its nonnegative eigenvalues by $\lambda_1(u),\ldots,\lambda_m(u)$. Set

$$
L=L(\lambda)=e_r(\lambda)=\sum_{|J|=r}\prod_{a\in J}\lambda_a.
$$

Let $X=(x_{ab})$ be an $m\times r$ matrix of formal variables. Define a linear operation $\mathcal W$, leaving coefficients in $\lambda$ unchanged, on monomials by

$$
\mathcal W\left(\prod_{a,b}x_{ab}^{\nu_{ab}}\right)
=\prod_{a,b}w(\nu_{ab}),\qquad
w(2k)=\frac{(2k)!}{2^k k!},\quad w(2k+1)=0.
$$

For integers $j\ge0$, let

$$
M_j(\lambda)=
\frac{\mathcal W\left(\det(X^\top\operatorname{diag}(\lambda)X)^j\right)}
{2^{rj}\prod_{b=1}^{r}((m-b+1)/2)_j},
\tag{1}
$$

where $(a)_j=a(a+1)\cdots(a+j-1)$ and $(a)_0=1$. If $L>0$, set $c_k=(-1)^{k+1}\binom{\alpha}{k}$ and

$$
F_N(\lambda)=L^\alpha\left[
1-\sum_{k=1}^N c_k
\sum_{j=0}^k(-1)^j\binom{k}{j}\frac{M_j(\lambda)}{L^j}
\right],\qquad N\ge0.
\tag{2}
$$

If $L=0$, define $F_N=0$.

**Theorem.** For every convex body $K$ and $2\le i\le n$, the functions $F_N$ decrease pointwise to a nonnegative function $F$ and

$$
\boxed{\Phi_i(K)=\frac{s_i}{s_n}
\int_{S^{n-1}}F(\lambda(u))\,d\sigma_n(u).}
\tag{3}
$$

Here $\sigma_n$ is spherical surface measure. For every $N\ge0$,

$$
0\le F_N-F\le L^\alpha(N+1)^{-\alpha}.
\tag{4}
$$

In particular, if $K$ lies in a ball of radius $R$, then

$$
0\le \frac{s_i}{s_n}\int_{S^{n-1}}F_N(\lambda(u))\,d\sigma_n(u)-\Phi_i(K)
\le \frac{s_i\binom mr^\alpha R^{r\alpha}}{(N+1)^\alpha}.
\tag{5}
$$

All these integrals are finite. The formula requires only the ambient Hessian eigenvalues, with no remaining integration over subspaces or evaluation of projected affine surface areas.

## Proof

### Reduction to a compressed Hessian

The classical general-body representation in dimension $d\ge2$ is

$$
\Omega_d(C)=\int_{S^{d-1}}D_{d-1}(h_C)(v)^{d/(d+1)}\,d\sigma_d(v),
\tag{6}
$$

where $D_{d-1}$ is the sum of principal minors of order $d-1$ of the Alexandrov Hessian of the homogeneous support function. It is the density of the absolutely continuous part of the ordinary area measure of order $d-1$. See Leichtweiß (1986), Hug (1996) and Schneider (2014), [author manuscript](https://home.mathematik.uni-freiburg.de/rschnei/Aff.surf.ell.type.pdf#page=4), pp. 4–5, Eqs. (3), (5). By homogeneity, the Hessian annihilates the radial direction: this follows by expanding $h_C((1+t)v+sw)=(1+t)h_C(v+s w/(1+t))$. Consequently $D_{d-1}$ is the determinant of its restriction to $v^\perp$.

By Alexandrov's theorem, the ambient support function has a second-order expansion almost everywhere. Existence of this expansion is invariant along positive rays by homogeneity, so polar integration gives a full spherical measure set of directions. At such a direction $u$ in a subspace $E$, restriction of the expansion to $E$ is valid and $h_{K|E}=h_K|_E$. The Hessian on $E\cap u^\perp$ is the compression $U^\top A(u)U$, where the columns of $U$ are an orthonormal basis of this $(i-1)$-plane. The smooth version of this compression also appears in Howard and Hug, [arXiv:math/0408028v1](https://arxiv.org/pdf/math/0408028v1#page=8), p. 8, Eq. (3.6) and following display.

On the flag space $(E,u)$ with $E\in G(n,i)$ and $u\in E\cap S^{n-1}$, the invariant probability has two disintegrations. One first chooses $E$ uniformly and then $u$ uniformly on its sphere. The other first chooses $u$ uniformly on $S^{n-1}$, then an invariant $(i-1)$-plane in $u^\perp$. Both distributions are pushforwards of Haar probability on the orthogonal group. Thus the exceptional ambient directions are flag-null. Equation (6) and Tonelli's theorem give

$$
\Phi_i(K)=\frac{s_i}{s_n}\int_{S^{n-1}}
\mathbb E_U\left[\det(U^\top A(u)U)^\alpha\right]\,d\sigma_n(u),
\tag{7}
$$

where the columns of $U$ form a Haar orthonormal $r$-frame in $\mathbb R^m$. The determinant is independent of choice of frame over the same subspace. All quantities are measurable: the second-order derivative is obtained from difference quotients on its set of existence, and the eigenvalues are continuous functions of the matrix. This uses the general-body representation directly, not continuity of affine area under smooth approximation.

### Determinant moments by a finite coefficient rule

Fix $A=\operatorname{diag}(\lambda)$ using rotational invariance and let $Z=\det(U^\top AU)$. Cauchy–Binet gives

$$
Z=\sum_{|J|=r}\left(\prod_{a\in J}\lambda_a\right)\det(U_J)^2,
\qquad
\sum_{|J|=r}\det(U_J)^2=\det(U^\top U)=1.
$$

The weights are nonnegative and have equal expected values by row-permutation symmetry. Hence

$$
0\le Z\le L,\qquad \mathbb EZ=\frac{L}{\binom mr}.
\tag{8}
$$

Let $G$ be an $m\times r$ matrix of independent standard normal variables. It has full column rank almost surely. Its polar decomposition is $G=UW^{1/2}$ with $W=G^\top G$. By left orthogonal invariance, the conditional distribution of $U$ given $W$ is invariant under the transitive orthogonal action on orthonormal frames; thus $U$ is Haar distributed and independent of $W$. Therefore

$$
\mathbb E\det(G^\top A G)^j=\mathbb EZ^j\,\mathbb E\det(W)^j.
\tag{9}
$$

The left side is computed by expanding a finite polynomial and using independent one-dimensional Gaussian moments, precisely the operation $\mathcal W$ in (1).

Gram–Schmidt expresses $\det(W)$ as the product of squared lengths of the successive orthogonal residuals of the columns of $G$. These are independent chi-square variables with $m,m-1,\ldots,m-r+1$ degrees of freedom: conditionally on the preceding columns, the next Gaussian projected onto their orthogonal complement has that fixed isotropic distribution. Since $\mathbb E(\chi_d^2)^j=2^j(d/2)_j$,

$$
\mathbb E\det(W)^j=2^{rj}\prod_{b=1}^r((m-b+1)/2)_j.
$$

These classical Gaussian polar and Gram–Schmidt identities, together with (9), prove $M_j=\mathbb EZ^j$, including $j=0$.

### The series and its integrated error

For $L=0$, (8) gives $Z=0$. Otherwise put $x=1-Z/L\in[0,1]$. Since $0<\alpha<1$,

$$
(1-x)^\alpha=1-\sum_{k=1}^\infty c_k x^k
$$

with $c_k>0$ and $\sum c_k=1$; the identity at $x=1$ follows by monotone convergence. Expressing $\mathbb E x^k$ using the moments $M_j$ gives exactly (2). In particular $F=\mathbb EZ^\alpha$. The partial sums decrease and

$$
0\le F_N-F\le L^\alpha\sum_{k>N}c_k
=L^\alpha(-1)^N\binom{\alpha-1}{N}.
$$

The last coefficient equals $\prod_{a=1}^N(1-\alpha/a)\le(N+1)^{-\alpha}$ by $\log(1-y)\le-y$ and $\sum_{a=1}^N1/a\ge\log(N+1)$. The empty product covers $N=0$. This proves (4).

For integrability, repeat the flag calculation with exponent $1$ in place of $\alpha$. The Hessian determinant is now the density of the absolutely continuous ordinary area measure of the projected body. From (8),

$$
\frac{s_i}{s_n\binom mr}\int_{S^{n-1}}L\,d\sigma_n
=\int_{G(n,i)}S_{i-1}^{\mathrm{ac}}(K|E,S^{i-1})\,dE
\le s_iR^r.
$$

Indeed the absolutely continuous mass does not exceed total surface area, which is monotone under inclusion by Cauchy's projection formula. Each projection lies in an $i$-ball of radius $R$. Jensen's inequality for $\sigma_n/s_n$ gives

$$
\int_{S^{n-1}} L^\alpha\,d\sigma_n\le s_n\binom mr^\alpha R^{r\alpha}.
$$

Integration of (4) proves (5), which together with (7) proves (3). $\square$

For $i=n$, the compressed determinant is deterministic and the formula reduces to the usual affine surface area. For a ball of radius $R$ all eigenvalues are $R$, giving $s_iR^{r\alpha}$. For a polytope, the support Hessian is zero almost everywhere and the formula gives zero.

If lower-dimensional compact convex sets are admitted, extend affine area by zero on sets of smaller affine dimension than their ambient space. For affine dimension $q\ge i$, almost every projection is full-dimensional by generic rank, so the same argument applies. For $q<i$, the Hessian has rank at most $q-1$ almost everywhere if $q\ge1$: after subtracting a linear function, the support function depends only on the $q$-dimensional span and its Hessian there annihilates the radial direction. For a point the Hessian is zero. Thus both sides of (3) vanish also in this case.

## Related Work

[Hug, Rataj and Weil (2013)](https://arxiv.org/pdf/1112.0955v3#page=6) give flag-measure representations of ordinary projected area measures. [Goodey et al. (2017)](https://arxiv.org/abs/1502.06747) study ordinary projection-volume functions. The present functional involves a fractional power of the projected density instead.

The angular average in (7) itself belongs to classical matrix-function theory; see Muirhead (1982), Chapters 2 and 7, and NIST DLMF [§35.4](https://dlmf.nist.gov/35.4), [§35.8](https://dlmf.nist.gov/35.8). For $r<m$ and the rectangular partition $\kappa=(j,\ldots,j,0,\ldots,0)$ having its first $r$ entries equal to $j$, DLMF Eq. 35.4.3 gives directly

$$
M_j=\frac{Z_\kappa(A)}{Z_\kappa(I_m)}
$$

in terms of the zonal polynomial $Z_\kappa$. More generally, suppose $A$ is positive definite and $t>\lambda_{\max}(A)$. Put $B=I_m-A/t$. The determinant identity (DLMF Eq. 35.8.3) and zonal mean-value formula (Eqs. 35.4.2, 35.4.7) give

$$
\begin{aligned}
\mathbb E\det(U^\top A U)^\alpha
 &=t^{r\alpha}\mathbb E\,{}_1F_0(-\alpha;U^\top BU)\\
 &=t^{r\alpha}{}_2F_1(-\alpha,r/2;m/2;B).
\end{aligned}
$$

In fact the mean of each zonal polynomial of the compressed $B$ is its value on $B$ times $Z_\kappa(I_r)/Z_\kappa(I_m)=[r/2]_\kappa/[m/2]_\kappa$, with zero for partitions of length greater than $r$. Brackets denote the classical partitional shifted factorial. The series can be averaged uniformly: $U^\top BU$ has spectrum in $[0,\rho]$ for $\rho=\lVert B\rVert<1$, and the absolute series is majorized by the corresponding absolute zonal series at $\rho I_r$ using Eq. 35.4.3. The singular case follows by continuity from $A+\varepsilon I_m$.

Accordingly the angular moments and the special-function expression are not new identities. The contribution of (1)–(5) is an elementary evaluation of Reitzner's geometric functional with finite factorial coefficients, uniform control of the scalar expansion even at singular Hessians, and the resulting radius-only integrated error. This addresses the second open-question bullet on p. 150; the neighboring Steiner and affine kinematic questions are not treated here.

## References

See [refs.bib](refs.bib) for the full bibliography and persistent source links.

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

An independent OpenAI Dot researcher verified the mathematical proof, the exact source question and the related literature within the stated scope. No formalization or human review is claimed.
