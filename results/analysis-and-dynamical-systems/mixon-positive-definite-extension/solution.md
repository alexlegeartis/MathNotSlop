# Positive-Definite Extension on Balls (2017) and Convex Domains

Alexey Kravatskiy  
[OpenSmallProblems](https://opensmallproblems.github.io/) · 15 December 2026

[PDF](note.pdf) · [LaTeX source](note.tex)

## Abstract

We classify the open symmetric convex neighborhoods in Euclidean space on which every partially positive-definite function extends to a globally positive-definite function. Only the whole space and slabs have this property. In every other case there is a smooth, positive-valued counterexample with strictly positive definite matrices at distinct local sites. In particular, the extension asked for by Mixon in 2017 can fail on a ball in every dimension at least two.

## The extension question

Let $U$ be an origin-symmetric neighborhood of $0$ in $\mathbb R^d$. A function $f:U\to\mathbb C$ is *partially positive definite* if $[f(x_i-x_j)]_{i,j=1}^n$ is positive semidefinite for every finite configuration with $x_i-x_j\in U$ for all $i,j$. The sites need not lie in a common translate of $U/2$. For a Euclidean unit ball, Mixon asked in 2017 whether this condition guarantees a positive-definite extension to $\mathbb R^d$ [4].

**Theorem 1.** An open origin-symmetric convex neighborhood $U\subseteq\mathbb R^d$ has the extension property for every partially positive-definite function if and only if $U=\mathbb R^d$ or $U=\{x:|\ell(x)|<a\}$ is a slab, with $\ell$ a nonzero linear functional and $a>0$. In the other cases a counterexample can be chosen real, smooth and positive-valued, with $f(0)=1$ and strictly positive definite matrices at distinct local sites.

**Corollary 2** (Mixon’s question, 2017). On the Euclidean unit ball, extension always exists in dimension one. In every dimension $d\ge2$ it can fail even under the regularity and strictness in Theorem 1.

Rudin’s square counterexample [5] and his extension theorem for radial functions on balls [6] address different cases. Sasvári [7, Theorems 4.2.5–4.2.8] gives the discrete box obstruction of Calderón and Pepinsky and the lattice smoothing argument for squares. Gomez [3] uses a Cayley-transformed Motzkin polynomial for a related approximation question on a square. Here we scale that polynomial so four corner frequencies vanish. This gives one certificate that works also for the exceptional hexagon in the planar reduction.

## A finite obstruction

Set $S=\{0,1,2\}^2$, $D=S-S$, and $E=D\setminus\{(2,2),(2,-2),(-2,2),(-2,-2)\}$.

**Lemma 3.** There is a real array $b$ on $D$, even in each coordinate, and a nonnegative trigonometric polynomial $P(z,w)=\sum_{k\in E}p_k z^{k_1}w^{k_2}$ on the two-torus such that

$$
[b_{u-v}]_{u,v\in S}\succeq0,\qquad
P(1,1)=0,\qquad p_0=\frac98,\qquad \sum_{k\in E}p_k b_k=-8.
$$

Indexed by absolute coordinates $0,1,2$, the array is $\displaystyle b=\begin{pmatrix}185&63&57\\63&-7&63\\57&63&185\end{pmatrix}$.

*Proof.* Define a moment functional $L$ on polynomials of bidegree at most $(4,4)$. An odd exponent in either variable gives moment zero, and

$$
\bigl[L(s^{2i}t^{2j})\bigr]_{0\le i,j\le2}
=\begin{pmatrix}1&4&36\\4&4&4\\36&4&64\end{pmatrix}.
$$

Then $L(|q|^2)\ge0$ for $q$ of bidegree at most $(2,2)$. In the monomial basis, the two mixed-parity blocks have all entries $4$, and the odd–odd block is $(4)$. In the even–even basis $1,s^2,t^2,s^2t^2$, the Schur complement of the first entry has eigenvalue $32$ on the antisymmetric coordinate and matrix $\left(\begin{smallmatrix}8&-12\sqrt2\\-12\sqrt2&48\end{smallmatrix}\right)$ on the remaining two, with positive determinant $96$.

The scaled Motzkin polynomial $M=s^4t^2+s^2t^4+8-6s^2t^2$ is nonnegative by AM–GM, whereas $L(M)=-8$. Put $z=(1+is)/(1-is)$, $w=(1+it)/(1-it)$, and define $P(-z,-w)=M/[(1+s^2)^2(1+t^2)^2]$. For $u=(z+z^{-1})/2$ and $v=(w+w^{-1})/2$, this gives

$$
\begin{aligned}
16P(z,w)={}&(1+u)^2(1-v^2)+(1-u^2)(1+v)^2\\
 &+8(1-u)^2(1-v)^2-6(1-u^2)(1-v^2).
\end{aligned}
$$

The $u^2v^2$ coefficient is $-1-1+8-6=0$, so the four corner frequencies are absent. Setting $u=v=1$ gives $P(1,1)=0$, and averaging over independent cosines $u,v$ gives $p_0=9/8$.

For $j=-2,\ldots,2$, let $A_j(s)=(1+is)^{2+j}(1-is)^{2-j}$ and put $b_k=(-1)^{k_1+k_2}L(A_{k_1}(s)A_{k_2}(t))$. The even parts of $A_0,A_{\pm1},A_{\pm2}$ are $1+2s^2+s^4,\ 1-s^4,\ 1-6s^2+s^4$, giving the stated table. For $Q(z,w)=\sum_{u\in S}a_u z^{u_1}w^{u_2}$, the quadratic form with entries $b_{u-v}$ is $L(|q|^2)$, where $q=(1-is)^2(1-it)^2Q(-z,-w)$ has bidegree at most $(2,2)$. Clearing the same denominators in $P(-z,-w)$ gives $\sum p_kb_k=L(M)$.

## The planar construction

**Lemma 4.** Every bounded open origin-symmetric convex neighborhood $V\subset\mathbb R^2$ admits linear coordinates with

$$
E\subset V,\qquad \overline V\subset(-3,3)^2.\tag{1}
$$

In these coordinates there is a smooth real function $\phi\ge1$ on $V$ whose local matrices at distinct sites are strictly positive definite and for which $\sum_{k\in E}p_k\phi(k)=-55/8$.

*Proof.* Stromquist’s planar Banach–Mazur theorem [8] gives distance strictly below $3/2$ to a parallelogram except for the affine-regular hexagon. In the nonexceptional case this gives a centered parallelogram $C$ with $C\subseteq\overline V\subseteq\lambda C$, $\lambda<3/2$. Shrink $C$ slightly so $C\subset V$ while retaining $\lambda<3/2$, then map $C$ to $[-2,2]^2$. For an affine-regular hexagon use the coordinates

$$
V=\{(x,y):\max(|x|,(|x|+\sqrt3\,|y|)/2)<12/5\}.
$$

The coordinate maxima are $12/5$ and $24/(5\sqrt3)$, both below $3$. The gauge on $E$ is at most $1/2+\sqrt3<12/5$. This proves (1).

Choose a nonzero, smooth, nonnegative even bump $\psi$ supported in $B(0,\delta)$, where $2\delta<1/2$ and $V+B(0,2\delta)\subset(-3,3)^2$. Put $\eta=(\psi*\widetilde\psi)/\|\psi\|_2^2$, with $\widetilde\psi(x)=\overline{\psi(-x)}$, and

$$
\phi(x)=8+\eta(x)+\sum_{k\in D}b_k\,\eta(x-k).
$$

The shifted bumps have disjoint supports, $0\le\eta\le1$, and $\min b_k=-7$; thus $\phi\ge1$.

For local sites $x_i$ and complex coefficients $a_i$, set $g=\sum_i a_i\psi(\cdot-x_i)$. Its support differences lie in $(-3,3)^2$. On any fiber $u+\mathbb Z^2$, with $u\in[0,1)^2$, the nonzero indices of $g(u+z)$ therefore have coordinate ranges at most $2$ and fit in a translate of $S$. Partitioning the convolution integral into lattice cells, the contribution of the shifted bumps to the quadratic form is

$$
\frac{\sum_{k\in D}b_k(g*\widetilde g)(k)}{\|\psi\|_2^2}
 =\frac{1}{\|\psi\|_2^2}\int_{[0,1)^2}\sum_{z,z'\in\mathbb Z^2}
    b_{z-z'}g(u+z)\overline{g(u+z')}\,du\ \ge0.
$$

Here $b=0$ off $D$, and Lemma 3 applies to each fiber. The term $\eta$ itself makes the matrices strictly positive definite at distinct sites, since $\widehat\eta>0$ near $0$ and no nonzero exponential polynomial with distinct sites vanishes on an open set. Finally $\phi(k)=8+b_k+\mathbf1_{\{k=0\}}$ on $E$, so the pairing is $8P(1,1)-8+9/8=-55/8$.

## Proof of the classification

A slab has the extension property by Bakonyi and Timotin [1, Corollary 3.2]: use the interval in one real coordinate and the additive group in the other coordinates. The theorem applies to these groups with the discrete topology, so no initial continuity is required. If the local data are continuous, an extension is continuous by the two-point estimate below. The whole space requires no extension.

For the converse let $K=\overline U$ and let $W$ be its recession cone, the vectors $v$ with $K+[0,\infty)v\subseteq K$. Symmetry makes $W$ a linear subspace, and $U=U+W$ by taking interiors in $K=K+W$. The section $K\cap W^\perp$ is bounded. Otherwise a limiting normalized direction of points escaping to infinity in this section is a nonzero recession vector there, by taking limits of segments from any fixed point. Since $K=(K\cap W^\perp)+W$, this vector would also belong to $W$. Quotient dimensions zero and one give the whole space and a slab. In the remaining cases there is a surjective linear map $T:\mathbb R^d\to\mathbb R^2$ with $V=T(U)$ open, bounded, convex and origin-symmetric. Use the coordinates and $\phi$ of Lemma 4.

The function $f_\varepsilon(x)=\phi(Tx)+\varepsilon e^{-|x|^2}$ is partially positive definite on $U$; the Gaussian makes the matrices strict at distinct sites. Suppose $H$ is a globally positive-definite extension. Fix a linear right inverse $J$ of $T$, and for each $k\in E$ fix $x_k\in U$ with $Tx_k=k$. Then $v_k=Jk-x_k$ lies in $\ker T$. Choose $m\ge1$ so $v_k/m\in U$. By Cauchy–Schwarz in the Gram representation of $H$,

$$
|H(x+y)-H(x)|^2\le 2H(0)\bigl(H(0)-\Re H(y)\bigr).
$$

Telescope in $m$ increments of $v_k/m$, using $H(0)-\Re H(v_k/m)=\varepsilon(1-e^{-|v_k|^2/m^2})\le\varepsilon|v_k|^2/m^2$. Since $|H(x_k)-\phi(k)|\le\varepsilon$, this gives

$$
|H(Jk)-\phi(k)|\le\varepsilon+\sqrt{2H(0)\varepsilon}\,|v_k|.
$$

The sequence $k\mapsto H(Jk)$ is positive definite on $\mathbb Z^2$ and pairs nonnegatively with $P$ by Herglotz’s theorem. But $E$ is finite, $H(0)=\phi(0)+\varepsilon$, and the last estimate forces the pairing to remain negative for sufficiently small $\varepsilon>0$, by Lemma 4. This contradiction proves nonextendibility. Divide by $f_\varepsilon(0)$ to normalize. Theorem 1 and Corollary 2 follow.

### A separate route to the ball case

Eriksson’s discrete certificate [2, Theorem 4] also implies a negative answer for the disk by the same fiber argument. His support $D_6=\{(i,j):|i|,|j|\le5,\ |i|+|j|\le8\}$ is the lattice intersection of the disk of radius $59/10$. A lattice clique with differences in $D_6$ fits in a $6\times6$ grid and omits at least four vertices: the forbidden pairs $(0,0),(5,4)$; $(0,1),(5,5)$; $(0,5),(5,1)$; and $(0,4),(5,0)$ are disjoint. Thus $32\delta_0-\mathbf1_{D_6}$ has nonnegative clique forms but pairs negatively with Eriksson’s nonnegative trigonometric polynomial, whose constant coefficient is $1$ and whose coefficient sum exceeds $32$. A bump of support radius below $1/100$ transfers the obstruction to the disk, since the next lattice norm is $6$. Pullback by a coordinate projection gives the same obstruction in higher dimensions. The classification does not use this certificate.

## AI Usage

OpenAI Dot was used for the mathematical derivation, proof checking, exact arithmetic checks of the finite certificate, and manuscript preparation.

## References

1. M. Bakonyi and D. Timotin, *Extensions of positive definite functions on amenable groups*, Canad. Math. Bull. 54 (2011), 3–11. [doi:10.4153/CMB-2010-081-0](https://doi.org/10.4153/CMB-2010-081-0).
2. L. Eriksson, *Anisotropic Delsarte separation for the regular octagon, all-dimensions discrete Turán equality for radius-2 Lee balls, and certified sublattice Turán bounds*, [AIRR preprint, v1](https://airr.science/papers/ARR-2026-5NDWACFBKS97ES1R/versions/v1/), 2026.
3. E. Gomez, Answer to “Approximation of entire functions,” [MathOverflow](https://mathoverflow.net/questions/515407/approximation-of-entire-functions), 23 September 2026.
4. D. G. Mixon, *Does every locally positive-definite function have a positive-definite extension?*, [MathOverflow](https://mathoverflow.net/questions/272061/does-every-locally-positive-definite-function-have-a-positive-definite-extension), 13 June 2017.
5. W. Rudin, *The extension problem for positive-definite functions*, Illinois J. Math. 7 (1963), 532–539.
6. W. Rudin, *An extension theorem for positive-definite functions*, Duke Math. J. 37 (1970), 49–53.
7. Z. Sasvári, *Multivariate Characteristic and Correlation Functions*, De Gruyter, 2013. [doi:10.1515/9783110223996](https://doi.org/10.1515/9783110223996).
8. W. Stromquist, *The maximum distance between two-dimensional Banach spaces*, Math. Scand. 48 (1981), 205–225. [doi:10.7146/math.scand.a-11912](https://doi.org/10.7146/math.scand.a-11912).
