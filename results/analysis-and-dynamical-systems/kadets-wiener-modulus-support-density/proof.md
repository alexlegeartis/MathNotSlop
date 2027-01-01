# Density of modulus support functionals for the Kadets moment body (2019)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 22 December 2026; revised 1 January 2027.

## Abstract

We prove that the modulus support functionals of the particular closed convex moment body considered by Kadets, López, Martín and Werner (2019) are norm dense in the dual of complex $c_0$. We construct holomorphic disk self-maps fixing zero and approaching the identity in the Wiener norm, yet equal to one on small sets carrying Rajchman probabilities. Composing with an arbitrary polynomial yields actual modulus attainment on that moment body. The general question for closed bounded convex subsets of complex $c_0$ is not addressed.

For $z$ in the open unit disk $\mathbb D$, write $\phi_z=(z^n)_{n\ge1}\in c_0(\mathbb C)$, and let

$$
S=\overline{\operatorname{conv}}\{\phi_z:z\in\mathbb D\}
$$

in the supremum norm. Identify $c_0^*$ with $\ell_1(\mathbb C)$ by the complex linear pairing $b(x)=\sum_{n\ge1}b_nx_n$. A nonzero $b$ is a modulus support functional of $S$ if there is $y\in S$ with $|b(y)|=\sup_{x\in S}|b(x)|$. Kadets, López, Martín and Werner pose the following problem:

> Are the modulus support functionals for $S$ dense in $c_0^*$?
>
> [Kadets, López, Martín and Werner (2019), Problem 5.1, p. 23](https://arxiv.org/pdf/1905.08272v2#page=23) of [4]; published as Problem 13.50 (2020).

Golinskii and Kadets [2, Theorems 3.3 and 4.1, Remarks 4.2–4.3] obtained nonzero modulus support functionals using Rajchman Cantor measures and weak peak functions. They also gave a normalization at zero and a composition construction, but explicitly left density open. We construct maps that are not merely weak peaks but approach the identity in the absolute coefficient norm. This gives density for the particular set $S$, not for every closed bounded convex subset of complex $c_0$.

**Theorem 1**. *The modulus support functionals of $S$ are norm dense in $\ell_1(\mathbb C)$. Moreover, for every $\varepsilon>0$ there is a function $G$, holomorphic on $\mathbb D$ and continuous on $\overline{\mathbb D}$, vanishing at zero and with absolutely summable Taylor coefficients, such that $\|G-\mathrm{id}\|_A<\varepsilon$, $|G|<1$ on $\mathbb D$, and $|G|\le1$ on $\overline{\mathbb D}$. Here $\|\cdot\|_A$ is the sum of absolute Taylor coefficients. The function $G$ equals one on a nonempty compact subset of the unit circle carrying a Rajchman probability, meaning a probability whose Fourier coefficients tend to zero.*

*Proof.* Write $P_b(z)=\sum_{n\ge1}b_nz^n$ and $\|P_b\|_{A}=\sum_{n\ge1}|b_n|$. Convexity, continuity of the pairing and radial continuity of an absolutely convergent power series give

$$
\sup_{x\in S}|b(x)|=\sup_{|z|<1}|P_b(z)|=\max_{|z|\le1}|P_b(z)|.
$$

We will construct holomorphic self-maps $G$ of $\mathbb D$ that vanish at zero, converge to the identity in this coefficient norm, and equal $1$ on compact sets supporting Rajchman probabilities (probabilities whose Fourier coefficients tend to zero). The point of the last property is that the moments of such a probability give an actual point of $S$. Closeness in the coefficient norm, rather than only uniform closeness, lets us approximate arbitrary elements of $\ell_1$ by composing polynomials with these maps.

### Small Cantor sets and their Cauchy transforms

Fix

$$
a=\tfrac34,\qquad \alpha=\tfrac1{16},\qquad \nu=a-\alpha=\tfrac{11}{16},
 \qquad \beta=a-2\alpha=\tfrac58>\tfrac12.
$$

Use an equal-weight Cantor probability $\sigma$ on a translated constant-ratio Cantor set $E_0\subset[-1/2,1/2]$, with ratio $\lambda=2/131073<2^{-16}$. In particular $\lambda^{-1}$ is not an integer. Salem's theorem, as stated in [5, §2], gives real-frequency decay since $\lambda^{-1}$ is a rational noninteger and hence not a Pisot number:

$$
\int e^{itx}\,d\sigma(x)\longrightarrow0\quad(t\to+\infty).
$$

Golinskii and Kadets [2, §4] use the rational-ratio Cantor result of Bari. For this rational ratio we give the elementary real-frequency argument: the modulus of the characteristic function of the Bernoulli expansion with ratio $\lambda$ is $\prod_{j\ge0}|\cos(\pi T\lambda^j)|$, where $T$ is a fixed positive multiple of $t$. If the product stayed bounded below along $T_i\to\infty$, the inequality $|\cos(\pi s)|\le e^{-2\operatorname{dist}(s,\mathbb Z)^2}$ would bound all the sums of squared distances uniformly. Choose $k_i\to\infty$ with $T_i\lambda^{k_i}\in[1,1/\lambda]$ and pass to a subsequence converging there to $T_*>0$. Passing the bound to the limit on each finite backwards index interval gives $\sum_{n\ge0}\operatorname{dist}(T_*\lambda^{-n},\mathbb Z)^2<\infty$. Write $\lambda^{-1}=A/B$ in lowest terms with $B>1$, and let $m_n$ be nearest integers to $T_*\lambda^{-n}$. The integers $Bm_{n+1}-Am_n$ tend to zero and hence eventually vanish, forcing $B^k\mid m_N$ for every $k\ge1$ and some fixed large $N$. This contradicts $m_N>0$. Translating the measure does not change the modulus of its characteristic function.

For completeness, the lower mass estimate needed below is immediate from the cylinders. Each cylinder at depth $k$ has length $\lambda^k$ and mass $2^{-k}$. For $x\in E_0$ and $0<r\le1$, take the least $k\ge0$ with $\lambda^k\le r$. Its cylinder containing $x$ lies in $[x-r,x+r]$. For $k\ge1$, putting $d=\log2/\log(1/\lambda)<\alpha$ gives $2^{-k}=(\lambda^k)^d>(\lambda r)^d\ge\tfrac12 r^\alpha$; the case $k=0$ also satisfies the bound. Thus

$$
\sigma([x-r,x+r])\ge L_0r^\alpha
$$

for a fixed $L_0>0$.

Let $0<\delta\le1/10$. Push $\sigma$ to $\mathbb T$ by $x\mapsto e^{i\delta x}$, obtaining $\mu_\delta$ supported on the compact nonempty set $E_\delta=e^{i\delta E_0}$. This set lies in $|\zeta-1|\le\delta$. Its positive moments are the preceding real-frequency characteristic function at $t=n\delta$, hence tend to zero; its negative moments are their conjugates. Since $|e^{i\delta x}-e^{i\delta y}|\le\delta |x-y|$, for $u=e^{i\delta x}\in E_\delta$ and $0<r\le4\delta$ the image of the real ball of radius $r/(4\delta)$ about $x$ lies in the chord ball of radius $r$ about $u$. Consequently

$$
\mu_\delta\{\zeta:|\zeta-u|\le r\}\ge L(r/\delta)^\alpha,
 \qquad L=4^{-\alpha}L_0. \tag{1}
$$

In particular the lower mass constant is independent of $\delta$. No upper mass or tube-volume estimate is needed.

For $z$ in the closed disk outside $E_\delta$, define

$$
H(z)=\int(1-z\bar\zeta)^{-a}\,d\mu_\delta(\zeta)
$$

with the principal power. This is a fractional Cauchy transform [3, Chapter 1], holomorphic in the open disk: on each smaller disk the kernel and its derivative in $z$ are uniformly bounded, so differentiation under the integral is justified. Put $r(z)=\operatorname{dist}(z,E_\delta)$. For $|z|\le1$ and $z\ne\zeta\in\mathbb T$, $1-z\bar\zeta$ has positive real part and modulus $|z-\zeta|$. With $\kappa=\cos(3\pi/8)>0$ this gives

$$
\Re H(z)\ge\kappa\int|z-\zeta|^{-a}d\mu_\delta(\zeta)
 \ge \kappa |H(z)|,\qquad |H(z)|\le r(z)^{-a}. \tag{2}
$$

The lower bound from (1) is especially useful near the support. A nearest $u\in E_\delta$ to $z$ exists by compactness, and $|z-\zeta|\le2r(z)$ when $|\zeta-u|\le r(z)$. For $0<r(z)\le4\delta$, therefore,

$$
|H(z)|\ge L_1\delta^{-\alpha}r(z)^{-\nu},
 \qquad L_1=\kappa\,2^{-a}L>0. \tag{3}
$$

A simple estimate for differences will suffice: if $z,w$ are off $E_\delta$, $0<R\le r(z)$ and $h=|z-w|\le R/2$, the kernel arguments along the segment between $z,w$ have modulus at least $R/2$, and positive real part for every $\zeta$ in the support. The derivative of the principal power is bounded by $a(R/2)^{-a-1}\le4R^{-a-1}$. The mean-value estimate and integration give

$$
|H(z)-H(w)|\le4hR^{-a-1}. \tag{4}
$$

### A Cayley map close to the identity in Hölder norm

Set $c=\delta^\alpha$, $x_z=1-z$, $A_z=cH(z)$, $M_z=A_zx_z$, and $D_z=2+M_z$, off $E_\delta$. Define

$$
v(z)=\begin{cases}2x_z/D_z,&z\notin E_\delta,\\0,&z\in E_\delta,\end{cases}
 \quad g(z)=1-v(z),\quad d(z)=g(z)-z=x_z-v(z).
$$

Unlike a peak function built only to attain a value at the support, the Cayley formula compares directly with the identity: when $A_z=0$, it reduces to $g(z)=z$. The sector condition (2) ensures the new map stays in the disk.

Indeed, if $x_z\ne0$, then $\Re(2/x_z)\ge0$ on the closed disk and $\Re A_z\ge\kappa |A_z|$. For any complex $u,w$ satisfying $\Re u\ge0$, $\Re w\ge\kappa |w|$, we have $\kappa|w|\le |u+w|$ and $|u|\le |u+w|+|w|$. Hence $\kappa(|u|+|w|)\le(\kappa+2)|u+w|$. Multiplying by $|x_z|$, and also checking $x_z=0$ directly, yields

$$
2+|M_z|\le K|D_z|,\qquad K=(\kappa+2)/\kappa. \tag{5}
$$

In particular $D_z\ne0$. Since $\Re A_z\ge0$, the identity

$$
|2+A_zx_z|^2-|2+(A_z-2)x_z|^2
 =4(1-|z|^2)+4\Re A_z\,|x_z|^2
$$

shows $|g(z)|\le1$, strictly for $|z|<1$. This handles $z\notin E_\delta$; on $E_\delta$ we defined $g=1$. The formula also gives $g(1)=1$ whether or not $1$ is in the support, and $g$ is holomorphic inside $\mathbb D$.

From (5), $|v(z)|\le K|x_z|$ everywhere, and $|A_zv(z)|\le2K$ off $E_\delta$. In the near zone, $|x_z|\le3\delta$, one has $r(z)\le4\delta$, so (3) and $c=\delta^\alpha$ imply

$$
|v(z)|\le B\,r(z)^\nu,\qquad B=2K/L_1. \tag{6}
$$

The inequality remains true on $E_\delta$ by definition.

We next show that $d=g-\mathrm{id}$ has small Hölder norm of order $\beta$ on the *whole closed disk*, with all constants independent of $\delta$. This is why the exponents were chosen with $\nu=\alpha+\beta$ and $2\nu-a=\beta>1/2$.

If $z,w$ both belong to the near zone, put $h=|z-w|$, and suppose $h>0$. If $h>r(z)/2$, both $r(z)$ and $r(w)$ are at most $3h$, because the distance to the set is 1-Lipschitz. They are also at most $4\delta$. By (6),

$$
|v(z)-v(w)|\le B(r(z)^\nu+r(w)^\nu)
 \le 2B(4\delta)^\alpha(3h)^\beta.
$$

This covers points on $E_\delta$ as well.

Otherwise $h\le r(z)/2$ and both points are off $E_\delta$. The identity

$$
v(z)-v(w)=
 \frac{4(x_z-x_w)+2x_zx_w(A_w-A_z)}{D_zD_w}
$$

bounds the first term by $K^2h$, using (5). By (6), $|x_z/D_z|=|v(z)|/2\le(B/2)r(z)^\nu$, likewise at $w$. Since $r(w)\le2r(z)$, (4) gives an upper bound $4B^2c\,h\,r(z)^{2\nu-a-1}=4B^2c\,h\,r(z)^{\beta-1}$ on the second term, using $2^\nu\le2$. This is at most $4B^2c h^\beta$, because $h\le r(z)$ and $\beta<1$. In either near-zone case, $h\le6\delta$ and $1-\beta>\alpha$, so $h\le6c h^\beta$. Adding the difference of $x_z,x_w$ gives

$$
|d(z)-d(w)|\le C_N c h^\beta,\quad
 C_N=6+6K^2+4B^2+24B. \tag{7}
$$

If both points are in the far zone, $|x_z|,|x_w|\ge2\delta$, they are off $E_\delta$, and $r(z)\ge|x_z|/2$. With $s=|x_z|\le2$, (2) gives $|H(z)|\le2s^{-a}$, so $|M_z|\le4c$. Writing $d(z)=x_z M_z/D_z$, (5) gives

$$
|M_z/D_z|\le2Kc,\qquad |d(z)|\le2Kc|x_z|. \tag{8}
$$

If $h\le s/4$, then $|x_w|\le2s$. Applying (4) with $R=s/2$ yields $|H(z)-H(w)|\le16h s^{-a-1}$. The product difference is therefore

$$
|M_z-M_w| \le c\big(2s^{-a}h+2s\cdot16h s^{-a-1}\big)=34c h s^{-a}.
$$

The ratio identity

$$
\frac{M_z}{D_z}-\frac{M_w}{D_w}=\frac{2(M_z-M_w)}{D_zD_w}
$$

and (5) bound this difference by $(K^2/2)|M_z-M_w|$. Expanding the difference of $x_zM_z/D_z$ and $x_wM_w/D_w$, and using $s^{1-a}\le2$, gives $|d(z)-d(w)|\le(2K+68K^2)c h$. If $h>s/4$, then $|x_z|\le4h$, $|x_w|\le5h$, and (8) bounds the difference by $18Kc h$. Since $h\le2$, $h\le2h^\beta$ in both cases. Thus

$$
|d(z)-d(w)|\le C_F c h^\beta,\qquad C_F=40K+136K^2. \tag{9}
$$

For gluing, the near amplitude estimate $|d(z)|\le(1+K)|x_z|$ converts to $|d(z)|\le6(1+K)c|x_z|^\beta$ by $|x_z|\le3\delta$. In the far zone, (8) gives $|d(z)|\le4Kc|x_z|^\beta$. Put $C_0=C_N+C_F+6(1+K)+4K$. In the only pairs not already treated by (7) or (9), one point has $|x_z|<2\delta$ and the other has $|x_w|>3\delta$ (up to exchanging their names); hence $h>\delta$. Then $|x_z|<2h$ and $|x_w|<3h$. The two amplitude bounds give

$$
|d(z)-d(w)|\le6C_0 c h^\beta.
$$

They also give $\sup_{|z|\le1}|d(z)|\le2C_0 c$. This proves the claimed uniform small Hölder norm rather than merely pointwise convergence.

### Normalization and absolute Taylor coefficients

Since $H(0)=1$, $g(0)=t=c/(2+c)\in[0,c/2]$. Use the disk automorphism

$$
G(z)=\frac{g(z)-t}{1-tg(z)}.
$$

It fixes $1$ and sends $g(0)$ to zero. Consequently $G$ is a holomorphic self-map of the open disk, equals $1$ on $E_\delta$, and maps the closed disk into itself. For the strict open-disk assertion, the squared-norm difference of the denominator and numerator at $u=g(z)$ is $(1-t^2)(1-|u|^2)>0$.

The correction to $g$ is $R_t(u)=t(u^2-1)/(1-tu)$. For $|u|,|w|\le1$ and $0\le t\le1/2$, the denominators are at least $1/2$, giving

$$
|R_t(u)|\le4t,\qquad |R_t(u)-R_t(w)|\le8t|u-w|.
$$

For the latter bound, use $|u^2-w^2|\le2|u-w|$, $|w^2-1|\le2$, and the difference identity

$$
R_t(u)-R_t(w)
 =\frac{t(u^2-w^2)}{1-tu}+
 \frac{t^2(w^2-1)(u-w)}{(1-tu)(1-tw)}.
$$

Its terms are bounded respectively by $4t|u-w|$ and $8t^2|u-w|\le4t|u-w|$. The identity has bounded $\beta$-Hölder norm on the disk, and so does $g=z+d$ by the foregoing estimate. Hence

$$
\|G-\mathrm{id}\|_{\infty}+[G-\mathrm{id}]_\beta
 \le C\delta^\alpha \tag{10}
$$

for a constant independent of $\delta$ (adjusting the constant to absorb both parts of the norm).

The quantitative Bernstein theorem for absolute Fourier convergence says that for $\beta>1/2$, the $\ell_1$-norm of the Fourier coefficients on $\mathbb T$ is bounded by a constant depending on $\beta$ times the supremum norm plus the $\beta$-Hölder seminorm. One way to see the quantitative form is to translate a boundary function by $h_j=\pi/2^{j+1}$ in its angular variable: for $2^j\le |n|<2^{j+1}$, $|e^{inh_j}-1|\ge\sqrt{2}$. Parseval bounds the $\ell_2$ norm of the coefficients in this block by $O([f]_\beta 2^{-j\beta})$. Cauchy--Schwarz bounds the $\ell_1$ norm in the block by $O([f]_\beta 2^{-j(\beta-1/2)})$, which is summable. The zero Fourier coefficient is bounded by the supremum norm. This is the classical estimate in Bernstein's theorem [6, Theorem VI.3.1]; see also [2, §4].

A holomorphic function continuous on the closed disk has no negative boundary Fourier coefficients, by Cauchy's theorem on radii and uniform radial convergence. Its nonnegative coefficients are its Taylor coefficients, and its power series agrees with the function throughout the closed disk whenever the absolute sum is finite. Thus Bernstein applied to (10) gives

$$
\|G-\mathrm{id}\|_A=O(\delta^\alpha)\to0.
$$

This proves the promised near-identity self-map property. Here $G(0)=0$, so this is precisely the $\ell_1$-norm on positive-degree Taylor coefficients. We require $G=1$ on the support, not strict inequality at every other boundary point.

### From polynomial approximation to attainment

Take any nonzero polynomial $p(z)=\sum_{n=1}^N b_nz^n$, and choose $\zeta_0\in\mathbb T$ at which it has maximum modulus on the closed disk by the maximum modulus principle [1, pp. 134–135]. This maximum is nonzero. Put

$$
F_\delta(z)=\zeta_0 G(\bar\zeta_0 z),\qquad p_\delta(z)=p(F_\delta(z)).
$$

Rotation preserves the disk, distances, and norms. Hence $F_\delta(0)=0$, it maps the disk into itself, and $F_\delta(z)=\zeta_0$ for $z\in\zeta_0 E_\delta$. By (10), the difference $F_\delta-z$ tends to zero also in the $\beta$-Hölder norm. For each fixed $n$, the elementary power expansion

$$
F_\delta^{n+1}-z^{n+1}
 = F_\delta(F_\delta^n-z^n)+(F_\delta-z)z^n
$$

shows inductively that the same is true of $F_\delta^n-z^n$. This uses the product bound $[uv]_\beta\le\|u\|_\infty[v]_\beta+\|v\|_\infty[u]_\beta$ and uniform Hölder boundedness of $F_\delta$. Summing the finitely many polynomial terms and applying Bernstein once more to $p_\delta-p$, which is holomorphic inside and zero at zero, shows $\|p_\delta-p\|_A\to0$. In particular $p_\delta$ itself has an absolutely convergent positive-degree Taylor series.

Let $\widetilde\mu$ be the rotation of $\mu_\delta$ by $\zeta_0$. It is Rajchman, since its $n$-th moment differs from that of $\mu_\delta$ only by a unit factor. Let $y_n=\int_{\mathbb T}\zeta^n d\widetilde\mu(\zeta)$. Then $y\in c_0$. We need actual norm-closed convex hull membership, not only weak or weak-\* approximation: for $0<R<1$ the map $\zeta\mapsto (R^n\zeta^n)_{n\ge1}$ is continuous into the supremum norm, by the uniform smallness of the geometric tails. Its Bochner average $(R^n y_n)_{n\ge1}$ is in $S$, since a continuous map from the compact circle can be uniformly approximated by finite-valued maps with values in the same moment family. Finally $(R^n y_n)\to y$ in the supremum norm as $R\uparrow1$: first choose a uniformly small tail using $y_n\to0$, then let $R\uparrow1$ on the finitely many remaining coordinates. Thus $y\in S$.

Write $q$ for the positive Taylor coefficients of $p_\delta$. Absolute summability permits integration term by term, giving

$$
q(y)=\int p_\delta(\zeta)d\widetilde\mu(\zeta)=p(\zeta_0),
$$

since $p_\delta$ has that constant value on the rotated support. It is also bounded by $|p(\zeta_0)|$ on the closed disk. Consequently $q\ne0$ and $q$ attains its true modulus supremum over $S$ at $y$.

Finally the nonzero positive-degree polynomials are dense in $\ell_1$: truncate the absolute coefficient sum, and near zero use a sufficiently small nonzero multiple of $z$. Given any coefficient vector and tolerance, approximate it first by such a polynomial and then by $p_\delta$ with each error below half the tolerance. This proves density. ◻

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/b5eec2b87345258a0a73be54129bf0e5b3e854e8/results/analysis-and-dynamical-systems/kadets-wiener-modulus-support-density/lean) verifies both conclusions for the actual norm-closed convex body in $c_0$ and the $\ell_1$ pairing. Four explicit inputs are the real Cantor probability (proved above), holomorphic fractional Cauchy transforms [3, Chapter 1], the quantitative Bernstein estimate [6, Theorem VI.3.1], and polynomial boundary maxima [1, pp. 134–135]. The [prior Mathlib maximum modulus theorem](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/AbsMax.lean#L387) gives the generic boundary-maximizer ingredient but is not instantiated here. Farzan Ahmed Hossain's [separate Lean proof of common-ratio Fourier decay](https://github.com/1337isnot1337/solved-conjectures/blob/1f0ead780f3b2f891d3ea4c1ba3c3e081b6c7468/lean/Conjectures/PisotRajchmanNormality/Bremont.lean#L128) covers the decay part of the Cantor input, not its lower mass estimate; it is not imported here. We use the standard identification $c_0^*\cong\ell_1$. All fifteen modules were independently replayed; five axiom reports use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the near-identity map, the revised Cayley and Hölder argument, and its Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the mathematics, sources and formal coverage. This is not human peer review.

## Revision history

The Cayley construction and Hölder estimates replace the earlier Sobolev and Neumann estimates, with both conclusions unchanged. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis-and-dynamical-systems/kadets-wiener-modulus-support-density/note.pdf).

## References

[1] Lars V. Ahlfors. *Complex Analysis*. McGraw-Hill, third edition, 1979.

[2] Leonid Golinskii and Vladimir Kadets. Modulus support functionals, Rajchman measures and peak functions. *Revista de la Real Academia de Ciencias Exactas, Físicas y Naturales. Serie A. Matemáticas*, 115:52, 2021. [doi:10.1007/s13398-020-00974-5](https://doi.org/10.1007/s13398-020-00974-5) · [arXiv:2008.00845v1](https://arxiv.org/abs/2008.00845v1).

[3] Rita A. Hibschweiler and Thomas H. MacGregor. [*Fractional Cauchy Transforms*](https://api.pageplace.de/preview/DT0400.9781420034875_A37400565/preview-9781420034875_A37400565.pdf), volume 136 of Monographs and Surveys in Pure and Applied Mathematics. Chapman & Hall/CRC, 2006.

[4] Vladimir Kadets, Ginés López, Miguel Martín, and Dirk Werner. Norm attaining operators of finite rank. In Richard M. Aron, Eva A. Gallardo Gutiérrez, Miguel Martín, Dmitry Ryabogin, Ilya M. Spitkovsky, and Artem Zvavitch, editors, *The Mathematical Legacy of Victor Lomonosov: Operator Theory*, pp. 157–188. De Gruyter, 2020. [doi:10.1515/9783110656756-013](https://doi.org/10.1515/9783110656756-013) · [arXiv:1905.08272v2](https://arxiv.org/abs/1905.08272v2).

[5] Yuval Peres, Wilhelm Schlag, and Boris Solomyak. Sixty years of Bernoulli convolutions. In *Fractal Geometry and Stochastics II*, volume 46 of Progress in Probability, pp. 39–65. Birkhäuser, 2000. [doi:10.1007/978-3-0348-8380-1_2](https://doi.org/10.1007/978-3-0348-8380-1_2).

[6] Antoni Zygmund. *Trigonometric Series*. Cambridge University Press, third edition, 2002. [doi:10.1017/CBO9781316036587](https://doi.org/10.1017/CBO9781316036587).
