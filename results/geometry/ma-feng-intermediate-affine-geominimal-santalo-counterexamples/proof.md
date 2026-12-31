# Intermediate affine, geominimal and Santaló inequalities fail (Ma, 2014; Ma–Feng, 2015)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 26 December 2026; revised 31 December 2026.

## Original questions

[Ma (2014), Conjectures 4.13 and 4.14, p. 24][ma2014] and [Ma–Feng (2015), Conjecture 5.8, p. 25][mafeng2015] ask (paraphrased):

> For $n\ge2$, $0\le i<n$, $p\ge1$, do the three inequalities
> 
> $$G_{p,i}(K)^{n-i}\le n^{n-i}\kappa_n^p W_i(K)^{n-p-i},\qquad W_i(K)\widetilde W_i(K^*)\le\kappa_n^2,$$
> $$\Omega_p^{(i)}(K)^{n+p-i}\le n^{n+p-i}\kappa_n^{2p}W_i(K)^{n-p-i}$$
> hold, with equality at positive indices precisely for balls? The first two assume centroid zero; the third assumes origin interior and positive continuous $i$th curvature.

The answer is negative for every positive index and parameter, except the affine and geominimal identities at the final index and parameter one (where the asserted equality rigidity still fails). We use one support perturbation simultaneously in all positive indices and all $p\ge1$ in each dimension.

## Normalization

Let $B$ be the Euclidean unit ball, $\kappa_n=|B|$, $N=n-1$, $k=N-i$, $m=k+1=n-i$. The support function of $K$ is $h$, $K^*$ is its polar and $\mathbb E$ is expectation under normalized spherical area $\sigma$ on $S^{n-1}$. On a smooth body with a positive support curvature tensor $H_h=\nabla_S^2h+hI$, put

$$F_h=\frac{e_k(H_h)}{\binom Nk},$$

where $e_k$ is the elementary symmetric polynomial, $e_0=1$. The density is that of the standard mixed area measure $S(K[k],B[i];\cdot)$ relative to spherical area, by comparing the coefficients in the mixed-area expansion of $K+tB$ and $\det(H_h+tI)$ (see [Schneider, Chs. 2, 4–5][schneider]). The mixed-volume integral and polar radial function $1/h$ then give

$$W_i(K)=\kappa_n\mathbb E[hF_h],\qquad \widetilde W_i(K^*)=\kappa_n\mathbb E[h^{-m}],\tag{1}$$
$$\Omega_p^{(i)}(K)=n\kappa_n\mathbb E[(h^{1-p}F_h)^{m/(m+p)}].\tag{2}$$

Use the explicit mixed-area definition before [Ma–Feng, Eq. (2.3)][mafeng2015], their Eq. (2.7) and Theorem 1.4, not the subsequent printed Eq. (2.4), whose formula $dS_i/dS(K)=h^{-i}$ is incompatible with standard mixed area measures in general. To see the normalization directly from the infimum, put $J=h^{1-p}F_h>0$, $a=m/(m+p)$. Hölder gives

$$(\mathbb E J^a)^{1/a}\le (\mathbb E J\rho^{-p})(\mathbb E\rho^m)^{p/m},$$

with equality at $\rho$ proportional to $J^{1/(m+p)}$, a positive continuous radial function. This proves (2) from the star-body infimum in Ma–Feng Eq. (1.7). Restricting that infimum to polars of origin-interior convex bodies gives the established comparison [Ma, Theorem 1.5][ma2014]

$$\Omega_p^{(i)}(K)^{m+p}\le(n\kappa_n)^pG_{p,i}(K)^m.\tag{3}$$

## Theorem

For each $n\ge2$ and every sufficiently small $\varepsilon>0$, there is a smooth origin-symmetric nonball $K_\varepsilon$, within Hausdorff distance $\varepsilon$ of $B$, such that the proposed Santaló upper bound is strictly reversed for every $1\le i<n$. On the same body both the affine and geominimal upper bounds are strictly reversed for all $1\le i<n$ and all real $p\ge1$ except $i=n-1,p=1$, where both quantities are identically $n\kappa_n$ on every origin-interior convex body. At $i=n-1$ the Santaló bound is globally reversed, as is the affine bound for $p>1$, with equality precisely at origin-centered balls. The centered classical index-zero bounds remain valid; the literal uncentered 2015 affine bound fails at index zero on translated balls for $p>1$.

### Proof

**The support perturbation.** Define $f(u)=u_1^2-u_2^2$, $g(u)=u_1^2+u_2^2$ and $A=\operatorname{diag}(1,-1,0,\ldots,0)$, so $f(u)=\langle Au,u\rangle$. Let $h(u)=1+\varepsilon f(u)$ and define $K_\varepsilon$ as the intersection of the half-spaces $\langle x,u\rangle\le h(u)$ over all unit $u$. If $|\varepsilon|<1/3$, the point

$$x(u)=(1-\varepsilon f(u))u+2\varepsilon Au$$

satisfies every defining inequality, because for unit $w$,

$$h(w)-\langle w,x(u)\rangle=(1-\langle w,u\rangle)(1-\varepsilon f(u))+\varepsilon f(w-u)\ge (1-\langle w,u\rangle)(1-3|\varepsilon|).$$

Here $f$ extends to the ambient quadratic form, $|f(z)|\le|z|^2$ and $|w-u|^2=2(1-\langle w,u\rangle)$. Equality at $w=u$ proves actual support attainment. The inclusions $(1-|\varepsilon|)B\subseteq K_\varepsilon\subseteq(1+|\varepsilon|)B$ give compactness, origin interior and the distance bound. Evenness of $h$ implies central symmetry and centroid zero, while nonconstant even support rules out any ball. For a tangent unit vector $z$, the second derivative of $f(u\cos t+z\sin t)$ at zero is $2(f(z)-f(u))$. Adding $h(u)$ to the spherical Hessian of $h$ gives the tangent tensor

$$H_h=(1-\varepsilon f)I+2\varepsilon(aa^{\mathsf T}-bb^{\mathsf T}),\tag{4}$$

where $a=e_1-u_1u$, $b=e_2-u_2u$. Since $|z_1^2-z_2^2|\le |z|^2$, it is positive definite with eigenvalues at least $1-3|\varepsilon|$. The smooth support with positive curvature tensor defines a smooth strictly convex body, with all the required mixed densities positive.

**Rank-two curvature coefficients.** For $1\le i<n-1$, we have $1\le k<N$, $N\ge2$. The trace of $aa^{\mathsf T}-bb^{\mathsf T}$ is $-f$. Its Gram determinant is $(1-u_1^2)(1-u_2^2)-u_1^2u_2^2=1-g$. For an indeterminate $X$, put $r=1+(1-\varepsilon f)X$. The identity $\det(I+UV)=\det(I+VU)$ (by block elimination) gives

$$\det(I+XH_h)=r^N-2\varepsilon f X r^{N-1}-4\varepsilon^2(1-g)X^2r^{N-2}.$$

Take the coefficient of $X^k$ and divide by $\binom Nk$:

$$F_h=(1-\varepsilon f)^k-\frac{2k}{N}\varepsilon f(1-\varepsilon f)^{k-1}+\frac{4k(k-1)}{N(N-1)}\varepsilon^2(g-1)(1-\varepsilon f)^{k-2},$$

omitting the last term for $k=1$. With $s=-k(1+2/N)$ and $v=\mathbb E f^2$, the uniform expansion is

$$F_h=1+\varepsilon sf+\varepsilon^2 B_f+O(\varepsilon^3),\quad B_f=k(k-1)(1/2+2/N)f^2+\frac{4k(k-1)}{N(N-1)}(g-1).$$

The spherical moments [Folland][folland] give $\mathbb E f=0$, $\mathbb E g=2/n$ and $v=4/[n(n+2)]$. Indeed, by symmetry $\mathbb E u_j^2=1/n$; by a rotation through $\pi/4$ in a coordinate plane $\mathbb E u_1^4=3\mathbb E u_1^2u_2^2$, and expanding $(\sum_j u_j^2)^2=1$ determines these fourth moments. Substitution gives $\mathbb E B_f=(k-1)sv/2$. Consequently (1) gives

$$\frac{W_i(K_\varepsilon)}{\kappa_n}=1+\frac{ms}{2}\varepsilon^2v+O(\varepsilon^3),\qquad \frac{\widetilde W_i(K_\varepsilon^*)}{\kappa_n}=1+\frac{m(m+1)}2\varepsilon^2v+O(\varepsilon^3).$$

Since $m+1+s=2i/N$,

$$\frac{W_i(K_\varepsilon)\widetilde W_i(K_\varepsilon^*)}{\kappa_n^2}=1+\frac{mi}{N}\varepsilon^2v+O(\varepsilon^3).\tag{5}$$

The second-order coefficient is strictly positive.

**Affine and geominimal bounds.** Define

$$R_p(K)=\frac{\Omega_p^{(i)}(K)^{m+p}}{n^{m+p}\kappa_n^{2p}W_i(K)^{m-p}}.$$

For $a=m/(m+p)$, Taylor expansion in (2) gives

$$\frac{\Omega_p^{(i)}(K_\varepsilon)}{n\kappa_n}=1+\varepsilon^2v\left[a\left(\frac{(k-1)s}{2}+(1-p)s+\frac{p(p-1)}{2}\right)+\frac{a(a-1)}2(s+1-p)^2\right]+O(\varepsilon^3).$$

Remainders are uniform in $u$ for fixed parameters since the support and curvature are in a compact positive neighborhood of one. Raising to $m+p$ and multiplying by $(W_i/\kappa_n)^{p-m}$ gives, with $t=p-1-s$,

$$R_p(K_\varepsilon)=1+\frac{mp}{2}t\left(1-\frac{t}{m+p}\right)\varepsilon^2v+O(\varepsilon^3).\tag{6}$$

Here $t>0$ for $k\ge1$, $p\ge1$, and $m+p-t=2i/N>0$. Thus $R_p>1$ for small nonzero $\varepsilon$, and (3) transfers strict failure to the geominimal bound.

A single perturbation works for all $p\ge1$. For any positive $h,F_h$ put $D=hF_h$, $Z=h^{m+1}F_h$, $d\nu=D\,d\sigma/\mathbb E D$, $\beta=p/(m+p)$. Then $(h^{1-p}F_h)^{1-\beta}=D Z^{-\beta}$ and

$$R_p(K)^{1/p}=(\mathbb E D)^2\left(\int Z^{-\beta}\,d\nu\right)^{1/\beta}.$$

Power-mean monotonicity (cf. [Ma–Feng, Proposition 4.9][mafeng2015]) gives monotonicity in $p$. Hence checking (6) at $p=1$ is enough; finitely many $i$ allow one positive threshold for $\varepsilon$ giving (5) and (6) for all $1\le i<n-1$ and all real $p\ge1$.

**Final index.** At $i=n-1$, $F_h=1$ because no copies of $K$ remain in the mixed area measure, even for nonsmooth bodies. We have $W_{n-1}=\kappa_n\mathbb E h$ and $\widetilde W_{n-1}(K^*)=\kappa_n\mathbb E h^{-1}$. Cauchy–Schwarz gives $\mathbb E h\mathbb E h^{-1}\ge1$ with equality iff $h$ is constant; full spherical support and continuity turn almost-everywhere constancy into constancy. If $p>1$, put $b=(p-1)/(p+1)>0$. Strict convexity of $x^{-b}$ gives

$$R_p(K)=(\mathbb E h^{-b})^{p+1}(\mathbb E h)^{p-1}\ge1,$$

strict unless $h$ is constant. By (3), strict failure transfers to geominimal area. At $p=1$, (2) gives $\Omega_1^{(n-1)}(K)=n\kappa_n$. By [Ma, Eq. (1.6)][ma2014],

$$\kappa_n G_{1,n-1}(K)=\inf_{Q\in\mathcal K_o^n} n\kappa_n^2(\mathbb E h_Q)(\mathbb E h_Q^{-1})=n\kappa_n^2,$$

where the class $\mathcal K_o^n$ consists of convex bodies containing the origin in their interiors. The ball attains the infimum. Both proposed equality characterizations fail, since the nonball $K_\varepsilon$ is also an equality case. This covers $n=2$ as well because there is then no other positive index.

**Index zero.** The centered inequalities are the classical Blaschke–Santaló and Lutwak inequalities ([Lutwak][lutwak], [Schneider][schneider]). The 2015 printed conjecture requires only origin interior, unlike its Theorem 1.1. For $K=B+c$, $0<|c|<1$, $W_0=\kappa_n$, $H_h=I$ and $h(u)=1+\langle c,u\rangle$. For $p>1$ the exponent $(1-p)n/(n+p)$ in (2) is negative, so strict Jensen gives $\Omega_p^{(0)}(K)>n\kappa_n$. For $p=1$ classical affine surface area is translation invariant and the usual inequality holds. The positive-index construction is centered regardless of this source wording. □

## Related work and scope

Ma's [2013 Definitions 3.1 and 3.4][ma2013] already contain this affine functional at $j=0$. [Ma–Wang, 2015, Theorem 1][mawang2015] considered an upper bound involving the dual quermassintegral of the body itself. Tian Li and Weidong Wang [2017, Eq. (1.7), Theorems 1.1–1.2][liwang2017] use the same affine infimum and bound the affine ratio by the body-dependent mixed product $W_i(K)\widetilde W_i(K^*)$ and give parameter monotonicity. Chao Li and Weidong Wang [2019, Corollary 4.1][chao2019] instead use $W_i(K)W_i(K^*)$. Neither polar product bound supplies the conjectured constant $\kappa_n^2$. The three numbered conjectures are resolved by one construction. No optimal replacement constants or other curvature-image equality classes are asserted.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/78a99ddcf43507c475926f1d7e2c4dfd40c4023d/results/geometry/ma-feng-intermediate-affine-geominimal-santalo-counterexamples/lean) verifies the complete positive-index result, including one perturbation for all $p\ge1$, the normalized final-index equality assertions and the literal uncentered $i=0$ counterexample. All eighteen modules were independently replayed. The formal proof has eight explicit general external inputs: scalar Taylor remainder, invariant spherical probability and its moments, orthonormal tangent frames, the rank-two determinant identity, support regularity of origin-interior convex bodies, standard mixed-volume integral formula, the affine–geominimal comparison and affine-ratio monotonicity. These are standard facts or results of the cited sources, not kernel-proved within the formalization. Actual positive support, centroid, curvature, determinant, Taylor coefficients, signs and uniform parameter choices are derived from them. The centered index-zero results are credited as classical, not reproved in Lean.

## AI Usage

OpenAI Dot selected the original questions, developed the support perturbation proof, checked related literature and prepared this note. A formalization subsequently replaced the spherical Bochner computation with the explicit rank-two determinant calculation; this revision follows that argument.

## AI Reviewers

Separate OpenAI Dot researchers checked the original source statements, mathematical proof and related work. An independent formalization reviewer replayed the eighteen exact modules and checked the statements and external inputs.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/geometry/ma-feng-intermediate-affine-geominimal-santalo-counterexamples/note.pdf) used the spherical Bochner identity. This revision follows the independently replayed rank-two proof, makes support attainment explicit, and clarifies source normalization and centering. The mathematical conclusions are unchanged.

## References

- Gerald B. Folland, *How to Integrate a Polynomial over a Sphere*, American Mathematical Monthly 108(5), 446–448 (2001). [DOI][folland].
- Chao Li and Weidong Wang, *Log-Minkowski inequalities for the Lp-mixed quermassintegrals*, Journal of Inequalities and Applications 2019:85 (2019). [DOI][chao2019].
- Tian Li and Weidong Wang, *Lp-mixed affine surface area*, Mathematical Inequalities & Applications 20(4), 949–962 (2017). [DOI][liwang2017].
- Erwin Lutwak, *The Brunn–Minkowski–Firey Theory II: Affine and Geominimal Surface Areas*, Advances in Mathematics 118(2), 244–294 (1996). [DOI][lutwak].
- Tong-Yi Ma, *Some inequalities related to (i,j)-type Lp-mixed affine surface area and Lp-mixed curvature image*, Journal of Inequalities and Applications 2013:470 (2013). [DOI][ma2013].
- Tongyi Ma, *The ith p-geominimal surface area*, Journal of Inequalities and Applications 2014:356 (2014). [DOI][ma2014].
- Tongyi Ma and Yibin Feng, *The ith p-affine surface area*, Journal of Inequalities and Applications 2015:187 (2015). [DOI][mafeng2015].
- Tongyi Ma and Weidong Wang, *Some Inequalities for Generalized Lp-mixed Affine Surface Areas*, IAENG International Journal of Applied Mathematics 45(4), 321–326 (2015). [Article][mawang2015].
- Rolf Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd edition, Cambridge University Press (2014). [DOI][schneider].

[folland]: https://doi.org/10.1080/00029890.2001.11919774
[chao2019]: https://doi.org/10.1186/s13660-019-2042-6
[liwang2017]: https://doi.org/10.7153/mia-2017-20-59
[lutwak]: https://doi.org/10.1006/aima.1996.0022
[ma2013]: https://doi.org/10.1186/1029-242X-2013-470
[ma2014]: https://doi.org/10.1186/1029-242X-2014-356
[mafeng2015]: https://journalofinequalitiesandapplications.springeropen.com/counter/pdf/10.1186/s13660-015-0703-7#page=25
[mawang2015]: https://www.iaeng.org/IJAM/issues_v45/issue_4/IJAM_45_4_10.pdf
[schneider]: https://doi.org/10.1017/CBO9781139003858
