# The sharp equatorial-band threshold for zonoids (2013–2014)

Note 1486. Alexey Kravatskiy.

Research led by OpenAI Dot. First published 25 December 2026; revised 31 December 2026.

## Abstract

We prove that no fixed equatorial-band width less than one characterizes zonoids in any odd dimension at least three, answering Ryabogin and Zvavitch's 2013–2014 Open Problem 6.1. This holds even for smooth bodies of positive curvature. The endpoint one does characterize zonoids. The argument extends the known small-band counterexamples by using the inverse cosine transform on corrections supported outside the entire prescribed band.

## The original question

Write \(S=S^{n-1}\subset\mathbb R^n\) and define the band 

\[
E_\varepsilon(x)=\{u\in S:|x\cdot u|<\varepsilon\},
 \qquad x\in S,\quad 0<\varepsilon<1.
\]

A convex body \(K\) is compact and convex with nonempty interior; its support function is \(h_K(u)=\max_{p\in K}p\cdot u\). A zonoid is an origin-symmetric convex body which is a Hausdorff limit of Minkowski sums of origin-symmetric segments. Weil asked whether it suffices to know that around each equator the boundary of a symmetric body, at points with exterior normals in the neighborhood, agrees with that of a zonoid. In even dimensions the answer is affirmative, by Panina and Goodey–Weil; in odd dimensions Nazarov, Ryabogin and Zvavitch disprove it for small positive widths [Nazarov–Ryabogin–Zvavitch, 2008, Theorems 4.4 and 5.3](https://www.math.kent.edu/~ryabogin/NRZ_3_8_corr.pdf). The lecture notes of Ryabogin and Zvavitch, dated 21 September 2013 and published in 2014, state this last result as Theorem 6.2 and ask for the smallest successful fixed width. In particular:

> “Is it possible to take \(\varepsilon\) slightly smaller then \(1/2\)?”
>
> [Ryabogin and Zvavitch (2013–2014), Open Problem 6.1, author PDF p. 42.](https://www.math.kent.edu/~zvavitch/lectPoland_4_6_2014.pdf#page=42)

**Theorem 1.** For every odd \(n\geq3\) and every \(0<\varepsilon<1\), there is an origin-symmetric smooth positively curved convex body \(K\) which is not a zonoid, such that for every \(x\in S\) there is a smooth positively curved zonoid \(Z_x\) with \(h_K=h_{Z_x}\) on \(E_\varepsilon(x)\). Their exposed faces also agree for every normal in that band. At \(\varepsilon=1\) the characterization holds, in every dimension \(n\geq2\). Thus in odd dimension the smallest successful width is one if this endpoint is allowed, and no width in the original open interval succeeds.

Every positive width suffices in even dimension by the known qualitative theorem, so the infimum of successful positive widths is zero in that case. No assertion about width zero is needed.

## Cosine inversion

Let \(\sigma\) be the unnormalized spherical surface measure and define 

\[
(Cg)(u)=\int_S|u\cdot v|g(v)\,d\sigma(v).
\]

We use the measure representation of zonoids [Nazarov–Ryabogin–Zvavitch, 2008, p. 1 of the 2007 author preprint](https://www.math.kent.edu/~ryabogin/NRZ_3_8_corr.pdf): a support function represents a zonoid exactly when it is the cosine transform of a finite nonnegative measure. The measure can be taken even by antipodal averaging. The actual construction below uses actual full-dimensional bodies, not degenerate representations.

Rubin's generalized cosine inversion [Rubin, 2006, Eqs. (3.3), (3.7)–(3.10) and Lemma 3.2](https://arxiv.org/pdf/math/0602540v1) provides the analytic input. With normalized surface measure the operators \(M^\alpha\) have kernels \(\gamma_n(\alpha)|u\cdot v|^{\alpha-1}\), interpreted by meromorphic continuation, and their product is the identity when \(\alpha+\beta=2-n\) and neither parameter is a positive odd integer. Here \(\gamma_n(\alpha)\) is a nonzero dimensional factor times \(\Gamma((1-\alpha)/2)/\Gamma(\alpha/2)\). Take \(\alpha=2\), \(\beta=-n\); \(M^2\) is a nonzero multiple of \(C\), which is consequently an automorphism of smooth even functions and even distributions. In odd dimension \(\gamma_n(-n)\ne0\) is finite. Thus for an even smooth function \(f\) with support away from the equator \(\xi^\perp\), 

\[
(C^{-1}f)(\xi)=a_n\int_S
 \frac{f(v)}{|v\cdot\xi|^{n+1}}\,d\sigma(v),
 \qquad a_n\ne0 . \tag{1}
\]

The integral here is ordinary: the support of \(f\) stays away from its singular set, so the unnormalized integral is analytic at \(\alpha=-n\). Changing the surface normalization only changes the constant \(a_n\).

By the same even-distribution injectivity and the measure representation, for any smooth even \(g\) the function \(Cg\) has a nonnegative cosine measure representation precisely when \(g\geq0\). Indeed, the even generating measure must coincide with \(g\,d\sigma\). A continuous density is nonnegative as a measure exactly when it is nonnegative pointwise. We use here that \(\sigma\) is finite and positive on every nonempty open set; this follows from covering the sphere with finitely many bi-Lipschitz coordinate-graph patches with a coordinate bounded away from zero. The same patches give a positive measure to every open spherical patch. See also [Böröczky–Figalli–Ramos, 2026, Section 4.5, p. 131 of the author manuscript](https://www.renyi.hu/~carlos/Book-Brunn-Minkowski.pdf) for the intrinsic and ambient surface measures.

Put \(c=C1>0\), constant by rotation invariance, and fix \(\xi\in S\). The restriction \(Q_\xi(u)=(\xi\cdot u)^2-1/n\) of the harmonic homogeneous quadratic \((\xi\cdot y)^2-\|y\|^2/n\) has degree two. Rubin's multiplier formula [Rubin, 2006, Eq. (3.8)](https://arxiv.org/pdf/math/0602540v1) for \(\alpha=2\) gives the ratio of the degree-two and the constant eigenvalues: 

\[
-\frac{\Gamma(1/2)\Gamma((n+1)/2)}
 {\Gamma(-1/2)\Gamma((n+3)/2)}
 =\frac{1}{n+1}.
\]

Thus \(CQ_\xi=cQ_\xi/(n+1)\), and for the nonnegative density \(b(v)=1-(\xi\cdot v)^2\) we obtain 

\[
Cb(u)=\frac{c}{n+1}\bigl(n-(\xi\cdot u)^2\bigr). \tag{2}
\]

The only zeros of the density \(b\) are the poles \(\pm\xi\).

## Proof of the threshold

**Proof.** The main point is to repair the negativity at those two poles without changing the support function on a prescribed band. Fix an odd \(n\geq3\), \(\xi\in S\) and \(0<\varepsilon<1\).

**Uniform corrections.**

For each \(x\in S\), choose \(v\in S\) with \(|x\cdot v|>\varepsilon\) and \(\xi\cdot v\ne0\). If \(x\cdot\xi\ne0\), take \(v=x\); otherwise take \(v=(x+t\xi)/\|x+t\xi\|\) with \(t=(1-\varepsilon)/2>0\). Then \(x\cdot v\geq1/(1+t)>\varepsilon\) and \(\xi\cdot v=t/\|x+t\xi\|>0\). Let \(r=(|x\cdot v|-\varepsilon)/2\) and \(\eta=|\xi\cdot v|/2\). A nonnegative smooth bump around \(v\) with positive value there can be chosen with compact support in 

\[
|x\cdot w|>\varepsilon+r,\qquad |\xi\cdot w|>\eta .
\]

Reflect and add it at the antipode, and restrict to the sphere. The resulting smooth even function \(f\) is nonnegative, nonzero, and supported away from both relevant equators. By (1) its inverse \(g=C^{-1}f\) satisfies \(g(\xi)\ne0\). Multiplying \(f\) and \(g\) by \(3/g(\xi)\) preserves their support and inverse relation and gives \(g(\pm\xi)=3\).

For every \(y\in S\) with \(\|x-y\|<r\), this correction vanishes on \(E_\varepsilon(y)\): for \(u\) in that band, \(|x\cdot u|\leq |y\cdot u|+\|x-y\|<\varepsilon+r\). Compactness gives a finite covering by such neighborhoods; denote the corresponding corrections by \(f_i=Cg_i\). For each \(i\), the compact set \(\{g_i\leq2\}\) avoids both poles, so \(b\) has a positive lower bound \(m_i\) there (take any positive \(m_i\) if the set is empty). Also \(g_i\geq-M_i\) on \(S\) for some \(M_i\geq0\). Choose one 

\[
0<\delta<\min\left\{\frac{1}{n+1},
              \ \min_i\frac{m_i}{1+M_i}\right\}.
\]

Then each \(g'_i=b-\delta+\delta g_i\) is positive everywhere: on \(\{g_i\leq2\}\) it is at least \(m_i-\delta(1+M_i)>0\); elsewhere \(g_i>2\) and \(b\geq0\). Define 

\[
h=C(b-\delta),\qquad h_i=Cg'_i=h+\delta f_i. \tag{3}
\]

The inverse density of \(h\) is negative at \(\xi\), whereas that of each \(h_i\) is positive. Consequently \(h\) is not a zonoid support and \(h_i\) has a positive cosine measure representation. Our finite cover ensures that for each \(y\) some \(h_i=h\) on \(E_\varepsilon(y)\). We check next that these are support functions of actual positively curved bodies.

**Geometry and curvature.**

For \(h(u)=A-B(\xi\cdot u)^2\) with \(B\geq0\) and \(A\geq2B\), an explicit supporting point in direction \(u\) is 

\[
p_u=(A+B t^2)u-2Bt\xi,\qquad t=\xi\cdot u .
\]

It satisfies \(p_u\cdot u=h(u)\). For \(v\in S\), write \(s=\xi\cdot v\), \(d=u\cdot v\); then 

\[
\begin{aligned}
 h(v)-p_u\cdot v
 &=(A+Bt^2)(1-d)-B(s-t)^2\\
 &\geq (A+Bt^2-2B)(1-d)\geq0 ,
 \end{aligned}
\]

because \((s-t)^2\leq\|v-u\|^2=2(1-d)\). Thus the Wulff intersection \(\{p:p\cdot v\leq h(v)\text{ for all }v\in S\}\) has attained support \(h\), is closed, convex and bounded, and is origin-symmetric when \(h\) is even. If \(\min h>0\), it contains an origin-centered ball of that radius. In (3), (2) gives \(B=c/(n+1)>0\) and \(A=nB-\delta c>2B\). Taking \(r_0=(A-2B)/2>0\) shows that \(h-r_0\) also is a support function.

For a continuous nonnegative density \(g\), a supporting point for \(Cg\) is 

\[
p_u=\int_S \mathop{\mathrm{sgn}}_+(u\cdot v)g(v)v\,d\sigma(v),
 \qquad
 \mathop{\mathrm{sgn}}_+(t)=
 \begin{cases}1&t\geq0,\\-1&t<0.\end{cases}
\]

The bounded measurable vector integrand is integrable; \(p_u\cdot u=Cg(u)\) and \(p_u\cdot w\leq Cg(w)\) for any unit \(w\). Since \(g'_i>0\), compactness gives a minimum \(m>0\). Hence \(h_i-mc=C(g'_i-m)\) is a support function, and \(h_i\geq mc>0\), giving an actual full-dimensional zonoid. Each of our \(h,h_i\) is smooth by cosine inversion and has a positive ball summand in the sense that subtracting some constant \(r>0\) leaves a support function.

For any such \(h\) define the homogeneous extension \(H(w)=\|w\|h(w/\|w\|)\) off zero and \(H(0)=0\). It is smooth off zero. The extension \(H_0\) of \(h-r\) is convex, as a supremum of supporting linear forms. For a unit \(u\) and nonzero tangent \(v\perp u\), the line \(u+tv\) avoids zero. The convex function \(t\mapsto H_0(u+tv)\) has nonnegative second derivative at zero, while \(\|u+tv\|=\sqrt{1+t^2\|v\|^2}\) has second derivative \(\|v\|^2\) there. Therefore 

\[
D^2H(u)[v,v]=
 \left.\frac{d^2}{dt^2}H_0(u+tv)\right|_{t=0}+r\|v\|^2>0.
\]

The tangent Hessian is \(\nabla_S^2h+hI\). Its positive definiteness and smoothness of \(h\) imply that the boundary is \(C^\infty_+\), by the standard support criterion [Böröczky–Figalli–Ramos, 2026, Lemma 8.1.8(ii) and following Remarks, pp. 308–309 of the author manuscript](https://www.renyi.hu/~carlos/Book-Brunn-Minkowski.pdf). This establishes the required strict curvature for all constructed bodies.

**Boundary patches and endpoint.**

If support functions \(h,k\) agree in an open neighborhood of \(u\), their exposed faces there agree. Indeed take any supporting point \(p\) for \(h\) at \(u\). For any unit \(v\), choose small \(t>0\) so \(z=(u+tv)/\|u+tv\|\) is in the neighborhood. A supporting point \(q\) of \(k\) at \(z\) exists, so 

\[
p\cdot(u+tv)\leq q\cdot(u+tv)\leq k(u)+tk(v).
\]

Since \(p\cdot u=h(u)=k(u)\), this implies \(p\cdot v\leq k(v)\) for every \(v\). Thus \(p\) belongs to the convex body with support \(k\), by separation, and is in its exposed face at \(u\). Reverse roles to get face equality. Conversely a common nonempty exposed face implies equality of supports there. Every exposed point lies on the boundary of its body. The equalities in (3) therefore yield both the support and boundary-patch formulation.

Finally \(E_1(x)=S\setminus\{\pm x\}\) is dense for \(n\geq2\). If \(h_K\) agrees there with one zonoid support, continuity gives equality on \(S\); the body itself is then that zonoid. This proves the sharp odd-dimensional threshold and the width-one endpoint. \(\square\)

## Related work and scope

The correction mechanism and compactness argument go back to Nazarov–Ryabogin–Zvavitch [Nazarov–Ryabogin–Zvavitch, 2008, Section 4](https://www.math.kent.edu/~ryabogin/NRZ_3_8_corr.pdf) and Ryabogin–Zvavitch [Ryabogin–Zvavitch, 2014, Lemma 6.2, Theorem 6.2](https://www.math.kent.edu/~zvavitch/lectPoland_4_6_2014.pdf), who establish small-band counterexamples. We use the same mechanism with Rubin's inverse kernel away from the equator to allow *every* prescribed width less than one. The even-dimensional qualitative theorem is due to Panina (1988) and Goodey–Weil (1992), as credited by Nazarov–Ryabogin–Zvavitch [Nazarov–Ryabogin–Zvavitch, 2008, Theorem 5.3](https://www.math.kent.edu/~ryabogin/NRZ_3_8_corr.pdf). Goodey and Weil [Goodey–Weil, 2011](https://doi.org/10.1016/j.aim.2011.03.005) also develop the general connection between local or equatorial positivity and operator support. We do not claim a new inversion theorem, a new qualitative equatorial characterization result, or a result about intersection bodies. We make no absolute priority claim.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/8605171482942c94f9a3f20bb0693945a9dc86cb/results/convex-geometry-and-geometric-probability/ryabogin-zvavitch-zonoid-band-threshold/lean) verifies the sharp odd-dimensional threshold, the smooth positive tangent Hessian, actual support maxima, the open-band exposed-face equalities, and the equivalent formulation for arbitrary actual compact convex bodies. The width-one endpoint has no additional premise. For the odd-dimensional proof the explicit established inputs are finiteness and full support of sphere measure and the degree-zero and degree-two moments in (2), the smooth cosine automorphism and off-equator inversion (1), and the nonnegative-density criterion above. The even-dimensional result uses the separate known qualitative theorem. The geometric interpretation of the checked tangent Hessian as positive smooth boundary curvature is the classical support criterion cited above; the boundary theorem itself is not separately formalized.

The classical geometric zonoid–cosine-measure equivalence also has an earlier Lean proof in Google DeepMind's formal-papers library, in [PaperLib's `CosineTransform.lean`](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Geometry/Convex/Zonoid/CosineTransform.lean#L688) (4 December 2026 commit). Our development uses the equivalent analytic representation, does not import that formalization, and does not claim its representation theorem as new. That earlier result concerns measures and zonoids, not inverse densities or the sharp band threshold. All eleven modules of our conditional proof were independently replayed.

## AI Usage

OpenAI Dot developed the fixed-width argument, checked the mathematical sources, and subsequently formalized the construction.

## AI Reviewers

Separate OpenAI Dot agents checked the source question, inversion parameters, uniform corrections, actual geometry, strict curvature, and the exact conditional formalization. No human expert review is claimed.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/convex-geometry-and-geometric-probability/ryabogin-zvavitch-zonoid-band-threshold/note.pdf) gave the same fixed-width counterexamples using cosine inversion and a finite family of corrections. This revision makes the support maximizers and the positive-curvature proof explicit, verifies the boundary-patch formulation, updates the precise prior credits, and records the independently replayed formalization and its established inputs. The threshold and the scope of the answer are unchanged.

## References

1. Károly J. Böröczky, Alessio Figalli and João P. G. Ramos. *Isoperimetric Inequalities, Brunn–Minkowski Theory and Minkowski-Type Monge–Ampère Equations on the Sphere.* Zurich Lectures in Advanced Mathematics 33, EMS Press, 2026. [DOI:10.4171/ZLAM/33](https://doi.org/10.4171/ZLAM/33).
2. Paul Goodey and Wolfgang Weil. *Local properties of intertwining operators on the sphere.* Advances in Mathematics 227(3):1144–1164, 2011. [DOI:10.1016/j.aim.2011.03.005](https://doi.org/10.1016/j.aim.2011.03.005).
3. Fedor Nazarov, Dmitry Ryabogin and Artem Zvavitch. *On the local equatorial characterization of zonoids and intersection bodies.* Advances in Mathematics 217(3):1368–1380, 2008. [DOI:10.1016/j.aim.2007.08.013](https://doi.org/10.1016/j.aim.2007.08.013).
4. Boris Rubin. *Generalized cosine transforms and classes of star bodies.* 2006. [arXiv:math/0602540v1](https://arxiv.org/abs/math/0602540v1).
5. Dmitry Ryabogin and Artem Zvavitch. [*Analytic methods in convex geometry.*](https://www.math.kent.edu/~zvavitch/lectPoland_4_6_2014.pdf) In *Analytical and Probabilistic Methods in the Geometry of Convex Bodies*, IMPAN Lecture Notes 2, pp. 87–183. Polish Academy of Sciences, Institute of Mathematics, Warsaw, 2014.
