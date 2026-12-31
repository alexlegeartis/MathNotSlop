# Prescribed areas of inscribed rectangles (2023)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 23 December 2026; revised 31 December 2026.

## Abstract

We prove, in answer to a 2023 conjecture of Goenka, Moore, Sun and White, that every planar convex body has a rectangle with all four vertices on its boundary and any prescribed positive area up to half its own area. The fraction $1/2$ is sharp. A logarithmic potential of the covariogram selects a pair of equal chords whose endpoints are aligned. Using the same authors' cap estimate and folding argument, we obtain folding symmetry at least $4/9$ without central symmetry. 

## The prescribed-area question

A convex body $K\subset\mathbb R^2$ is compact and convex with nonempty interior. Write $|K|$ for its Lebesgue area. An inscribed rectangle here must have all four vertices on $\partial K$, not merely lie inside $K$. Radziszewski [Theorem I, p. 11](https://dlibra.umcs.lublin.pl/Content/30595/PDF/czas4050_6_1952_1.pdf#page=7) proved that every planar convex body has an inscribed rectangle of area at least $|K|/2$; he also showed that the bound is sharp for triangles. Brinkhuis [2016](https://doi.org/10.1007/s11590-015-0941-0) gave another approach to this extremal approximation result. But shrinking such a rectangle does not in general keep its vertices on the boundary. Goenka, Moore, Sun and White [Lemma 3.5](https://doi.org/10.2140/pjm.2026.341.275) proved existence at every positive area up to $1/2$ in centrally symmetric unit-area bodies, and explicitly conjectured the same for all convex bodies in their 2023 preprint:

> *"We conjecture that the lemma should be true for all convex bodies, but our method of proof does not seem to generalize."*
>
> [Goenka, Moore, Sun and White, 2023, p. 13; journal version, p. 289](https://arxiv.org/pdf/2309.12597v1#page=13)

The distinction from the largest-rectangle problem is the requirement that the area be prescribed while all vertices remain on the boundary.

**Theorem 1**. *For every planar convex body $K$ and every $0<R\le |K|/2$, there is an inscribed rectangle of area $R$. The fraction $1/2$ cannot be increased uniformly over all convex bodies.*

*Proof.* *Choosing a displacement.* Write $A=|K|$ and define the covariogram

$$
g(v)=|K\cap(K-v)|=\int_{\mathbb R^2}\mathbf 1_K(x)\mathbf 1_K(x+v)\,dx.
$$

It is continuous by dominated convergence: $\partial K$ has area zero and the integrand is bounded by $\mathbf 1_K$. It vanishes outside the compact difference set $K-K$, and $g(0)=A$. We first assume that $K$ is strictly convex and $R<A/2$.

For $g(v)>0$ the overlap is itself a convex body. Convexity yields

$$
(1-t)K+t(K\cap(K-v))\subset K\cap(K-tv)\qquad(0\le t\le1).
$$

The planar Brunn--Minkowski inequality [(2), p. 355](https://doi.org/10.1090/S0273-0979-02-00941-2) applied to the two bodies on the left gives

$$
\tag{1}
 \sqrt{g(tv)}\ge (1-t)\sqrt A+t\sqrt{g(v)}.
$$

Consider the potential

$$
F(v)=g(v)+R\log\|v\|
$$

on $\{g\ge A/4\}\setminus\{0\}$. This set contains nonzero points near zero, and its closure is compact. As $v\to0$, $F(v)\to-\infty$, so a maximum is attained at a nonzero point. The constraint cannot be active there. Indeed, if $g(v)=A/4$, let $t=(1+2R/A)/2\in(1/2,1)$. By (1), $tv$ remains feasible and $g(tv)\ge A(2-t)^2/4$. Using $\log t\ge 1-1/t$ and $R=A(t-1/2)$ gives

$$
\begin{aligned}
 F(tv)-F(v)&\ge \tfrac A4\bigl((2-t)^2-1\bigr)+R\log t\\
 &\ge A\frac{(1-t)^2(t+2)}{4t}>0.
\end{aligned}
$$

Thus every maximizing point has $g(v)>A/4$ and is a local maximum of the unrestricted potential on $\mathbb R^2\setminus\{0\}$.

*The two variations.* Rotate coordinates so that a maximizing displacement is $(r,0)$, where $r>0$. Over the projection interval $[a,b]$ of $K$ on the vertical axis, let $[L(y),U(y)]$ be its horizontal chord. The left endpoint $L$ is convex and the right endpoint $U$ is concave. Both are continuous on $[a,b]$: continuity in the interior follows from convexity and at the endpoints from compactness and strict convexity, since the extreme chords are singletons. Moreover $W=U-L$ is strictly concave, because a segment joining distinct boundary points lies in the interior except at its endpoints. In particular $W(a)=W(b)=0$. Fubini gives

$$
g(r,0)=\int_a^b (W(y)-r)_+\,dy,\qquad s_+=\max(s,0).
$$

Its positivity implies that $\{W\ge r\}=[l,u]\subset(a,b)$ with $l<u$, $W(l)=W(u)=r$ and $W>r$ on $(l,u)$. The radial derivative is

$$
\tag{2}
 \left.\frac{d}{ds}g(r+s,0)\right|_{s=0}=-(u-l).
$$

In fact the integrand difference quotient is bounded in absolute value by $1$ and converges to $-\mathbf 1_{(l,u)}$ except at the two level endpoints.

To take the transverse derivative, choose a compact interval $J\subset(a,b)$ with $[l,u]\subset\operatorname{int}J$. For all sufficiently small $s$, every positive horizontal overlap of $K$ and $K-(r,s)$ is over $y\in J$. Otherwise compactness of $K$ and $s\to0$ would give a limiting chord of width at least $r$ outside $\operatorname{int}J$. On $J$, $L,U$ are locally Lipschitz with a common finite bound on a slightly larger compact interval. Thus for small $s$ we have $L(y+s)-r<L(y)$ and $U(y+s)-r<U(y)$ uniformly on $J$, and

$$
g(r,s)=\int_J\bigl(U(y+s)-L(y)-r\bigr)_+\,dy.
$$

Set $z(y)=W(y)-r$ and $d_s(y)=U(y+s)-U(y)$. The difference

$$
(z(y)+d_s(y))_+-z(y)_+-\mathbf 1_{(l,u)}(y)d_s(y)
$$

is zero for all sufficiently small $s$ at every $y$ with $z(y)\ne0$, and after division by $s$ is bounded in absolute value by twice the Lipschitz bound. Dominated convergence therefore gives

$$
g(r,s)-g(r,0)=\int_l^u (U(y+s)-U(y))\,dy+o(|s|).
$$

The integral is $\int_u^{u+s}U(y)\,dy-\int_l^{l+s}U(y)\,dy$. Since $U$ is continuous, the transverse derivative is

$$
\tag{3}
 \left.\frac{d}{ds}g(r,s)\right|_{s=0}=U(u)-U(l).
$$

At the maximum of $F$, both these directional derivatives vanish after adding the logarithm's radial derivative $R/r$ and its transverse derivative zero. Equations (2) and (3) give

$$
r(u-l)=R,\qquad U(u)=U(l).
$$

Since the end chords have the same width $r$, their left endpoints also align: $L(u)=L(l)$. Their four endpoints form the required rectangle, all on the boundary, of area $r(u-l)=R$.

*Arbitrary bodies and the endpoint.* Translate an interior point of $K$ to the origin and use its Minkowski functional $p(x)=\inf\{t>0:x\in tK\}$. It is convex, positively homogeneous and continuous: a disk of radius $\rho>0$ inside $K$ gives $p(x)\le\|x\|/\rho$ and subadditivity then gives a Lipschitz bound for $p$. Also $K=\{p\le1\}$ and $\partial K=\{p=1\}$. Choose $M\ge\max_{x\in K}\|x\|^2$, put $t_j=1-1/(j+2)$ and $\varepsilon_j=(1-t_j)/(M+1)$. The bodies

$$
K_j=\{x:p(x)+\varepsilon_j\|x\|^2\le1\}
$$

are strictly convex, compact, contain an interior neighbourhood of zero, and satisfy $t_jK\subset K_j\subset K$ by homogeneity and $t_j+\varepsilon_j M\le1$. In particular $|K_j|\ge t_j^2 A$. Apply the strict-body argument at $R_j=t_j^3R<|K_j|/2$. All ordered vertices lie in the compact set $K$, so a subsequence of rectangles converges vertexwise to a parallelogram with perpendicular sides and area $R>0$. Every vertex $x_j$ of these rectangles satisfies $p(x_j)+\varepsilon_j\|x_j\|^2=1$ because strict sublevel points are interior to $K_j$. Its limit $x$ has $p(x)=1$, so $x\in\partial K$. This proves existence including $R=A/2$.

*Sharpness.* Use the triangle $\{(x,y):x,y\ge0,\ x+y\le1\}$ of area $1/2$. For any parallelogram in it with vertices $q,q+v,q+w,q+v+w$, the barycentric increments of its edges are

$$
\alpha=(-v_1-v_2,v_1,v_2),\qquad
 \beta=(-w_1-w_2,w_1,w_2).
$$

Both triples have sum zero. Put $N(\gamma)=\sum_i\max(0,-\gamma_i)$ for a zero-sum triple. Minimizing each barycentric coordinate over the four vertices shows that the corresponding coordinate of $q$ is at least $\max(0,-\alpha_i)+\max(0,-\beta_i)$. Thus $N(\alpha)+N(\beta)\le1$. The determinant of $v,w$ is $\alpha\cdot(0,\beta_2,-\beta_1)$. The range of the latter triple's coordinates is at most $N(\beta)$, since their pairwise differences have absolute values $|\beta_1|,|\beta_2|,|\beta_0|$. Subtract its minimum from all three entries; this does not change the dot product with $\alpha$. Its positive and negative contributions are both bounded in magnitude by $N(\alpha)N(\beta)$. Therefore

$$
|\det(v,w)|\le N(\alpha)N(\beta)\le\tfrac14.
$$

The area of any rectangle in this triangle is consequently at most half the triangle's area. This proves sharpness. □

## Folding symmetry

For an affine line $\ell$ and a closed half-plane $H$ it bounds, call $K\cap H$ a foldable cap if its reflection across $\ell$ lies entirely inside $K$. The folding symmetry $\operatorname{Sym}_{\rm fold}(K)$ is the supremum of twice the area of a foldable cap divided by $|K|$. This is the quantity studied in [Proposition 3.4](https://doi.org/10.2140/pjm.2026.341.275), not the area-overlap measure for reflected bodies.

**Corollary 2**. *Every planar convex body $K$ satisfies $\operatorname{Sym}_{\rm fold}(K)\ge4/9$.*

*Proof.* Normalize $|K|=1$ by a similarity. Theorem 1 gives a boundary-inscribed rectangle of area $4/9$. The cap estimate of Goenka et al. [Lemma 3.6, p. 289](https://doi.org/10.2140/pjm.2026.341.275), valid for arbitrary planar convex bodies of unit area with an inscribed rectangle of area $r\le1/2$, says that one of the four exterior half-plane caps of the rectangle has area at least

$$
\tfrac14\bigl(\sqrt{1-2r}+1-r\bigr)=\tfrac29\qquad(r=4/9).
$$

Their proof of Proposition 3.4, for centrally symmetric bodies, then uses a fold that actually needs only this rectangle and cap. We give the details to make clear why no symmetry assumption is needed.

Place the rectangle at $[0,w]\times[-h,0]$, with the selected cap above $y=0$. At the boundary point $(0,0)$ there is a supporting functional $ax+by\le0$. From the two adjacent rectangle vertices, $a\le0$ and $b\ge0$, with $(a,b)\ne(0,0)$. A point with $x<0,y>0$ contradicts this inequality. A point with $x<0,y=0$ forces $a=0$; then $b>0$, contradicting the positive area of the cap. A supporting functional at $(w,0)$ gives the same conclusion for $x>w$. Thus the cap lies in the strip $0\le x\le w$.

Let $T>0$ be its maximum height. If $T\le h$, reflect the whole cap across $y=0$ into the rectangle. Otherwise set $y_0=(T-h)/2$. A point $(x,y)$ of the cap with $y\ge y_0$ reflects across $y=y_0$ to $(x,2y_0-y)$, at a height between $-h$ and $y$. This point belongs to $K$ by convexity along the vertical segment joining $(x,-h)$ to $(x,y)$. The cap contains the triangle of base $[0,w]\times\{0\}$ and height $T$; the strip below $y_0$ removes area at most $wy_0$. Consequently the foldable portion above $y_0$ has area at least

$$
\frac{wT}{2}-wy_0=\frac{wh}{2}=\frac29.
$$

In both cases a fold of relative area at least $2/9$ exists, so the folding symmetry is at least $4/9$. Similarities preserve the ratio. □

No optimal folding constant or classification of rectangle areas above $|K|/2$ is asserted. The different reflectional asymmetry measure of Caragea et al. [2026](https://doi.org/10.1016/j.jmaa.2025.130287) involves containment in a translated, dilated reflected body, rather than a single foldable cap.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/6a3123f1a185f890894bbf5119b2f932622c0e7a/results/geometry/goenka-etal-inscribed-rectangles-prescribed-area/lean) verifies Theorem 1, the sharpness bound and the folding corollary, for actual compact convex subsets of the real plane with Lebesgue area and Euclidean perpendicularity and reflection. It includes the clipping estimates, both variations, compact maximization, approximation by strictly convex bodies and all geometric steps of the fold. The two explicit external theorem premises are classical planar Brunn--Minkowski [(2), p. 355](https://doi.org/10.1090/S0273-0979-02-00941-2) and the published cap estimate [Lemma 3.6](https://doi.org/10.2140/pjm.2026.341.275); their applications are checked. The formalized conclusions are conditional on these known results. See the [code documentation](lean/README.md) for precise declarations and build information.

## AI Usage

OpenAI Dot developed the original rotating-strip argument and the revised covariogram proof, and formalized the latter together with the sharpness and folding arguments.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof and all sixteen formal modules; an independent replay checked the formal development and its two external inputs. No human expert review is claimed.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/geometry/goenka-etal-inscribed-rectangles-prescribed-area/note.pdf) used a smooth rotating-strip potential. This revision replaces that argument with the covariogram potential, including strict convexity without smoothness, and gives a direct barycentric proof of sharpness. The mathematical conclusions and the credited folding consequence are unchanged.

## References

- Jan Brinkhuis. Inner and outer approximation of convex sets using alignment. *Optimization Letters* 10(7):1403–1416, 2016. [DOI](https://doi.org/10.1007/s11590-015-0941-0).
- Andrei Caragea, Katherina von Dichter, Kurt Klement Gottwald, Florian Grundbacher, Thomas Jahn and Mia Runge. Minkowski chirality: A measure of reflectional asymmetry of convex bodies. *Journal of Mathematical Analysis and Applications* 557(1):130287, 2026. [DOI](https://doi.org/10.1016/j.jmaa.2025.130287), [arXiv:2504.13013v1](https://arxiv.org/abs/2504.13013v1).
- Richard J. Gardner. The Brunn–Minkowski inequality. *Bulletin of the American Mathematical Society* 39(3):355–405, 2002. [DOI](https://doi.org/10.1090/S0273-0979-02-00941-2).
- Ritesh Goenka, Kenneth Moore, Wen Rui Sun and Ethan Patrick White. Axial symmetry in convex bodies. *Pacific Journal of Mathematics* 341(2):275–303, 2026. [DOI](https://doi.org/10.2140/pjm.2026.341.275), [arXiv:2309.12597v1](https://arxiv.org/abs/2309.12597v1).
- Konstanty Radziszewski. [Sur un problème extrémal relatif aux figures inscrites et circonscrites aux figures convexes](https://dlibra.umcs.lublin.pl/Content/30595/PDF/czas4050_6_1952_1.pdf). *Annales Universitatis Mariae Curie-Skłodowska, Sectio A* 6:5–18, 1952.
