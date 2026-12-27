# A convex body with two Gaussian-mixture centers (2016)

## Original question

> “More generally, does a convex body $\Omega$ have a unique $k$-center? Assume some conditions on the kernel $k$ if necessary.”

[Sakata (2016), Remark after Theorem 4.1, p. 163](https://www.impan.pl/shop/en/publication/transaction/download/product/92005#page=15).

## Result and scope

A $k$-center is a global maximizer of the potential $$P_{K,k}(x)=\int_K k(|x-u|)\,du.$$ We prove the following negative answer to the general (not necessarily rotationally symmetric) convex-body question.

**Theorem 1**. *For each $d\ge3$, there exist a $C^\infty$ strictly convex body $K\subset\mathbb R^d$ with positive principal curvatures, and positive $a,b,\delta,\sigma$, $\delta<\sigma$, such that $$k(r)=a\exp(-r^2/2\delta^2)+b\exp(-r^2/2\sigma^2)$$ has at least two distinct $k$-centers of $K$. In particular $k$ is real analytic, strictly decreasing on $(0,\infty)$, and $k'(r)/r$ is strictly increasing on that interval.*

Each Gaussian individually has a unique center: Prékopa's theorem gives log-concavity of the convolution. Two distinct global maximizers would force the function to be constant on the segment joining them, hence on its whole line by real analyticity, contradicting decay at infinity. The mixture need not have this property. The theorem satisfies the basic growth hypotheses and the stronger monotonicity condition used in Sakata's Theorem 4.1. It does not assert that no additional sufficient condition is possible.

## Two scales of the potential

Write $u=(t,y,z)\in\mathbb R\times\mathbb R\times\mathbb R^\ell$, where $\ell=d-2$. Put $f(t)=1-t/4$ for $0\le t\le1$, $p(t)=tf(t)$, and define the convex body $$K_{w,\eta}=\{0\le t\le1,\quad |y|\le wt,\quad
 |z|\le \eta f(t)^{1/\ell}\}.$$ It is convex because $f^{1/\ell}$ is concave. It has nonempty interior and is invariant under reflection in each transverse coordinate hyperplane. Its section at $t$ has volume $2w\kappa_\ell\eta^\ell p(t)$, where $\kappa_\ell$ is the Euclidean unit ball volume. For $d=3$ this is a polyhedron.

Write $G_\rho(r)=\exp(-r^2/2\rho^2)$. For either Gaussian, a maximum of its potential, or of any nonzero nonnegative mixture, lies on the segment $\{(s,0,0):0\le s\le1\}$. In fact each fiber of $K_{w,\eta}$ parallel to a transverse coordinate axis is a centered interval. For $A>0$, $$\int_{-A}^A e^{-(v-x)^2/(2\rho^2)}\,dv$$ is even and strictly decreasing for positive $x$, by differentiating its endpoints. Integrating over the remaining coordinates proves that setting a nonzero transverse coordinate to zero strictly increases the potential. Moving an axial point outside the segment to the nearest endpoint also strictly increases it. This argument applies to every reflection-symmetric convex body contained in the slab $0\le t\le1$.

Set $w=h,\delta=h^2,\eta=h^3$, where $h$ tends to zero through positive values. Choose a fixed positive $\sigma$ below. On the axis, normalize the two potentials by $$\begin{aligned}
 S_h(s)&=\frac{\int_{K_{w,\eta}} G_\delta(|(s,0,0)-u|)\,du}
 {2\pi\delta^2\kappa_\ell\eta^\ell},\\
 L_h(s)&=\frac{\int_{K_{w,\eta}} G_\sigma(|(s,0,0)-u|)\,du}
 {2w\kappa_\ell\eta^\ell}.
\end{aligned}$$ They satisfy $$\begin{aligned}
 S_h(s)&\to f(s)\quad\text{uniformly on compact subintervals of }(0,1),\qquad (1)\\
 S_h(s)&\le f(s)+\tfrac14\delta\mathbb E|N|,\quad 0\le s\le1,\qquad (2)\\
 L_h(s)&\to L(s)=\int_0^1p(t)e^{-(t-s)^2/(2\sigma^2)}\,dt
 \quad\text{uniformly on }[0,1],\qquad (3)
\end{aligned}$$ where $N$ is standard normal.

Indeed, integrating the small Gaussian in the $z$-ball and dividing by $\kappa_\ell\eta^\ell$ gives a quantity between $f(t)e^{-\eta^2/(2\delta^2)}$ and $f(t)$. The remaining integral is expectation over independent standard normals $U,V$, with $t=s+\delta U,\ y=\delta V$, restricted by $0\le t\le1,\ |\delta V|\le wt$. The excluded probability tends to zero uniformly for $s$ in any compact subinterval of $(0,1)$, because $\delta/w\to0$. Since $f(t)=f(s)-\delta U/4$, the stated convergence and upper bound follow, using $\eta/\delta\to0$. For the large Gaussian its transverse factor is between $e^{-(w^2+\eta^2)/(2\sigma^2)}$ and $1$, proving (3).

## Exchange of maximizers

For any positive $\sigma$, $L'(0)>0$. A second differentiation followed by $t=\sigma v$ gives $$L''(0)=\int_0^{1/\sigma}v(1-\sigma v/4)(v^2-1)e^{-v^2/2}\,dv
 \longrightarrow 1\quad(\sigma\downarrow0).$$ Dominated convergence applies, and the limit is $2-1$ by the elementary Gaussian moment integrals. Fix $\sigma>0$ small enough and then $0<r<1,\gamma>0$ such that $L'>0,L''\ge\gamma$ on $[0,r]$.

Write $$I_-=[0,r/3],\quad J=[r/3,2r/3],\quad I_+=[2r/3,1],
 \qquad s_0=r/6,\quad s_1=5r/6.$$ As $f$ is affine, the function $\lambda f+L$, for $\lambda\ge0$, has second derivative at least $\gamma$ on $[s_0,s_1]$. Thus for every $s\in J$ its value is below the straight chord joining its endpoint values by at least $$\frac{\gamma}{2}(s-s_0)(s_1-s)\ge\frac{\gamma r^2}{72}.$$ Fix $\Lambda=16/r$. Equations (1) and (3) show that for all sufficiently small $h>0$ and all $0\le\lambda\le\Lambda$, the actual function $$F_{h,\lambda}(s)=\lambda S_h(s)+L_h(s)$$ has a strict chord gap on $J$, uniform in $\lambda$. Consequently no global maximum is in $J$.

When $\lambda=0$, $L(r)>\max_{I_-}L$; by uniform convergence the same strict inequality holds for $L_h$. When $\lambda=\Lambda$, note that $f(s_0)-f(s)\ge r/8$ on $I_+$. From (1)--(2), $$\liminf_{h\downarrow0}\bigl(S_h(s_0)-\max_{I_+}S_h\bigr)\ge r/8.$$ Also $0\le L_h\le \int_0^1p(t)\,dt<1$. Hence for small $h$, $F_{h,\Lambda}(s_0)>\max_{I_+}F_{h,\Lambda}$.

Now fix $h>0$ small enough for all these conclusions and $\delta<\sigma$. The functions $$M_\pm(\lambda)=\max_{s\in I_\pm}F_{h,\lambda}(s)$$ are continuous, since each $S_h$ is bounded on the segment. We have $M_-(0)<M_+(0)$ and $M_-(\Lambda)>M_+(\Lambda)$. There is therefore a $\lambda_*\in(0,\Lambda)$ with $M_-(\lambda_*)=M_+(\lambda_*)$. The strict barrier on $J$ implies two distinct maximizers, one on each side, which are global by the axial reduction. The corresponding kernel is $$k(r)=\frac{\lambda_*G_\delta(r)}{2\pi\delta^2\kappa_\ell\eta^\ell}
       +\frac{G_\sigma(r)}{2w\kappa_\ell\eta^\ell}.$$ In particular its $k'(r)/r$ is a negative sum of Gaussians with positive coefficients, and its derivative is strictly positive on $r>0$. The source's near-zero conditions follow from boundedness of $k,k'$.

## Smooth convex bodies

Keep the scales, the normalization constants and the whole interval $0\le\lambda\le\Lambda$ fixed. The uniform chord gap and the two strict endpoint comparisons have positive margins. Approximate $K_{w,\eta}$ in Hausdorff distance by smooth uniformly convex bodies having the same coordinate-reflection symmetries and lying in the slab $0\le t\le1$. For example, smooth the support function by a conjugation-invariant smooth rotational approximate identity, add a small ball support function to make the curvature matrix positive definite, and shrink slightly about the interior axial point $(1/2,0,0)$. The shrinkage tends to one and preserves the symmetries. Hausdorff convergence of full-dimensional convex bodies implies that the volume of their symmetric difference tends to zero. Since both fixed-scale kernels are bounded, the perturbation of $F_{h,\lambda}$ is uniformly small on the segment and uniformly in $\lambda\in[0,\Lambda]$. Thus the strict gap and endpoint comparisons survive. The axial reduction still holds, and the same intermediate-value argument gives two distinct global centers for a suitable mixture. This completes the proof.

## Related work

Theorem 4.1 in [Sakata (2016)](https://doi.org/10.4064/ap4047-12-2016) proves uniqueness for bodies of revolution with a concave cross-sectional volume profile under the monotonicity condition above; the non-obtuse-triangle result is also positive. The present construction is not rotationally symmetric. The conjecture about a single Riesz order in [O’Hara (2012)](https://arxiv.org/abs/1008.2731) and the Poisson-kernel uniqueness theorem [Sakata (2017)](https://doi.org/10.1007/s00022-016-0365-8) remain distinct. The disjoint-disc examples in Sakata's introduction are not convex. Prékopa's survey [Prékopa](https://rutcor.rutgers.edu/~prekopa/LOGCON.pdf) discusses the failure of multivariate convolution quasiconcavity in general; such a failure does not itself produce two global maxima of a radial-kernel potential of a convex body. Our theorem supplies this specific obstruction with two ordinary Gaussian scales.

## AI Usage

OpenAI Dot developed the thin convex wedge and the exact two-scale Gaussian limits, with the strict convexity gap and exchange-of-global-maximizers argument. No numerical or formal verification is required by the proof.

## AI Reviewers

An independent OpenAI Dot reviewer checked the exact primary statement, the uniform Gaussian estimates, axial reduction, strict convexity gap, intermediate-value argument and smooth convex approximation. No human peer review or Lean formalization is claimed.

## References

- Shigehiro Sakata, *Experimental investigation on the uniqueness of a center of a body*, Annales Polonici Mathematici 118 (2016), 149–171. [DOI](https://doi.org/10.4064/ap4047-12-2016).
- Jun O’Hara, *Renormalization of potentials and generalized centers*, Advances in Applied Mathematics 48 (2012), 365–392. [Preprint](https://arxiv.org/abs/1008.2731).
- Shigehiro Sakata, *Every convex body has a unique illuminating center*, Journal of Geometry 108 (2017), 655–662. [DOI](https://doi.org/10.1007/s00022-016-0365-8).
- András Prékopa, *Logarithmic concave measures and functions*. [Text](https://rutcor.rutgers.edu/~prekopa/LOGCON.pdf).
