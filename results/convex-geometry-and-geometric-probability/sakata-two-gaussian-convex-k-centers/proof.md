# A convex body with two Gaussian-mixture centers (2016)

Note 2055. First published 27 December 2026; revised 1 January 2027. Alexey Kravatskiy. Research led by OpenAI Dot.

## Abstract

We prove that in every dimension $d\ge3$ a smooth strictly convex body of positive principal curvatures can have two distinct global centers for a positive mixture of two isotropic Gaussian kernels. The analytic radial kernel is strictly decreasing and its radial derivative divided by radius is strictly increasing. This shows that the kernel conditions of Sakata's positive result (2016) do not guarantee uniqueness for general convex bodies. A thin rectangular wedge produces two competing limiting profiles; a strict gap and an exchange of global maxima persist under smoothing.

A $k$-center of a convex body $K\subset\mathbb R^d$ is a global maximizer of the potential

$$
 P_{K,k}(x)=\int_K k(|x-u|)\,du.
$$

Sakata [4, Theorem 4.1 and Corollary 4.2, pp. 161–163] proves uniqueness for certain bodies of revolution under regularity and monotonicity conditions on $k$. He asks in [Remark 4.4, p. 163](https://www.impan.pl/shop/en/publication/transaction/download/product/92005#page=15) (arXiv v1, p. 11) whether a general convex body has a unique $k$-center, allowing additional kernel conditions if needed. We show that the stated kernel conditions alone are insufficient in the general convex-body case. We do not settle the separate axial-symmetry question or rule out other sufficient kernel conditions.

**Theorem 1.** For every integer $d\ge3$, there is a compact strictly convex body $K\subset\mathbb R^d$ with nonempty interior, $C^\infty$ boundary and strictly positive principal curvatures, and positive $a,b,\delta,\sigma$, with $\delta<\sigma$, for which the analytic kernel

$$
k(r)=a e^{-r^2/(2\delta^2)}+b e^{-r^2/(2\sigma^2)}
$$

has two distinct global centers of $K$. Moreover $k>0$, $k$ is strictly decreasing on $r>0$, and $k'(r)/r$ is strictly increasing there.

**Proof.** *Axis reduction.* Write $d=n+3$, $u=(t,y,z,v)$, with $v\in\mathbb R^n$. Throughout, $|u|^2=t^2+y^2+z^2+\sum_{i=1}^{n}v_i^2$ is the Euclidean squared norm and volume is ordinary product Lebesgue measure in these coordinates. Let $G_\rho(r)=\exp(-r^2/(2\rho^2))$. In the following, all bodies lie in $0\le t\le1$ and are invariant under $(t,y,z,v)\mapsto(t,-y,-z,-v)$.

For every positive $\rho$, the Gaussian potential is log-concave by Prékopa's marginal theorem: the indicator of a convex body and the Gaussian are jointly log-concave in the variables $x,u$ when the latter is evaluated at $x-u$. Its invariance under the same reflection (by a volume-preserving change of variable) and midpoint log-concavity imply that setting all transverse coordinates of $x$ to zero cannot decrease the potential. Moving an axial point outside the segment to the nearest endpoint also cannot decrease the potential, since it decreases the axial distance to every point of the body. The argument applies to each Gaussian separately, hence to every nonnegative combination of their potentials. It does not assert that the mixture is log-concave.

We use Prékopa's Theorem 6 and its convolution consequence, Theorem 7 [3, pp. 342–343]. The integrals are finite and continuous in their center by dominated convergence, as the body is compact and the Gaussian is bounded by one.

*The thin wedge.*

Set $f(t)=1-t/4$ and $p(t)=tf(t)$. For positive $w,\eta$, use the polytope

$$
K_{w,\eta}=\{(t,y,z,v):0\le t\le1,\ |y|\le wt,\ |z|\le\eta f(t),\ |v_i|\le\eta\ (1\le i\le n)\}.
$$

It is compact and convex by its affine inequalities, is invariant under the stated reflection and has $(1/2,0,0,0)$ in its interior. To treat all dimensions at once, the extra $n$ coordinates have fixed transverse width. Write

$$
M_\rho=\int_{\mathbb R}G_\rho(u)\,du,\qquad
M_\rho(A)=\int_{-A}^A G_\rho(u)\,du\quad(A\ge0).
$$

These masses are positive (for $A>0$); $M_\rho=\rho M_1$ and $M_\rho(A)=\rho M_1(A/\rho)$ by change of variable. Consequently $M_\rho(A)/M_\rho\to1$ whenever $A/\rho\to\infty$.

Take $w=h,\delta=h^2,\eta=h^3$, where $h=1/(k+1)$ tends to zero. Fix $\sigma=1/4$. By Fubini, the axial potential of the Gaussian of width $\rho$ equals

$$
M_\rho(\eta)^n\int_0^1G_\rho(s-t)M_\rho(wt)M_\rho(\eta f(t))\,dt .
$$

Normalize the potentials of widths $\delta,\sigma$ by the respective positive constants

$$
N_s=M_\delta(\eta)^n (M_\delta)^2(2\eta),\qquad
N_l=M_\sigma(\eta)^n(2w)(2\eta).
$$

Call the resulting axial functions $S_h,L_h$.

For the small kernel, put $A(t)=M_\delta(wt)/M_\delta$ and $B(t)=M_\delta(\eta f(t))/(2\eta)$. Then

$$
 S_h(s)=M_\delta^{-1}\int_0^1G_\delta(s-t)A(t)B(t)\,dt .
$$

We have $0\le A\le1$, and $0\le f(t)G_\delta(\eta)\le B(t)\le f(t)$ on $[0,1]$. For any $\epsilon>0$, split the integration at $|s-t|=\epsilon$. On the near part $f(t)\le f(s)+\epsilon/4$, and on the far part $G_\delta(s-t)\le G_\delta(\epsilon)$. Therefore, uniformly in $0\le s\le1$,

$$
 S_h(s)\le f(s)+\epsilon/4+G_\delta(\epsilon)/M_\delta.
$$

The final term is at most $2\delta/(\epsilon^2 M_1)$, since $e^x\ge x$ for $x>0$.

For any $[a_0,b_0]\subset(0,1)$, choose $0<\epsilon\le\min(a_0/2,1-b_0)$. Restricting the integral to $[s-\epsilon,s+\epsilon]$ gives, uniformly on this compact interval,

$$
 S_h(s)\ge (f(s)-\epsilon/4)
 G_\delta(\eta)\frac{M_\delta(wa_0/2)}{M_\delta}
 \frac{M_\delta(\epsilon)}{M_\delta}.
$$

Indeed $t\ge a_0/2$ there, and $f(t)\ge f(s)-\epsilon/4\ge0$. The three factors after the affine expression tend to one, since $\eta/\delta=h\to0$, $w/\delta=1/h\to\infty$, and $\epsilon/\delta\to\infty$. Taking $\epsilon$ arbitrarily small proves uniform convergence on compact interior intervals, together with the preceding uniform upper bound on the full segment.

For the large kernel, the factors $M_\sigma(wt)/(2w)$ and $M_\sigma(\eta f(t))/(2\eta)$ lie between $tG_\sigma(w)$ and $t$, and $f(t)G_\sigma(\eta)$ and $f(t)$, respectively. Thus for

$$
L(s)=\int_0^1p(t)G_{1/4}(s-t)\,dt
$$

we have $G_\sigma(w)G_\sigma(\eta)L(s)\le L_h(s)\le L(s)\le1$, uniformly even for all real $s$. In particular $L_h\to L$ uniformly.

*A strict convexity gap, then an exchange.*

Let $H(t)=e^{-8t^2}$, $J(s)=\int_{s-1}^sH(t)\,dt$. Integration by parts with $H'(t)=-16tH(t)$ gives

$$
 L(s)=(p(s)-1/64)J(s)+(1-s/4)H(s)/16-(1-(s+1)/4)H(s-1)/16.
$$

Differentiating this explicit expression yields

$$
\begin{aligned}
L'(s)&=(1-s/2)J(s)+(H(s-1)-H(s))/32-3H(s-1)/4,\\
L''(s)&=-J(s)/2+H(s)+(12(s-1)-1/2)H(s-1).
\end{aligned}
$$

Here $1/8\le J(0)\le1$, the lower bound following by integrating $H\ge1/2$ on $[-1/4,0]$ using $e^{-x}\ge1-x$; also $e^8>25$. These inequalities give $L'(0)>0$ and $L''(0)>0$. Continuity supplies $0<r<1$, $\gamma>0$ for which $L$ is strictly increasing and $L(s)-\gamma s^2/2$ convex on $[0,r]$.

Write $I_-=[0,r/3]$, $J_0=[r/3,2r/3]$, $I_+=[2r/3,1]$, and set $s_0=r/6,s_1=5r/6,\Lambda=16/r$. For all $0\le\lambda\le\Lambda$ the function $\lambda f+L$ is below its chord joining $s_0,s_1$, on $J_0$, by at least $\gamma(s-s_0)(s_1-s)/2\ge\gamma r^2/72$. At $\lambda=0$ the value at $r$ strictly exceeds all values on $I_-$. At $\lambda=\Lambda$, $f(s_0)-f(s)\ge r/8$ on $I_+$, so the total difference is at least $2-1=1$ by $0\le L\le1$.

These three comparisons are uniformly strict. Let

$$
e=\frac{\min\{\gamma r^2/72,L(r)-L(r/3),1\}}{4(\Lambda+1)}>0.
$$

They remain strict for any continuous $S,T$ with $S\le f+e$ on $[0,1]$, $S\ge f-e$ on $[s_0,s_1]$, and $|T-L|\le e$ on $[0,1]$, since the comparison errors are at most $2(\Lambda+1)e$. The functions $\lambda S+T$ then have no maximum on $J_0$. Consider the graph of global maximizers in $[0,\Lambda]\times[0,1]$. It is compact, by continuity and the defining comparison against each point of the segment. Its intersections with $[0,\Lambda]\times I_-$ and $[0,\Lambda]\times I_+$ have compact projections onto the parameter interval. These projections cover the interval, with the left endpoint in the right projection alone and the right endpoint in the left projection alone. Connectedness implies a common interior parameter $\lambda_*$. At this parameter there are distinct global maximizers on the two separated sides.

*Smooth bodies and selection of the scales.*

Choose $h>0$ from the given sequence small enough that the three profile estimates hold with $e/2$ in place of $e$, and $\delta<\sigma$. Fix the resulting polytope, Gaussian scales and normalization constants.

List the affine facet inequalities of the polytope as $\ell_i(x)\le0$, and put $c=(1/2,0,0,0)$. For $m=k+1\to\infty$ define the inner bodies

$$
 K_m=\{x:F_m(x)\le1\},\qquad
 F_m(x)=\sum_i\exp(m\ell_i(x))+|x-c|^2/m.
$$

Every term is nonnegative, so $F_m(x)\le1$ implies each facet inequality. The bodies are compact as closed subsets of the wedge, convex by the convexity of the summands, invariant under the transverse reflection (which permutes the paired inequalities), and have nonempty interior eventually since $F_m(c)\to0$. As a compact convex set with nonempty interior, each such body is the closure of its interior, by taking segments from an interior point.

These are regular smooth sublevels, not just convex approximations. For any direction $v\ne0$, the second derivative of $F_m(x+tv)$ with respect to $t$ is the sum of nonnegative exponential terms and $2|v|^2/m>0$. Thus $F_m$ is strictly convex, and any open segment between distinct points of $K_m$ lies in the strict sublevel, hence the interior. At a boundary-level point $x$ with $F_m(x)=1$ its derivative cannot vanish: the supporting tangent inequality, or the elementary inequality $e^u\ge1+u$ term by term, gives

$$
 F_m(c)\ge F_m(x)+DF_m(x)[c-x]+|c-x|^2/m.
$$

The strict inequality $F_m(c)<1$ therefore excludes zero gradient. The boundary is exactly the level $F_m=1$: points of the strict sublevel are interior, and an interior point at level one would be a local maximum of $F_m$, contrary to its nonzero gradient. The regular level set theorem gives $C^\infty$ boundary. Use the convention that principal curvatures are eigenvalues of the derivative of the outward unit normal, so a sphere has positive curvatures. With $N=\nabla F_m/|\nabla F_m|$, differentiating gives $\langle DN(v),u\rangle=D^2F_m(v,u)/|\nabla F_m|$ for tangent $u,v$, since the derivative of the normalizing factor contributes a vector parallel to $\nabla F_m$. The restriction of the positive Hessian is positive definite, so all principal curvatures are positive. Their positive lower bound is uniform on the compact boundary.

Every interior point of the wedge satisfies all facets strictly (otherwise a small move farther from $c$ violates the corresponding inequality). Hence $F_m(x)\to0$ there. The wedge's boundary has Lebesgue measure zero, and dominated convergence applied to the indicator of the missing portion gives $|K_{w,\eta}\setminus K_m|\to0$. As the Gaussian kernels lie in $[0,1]$, this missing volume bounds the difference of each potential uniformly over all centers. Take $m$ sufficiently large that the missing volume is less than $\min(N_s,N_l)e/2$ and $F_m(c)<1$. The normalized small and large potentials of $K_m$ therefore satisfy exactly the three robust comparison hypotheses above. This yields a positive parameter $\lambda_*\in(0,\Lambda)$ and two separated maxima. The axis reduction makes them global in the whole space. Choose

$$
a=\lambda_*/N_s,\quad b=1/N_l .
$$

The resulting analytic kernel is positive and strictly decreasing for positive $r$; moreover

$$
\frac{k'(r)}r=-\frac a{\delta^2}G_\delta(r)-\frac b{\sigma^2}G_\sigma(r)
$$

is strictly increasing on $r>0$. Both $k$ and $k'$ are bounded near zero, giving Sakata's regularity condition $C^1_\alpha$ with $\alpha=d+2$ ([4, Eq. (2.2), p. 153]). This finishes the construction.

$\square$

## Related work and scope
A single Gaussian has only one maximizing center in a convex body. The stronger strict log-concavity follows from O'Hara and Sakata [2, Proposition 3.16, arXiv v2, p. 17], by taking the initial function to be the indicator of the body and heat time $\rho^2/2$. For completeness, Prékopa log-concavity forces a segment of maxima if there are two distinct maxima. The restriction of the potential to their line is entire: at $x=x_0+tv$, factor the integrand as

$$
 e^{-t^2|v|^2/(2\rho^2)}\,
 e^{-|x_0-u|^2/(2\rho^2)}\,
 e^{-t\langle x_0-u,v\rangle/\rho^2}.
$$

The last exponential series converges absolutely and uniformly for $t$ in each compact complex disk, uniformly in $u\in K$, so termwise integration is valid. An entire restriction constant on a segment is constant along the line. But the maximum is positive and the integral decays to zero along the line by boundedness of $K$. The two-scale mixture need not inherit log-concavity. The Riesz-potential results of O'Hara [1] and the Poisson-kernel uniqueness theorem of Sakata [5] concern different kernel families, and neither is refuted here. Sakata's disjoint-disc examples in [4] are not convex.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/d3398aee7f7481a7af4e6c6c774bd408fdba7332/results/convex-geometry-and-geometric-probability/sakata-two-gaussian-convex-k-centers/lean) uses the product coordinates $\mathbb R\times\mathbb R\times\mathbb R\times\mathbb R^n$, $d=n+3$. The ambient product norm is not Euclidean, but the radial integrand uses the square root of the sum of coordinate squares; topology and volume are the usual Euclidean ones. The sole established premise is Prékopa's marginal log-concavity in midpoint form for each Gaussian separately. Lean proves the integral formula, axis reduction, profile limits, exchange of global maxima, smoothing and perturbation, and kernel conditions. It verifies strict convexity, a smooth defining function, frontier equal to its level set, nonvanishing derivative at level one and strictly positive second directional derivatives in every nonzero direction. Positive principal curvatures follow as in the proof from the regular level set and the outward unit normal derivative; curvature objects themselves are not formalized. The contextual single-Gaussian uniqueness argument is not separately formalized. All 24 modules were independently replayed and the 20 Main axiom reports contain only standard Lean axioms, with Prékopa's theorem as a typed premise.

## AI Usage
OpenAI Dot developed the argument, refined its exposition and formalized it. Alexey Kravatskiy directed and curated the work.

## AI Reviewers
Independent AI reviewers checked sources, the proof and its formal correspondence, and replayed the Lean modules. No human peer review is claimed.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/417945eb78253bce23256bcf717a635383c2ad90/results/convex-geometry-and-geometric-probability/sakata-two-gaussian-convex-k-centers/note.pdf) used rounded sections, a small-width limit and abstract smoothing. We keep the two-scale mechanism with rectangular sections, fixed broad width and explicit smooth inner sublevels, and add formal verification. The scope is unchanged.

## References

[1] Jun O'Hara. Renormalization of Potentials and Generalized Centers. *Advances in Applied Mathematics*, 48:365–392, 2012. [doi:10.1016/j.aam.2011.09.003](https://doi.org/10.1016/j.aam.2011.09.003) · [arXiv:1008.2731v8](https://arxiv.org/abs/1008.2731v8)

[2] Jun O'Hara and Shigehiro Sakata. Strict Power Concavity of a Convolution. *Annali di Matematica Pura ed Applicata*, 201:1553–1575, 2022. [doi:10.1007/s10231-021-01170-x](https://doi.org/10.1007/s10231-021-01170-x) · [arXiv:2005.00230v2](https://arxiv.org/abs/2005.00230v2)

[3] András Prékopa. [On Logarithmic Concave Measures and Functions](https://acta.bibl.u-szeged.hu/14411/1/math_034_335-343.pdf). *Acta Scientiarum Mathematicarum (Szeged)*, 34:335–343, 1973.

[4] Shigehiro Sakata. Experimental Investigation on the Uniqueness of a Center of a Body. *Annales Polonici Mathematici*, 118(2–3):149–171, 2016 (published online 9 January 2017). [doi:10.4064/ap4047-12-2016](https://doi.org/10.4064/ap4047-12-2016) · [arXiv:1603.02926v1](https://arxiv.org/abs/1603.02926v1)

[5] Shigehiro Sakata. Every Convex Body Has a Unique Illuminating Center. *Journal of Geometry*, 108:655–662, 2017. [doi:10.1007/s00022-016-0365-8](https://doi.org/10.1007/s00022-016-0365-8)
