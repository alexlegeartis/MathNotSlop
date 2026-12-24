# The problem and the disk model

Let $D$ be a simply connected planar domain with a Green function,
$\beta$ a Martin boundary point, and $L_D(x)$ the expected lifetime of
Brownian motion from $x$ conditioned to exit at $\beta$. Theorem 2.1 of
(Philip S. Griffin, McConnell, and Verchota 1993) proves strict
monotonicity away from $\beta$ on hyperbolic geodesics for finite-area
$D$. Corollary 2.4 gives a nonstrict boundary comparison without the
finite-area assumption. Their Remark 2.5 (p. 235) asks whether the
strict maximum principle remains true for infinite-area domains with
finite maximum expected lifetime.

Normalize a conformal map $\Phi$ from the unit disk onto $D$ so that
$\Phi(0)=x$ and $\Phi(1)=\beta$ in the Martin compactification, and
write $F=\Phi'$. With the Brownian generator $\Delta/2$, the expected
lifetime from real $a$ in disk coordinates is
$$L(a)=\frac{1}{K^1(a)}\int_{\mathbb D}G^a(z)K^1(z)|F(z)|^2\,dA(z),
 \quad
 G^a(z)=\frac1\pi\log\left|\frac{1-az}{z-a}\right|,
 \quad
 K^1(z)=\frac{1-|z|^2}{|1-z|^2}.$$ Here $dA$ is ordinary planar area and
$K^1(0)=1$.


**Theorem 1**. *If $L(0)<\infty$, then $L(a)$ is finite for all interior
starting points and $$-L'(0)>\frac{|F(0)|^2}{4}.$$ Consequently $L_D$
strictly increases along a geodesic away from the terminal point
$\beta$, with derivative greater than $\operatorname{rad}_D(x)^2/4$ in
hyperbolic arclength $ds=|dz|/(1-|z|^2)$. If $\alpha$ is the other
boundary end of that geodesic, then
$L_D(x)<\mathbb E^\beta_\alpha\tau$.*


# Finite lifetime suffices for the derivative

Set $A(z)=F(z)/(1-z)=\sum_{k\ge0}a_kz^k$. Angular Parseval and radial
integration give $$L(0)=\frac12\sum_{k\ge0}
 \left(\frac1{(k+1)^2}-\frac1{(k+2)^2}\right)|a_k|^2.
\tag{1}$$ No unweighted area integrability is required.

To differentiate at zero, fix a compact subdisk around zero. Off it the
explicit identity $$G^a(z)=\frac1{2\pi}\log\left(1+
 \frac{(1-a^2)(1-|z|^2)}{|z-a|^2}\right)$$ shows that $G^a$ and its real
$a$-derivative are $O(1-|z|^2)$ uniformly for sufficiently small $a$.
Multiplication by $K^1|F|^2$ yields an integrable dominating function
because $-\log|z|\ge (1-|z|^2)/2$ and $L(0)<\infty$. The compact
interior part has smooth bounded density; its translated logarithmic
singularity is differentiable by a smooth cutoff and integration by
parts (its first spatial derivative is locally integrable). The same
exterior comparison, followed by local integrability of the logarithm,
proves finiteness at any fixed interior starting point.

Thus the derivative calculation of (Philip S. Griffin, McConnell, and
Verchota 1993, Eq. (2.3)) applies under (1). Explicitly the derivative
at zero of $G^a$ is $\pi^{-1}\operatorname{Re}(1/z-z)$, and
$(K^1)'(0)=2$. Angular integration selects neighboring coefficients of
$A$ and gives $$L'(0)=2\operatorname{Re}\sum_{k\ge1}
 \frac{a_{k-1}\overline{a_k}}{k(k+1)(k+2)}
 -\sum_{k\ge0}\left(\frac1{(k+1)^2}-\frac1{(k+2)^2}\right)|a_k|^2 .
\tag{2}$$ For instance the cross-term radial integral is
$\int_0^1 (1-r^2)^2 r^{2k-1}dr=1/[k(k+1)(k+2)]$. Absolute convergence
follows from (1) and weighted Cauchy–Schwarz.

Completion of squares in (2) gives the exact identity
$$-L'(0)=\frac{|a_0|^2}{4}
 +\sum_{k\ge1}\frac1{k+1}
 \left|\frac{a_{k-1}}{k}-\frac{a_k}{k+2}\right|^2 .
\tag{3}$$ If equality held in the nonstrict lower bound, then
$a_k=(k+1)(k+2)a_0/2$ for every $k$. Since $a_0=\Phi'(0)\ne0$, this
violates (1). Thus the inequality is strict. Disk automorphisms recenter
(3) at every interior point and reverse the coordinate direction for
movement away from $\beta$. The hyperbolic arclength normalization gives
conformal radius $|F(0)|$ at the recentered point. Finally choose an
interior point closer to $\alpha$ on the same geodesic: its lifetime is
strictly greater than $L_D(x)$, and is at most
$\mathbb E^\beta_\alpha\tau$ by the general nonstrict Corollary 2.4 in
(Philip S. Griffin, McConnell, and Verchota 1993). This answers the
original infinite-area question.

# Sharpness of the derivative constant

For $T>0$, define $$F_T(z)=\frac1T\int_0^T\frac{ds}{(1-r_s z)^2},
 \qquad r_s=1-e^{-s},\qquad
 \Phi_T(z)=\int_0^z F_T(\zeta)\,d\zeta.$$ For $0\le r<1$, the real part
of $(1-z^2)/(1-rz)^2$ is positive in the disk: on the unit circle it is
$2(1-r^2)\sin^2\theta/|1-re^{i\theta}|^4$, nonnegative and not
identically zero. Thus $\Phi_T(\tanh w)$ has derivative of positive real
part on the convex strip $|\operatorname{Im}w|<\pi/4$, proving
univalence by integration along line segments. For finite $T$, $F_T$ is
bounded, so its conformal image is bounded and has finite area. Also
$F_T(0)=1$.

Let $$c_k(r)=\frac{2}{(k+1)(k+2)}\sum_{j=0}^k(j+1)r^j,
 \qquad \bar c_k=\frac1T\int_0^T c_k(r_s)\,ds .$$ The coefficients of
$F_T/(1-z)$ are $a_k=(k+1)(k+2)\bar c_k/2$. We have $\bar c_0=1$,
$\bar c_k\downarrow0$, and
$$c_{k-1}(r)-c_k(r)=\frac2{k+2}(c_{k-1}(r)-r^k).$$ Writing $t=k(1-r)$
gives $$(k+1)(c_{k-1}-c_k)\le C\min(t,t^{-2}).$$ Indeed
$c_{k-1}-r^k\le1-r^k\le t$; and $c_{k-1}\le2/[k(k+1)(1-r)^2]$ by the
infinite geometric derivative sum. Since $ds=-dt/t$, averaging shows
$\sup_k(k+1)(\bar c_{k-1}-\bar c_k)\le C'/T$. Therefore the square sum
in (3) is $$\frac14\sum_{k\ge1}(k+1)(\bar c_{k-1}-\bar c_k)^2
 \le\frac{C'}{4T}\sum_{k\ge1}(\bar c_{k-1}-\bar c_k)
 =\frac{C'}{4T}.$$ Letting $T\to\infty$ proves sharpness of the
universal coefficient $1/4$.

# Scope and related work

The original finite-area derivative inequality and general nonstrict
comparison are due to Griffin, McConnell and Verchota. Our contribution
is the finite-lifetime extension, exact square identity, and sharp
derivative coefficient. Griffin–Verchota–Vogel (P. S. Griffin, Verchota,
and Vogel 1993) develop area-distortion estimates and use the nonstrict
boundary comparison; Bañuelos–Carroll (Bañuelos and Carroll 2000) study
related extremal lifetime inequalities. The present weighted extension
concerns the explicit strictness question; no multiply connected
conclusion is asserted.

# AI Usage

OpenAI Dot derived the weighted integrability extension, completion of
squares and sharp conformal family, and drafted the note.

# AI Reviewers

Independent OpenAI review checked the primary question, Green kernel
derivative, weighted coefficient series, sharpness and univalence. The
exact question was screened against Left to Solve; no match was found.

## References

Bañuelos, Rodrigo, and Tom Carroll. 2000. “Extremal Problems for
Conditioned Brownian Motion and the Hyperbolic Metric.” *Annales de
l’Institut Fourier* 50 (5): 1507–32. <https://doi.org/10.5802/aif.1798>.



Griffin, P. S., G. C. Verchota, and A. L. Vogel. 1993. “Distortion of
Area and Conditioned Brownian Motion.” *Probability Theory and Related
Fields* 96: 385–413. <https://doi.org/10.1007/BF01292679>.



Griffin, Philip S., Terry R. McConnell, and Gregory Verchota. 1993.
“Conditioned Brownian Motion in Simply Connected Planar Domains.”
*Annales de l’Institut Henri Poincaré, Probabilités Et Statistiques* 29
(2): 229–49. <https://www.numdam.org/item/AIHPB_1993__29_2_229_0/>.


