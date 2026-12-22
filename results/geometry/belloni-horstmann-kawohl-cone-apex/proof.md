# The conjectures and the area functional

Pleijel asked how the apex of a cone of least surface area for a fixed base and height depends on that base (Pleijel 1955). Cheng characterized the two limiting centers for smooth strictly convex bases (Cheng 1992). Belloni, Horstmann, and Kawohl studied reflected polygons and formulated two further conjectures (Belloni, Horstmann, and Kawohl 2007, Conjectures 1–2, author manuscript p. 16). The first asserts that, if the set of centers of maximally inscribed circles is not a singleton, the minimizing apex foot lies in that set at each height. The second proposes that their Eq. (3), the vanishing first harmonic of $$(\lambda+\lambda'')(\lambda^{-2}-\lambda)$$ for the support function $\lambda$, suffices for height independence. We refute these two conjectures; we do not claim a first solution of Pleijel’s original problem.

For a planar convex body $K$, let $\mu$ be the boundary arclength measure pushed to outward unit normals $u$, and put $d_x(u)=h_K(u)-x\cdot u$ for $x\in K$. The lateral area of the cone with apex foot $x$ and height $h>0$, and its gradient, are $$A_h(x)=\tfrac12\int \sqrt{h^2+d_x^2}\,d\mu,\qquad
 \nabla A_h(x)=-\tfrac12\int u f_h(d_x)\,d\mu,\qquad
 f_h(d)=\frac{d}{\sqrt{h^2+d^2}} .$$ Indeed, use the boundary arclength and the fraction $s$ of a generator from apex to boundary as parameters. The area element is $s\sqrt{h^2+d_x^2}\,ds$ times arclength. The parametrization is injective off the apex, as $s$ is given by height. The base area is constant. Since $f_h'>0$ and the normals span the plane in measure, $A_h$ is strictly convex, with a unique minimizer $x_h$ on $K$. For the span assertion, if all normals were perpendicular to a fixed nonzero vector, the arclength tangent would be parallel to that vector almost everywhere and the closed boundary would lie in a line.

# The clipped rectangle

Set $K=[-3,3]\times[-1,1]\cap\{x+y\le3\}$. The largest inscribed circles have radius $1$, with centers exactly $[-2,3-\sqrt2]\times\{0\}$, by the distances to the five supporting lines. All these points are interior. The bottom, top, diagonal, right and left edges, respectively, have lengths $6,5,\sqrt2,1,2$ and outward normals $(0,-1),(0,1),(1,1)/\sqrt2,(1,0),(-1,0)$.

At $(t,0)$ in the center interval, the diagonal distance $d=(3-t)/\sqrt2$ is at least $1$, and the vertical gradient is $-\tfrac12(f_h(d)-f_h(1))$. Since $f_h$ is strictly increasing, only the right endpoint could be stationary. There its horizontal gradient is $$\tfrac12\bigl(2f_h(6-\sqrt2)-f_h(\sqrt2)-f_h(1)\bigr)>0.$$ Thus no point of the inball-center interval minimizes at any positive height.

# Limits and the all-height criterion

As $h\to\infty$, the normalized objectives converge uniformly on $K$ to $Q(x)=\int d_x^2\,d\mu$ by $2h(\sqrt{h^2+d^2}-h)\to d^2$ uniformly for bounded $d$. Strict convexity and compactness give convergence of $x_h$ to the unique minimizer of $Q$.

As $h\downarrow0$, the identity $\int d_x\,d\mu=2|K|$ gives the normalized objectives $$\frac{2(A_h(x)-|K|)}{h^2}
 =B_h(x):=\int\frac{d\mu}{\sqrt{h^2+d_x^2}+d_x},$$ increasing to $B_0(x)=\tfrac12\int d_x^{-1}\,d\mu$. The latter is finite and strictly convex in the interior, lower semicontinuous by Fatou, and infinite at every boundary point $x$. To see the last fact, at arclength $s$ from $x$ the distance $d_x(u)=(y(s)-x)\cdot u$ is at most $|y(s)-x|\le s$, so the reciprocal is not integrable. If $x_{h_i}\to x_*$ for $h_i\to0$, then for each fixed $t>0$ and all sufficiently large $i$, $$B_t(x_{h_i})\le B_{h_i}(x_{h_i})\le B_0(y)\qquad(y\in\operatorname{int}K).$$ Pass to the limit first in $i$ and then as $t\downarrow0$. This gives the unique minimizer of $B_0$ as the limit of $x_h$; in particular a common all-height minimizer must be interior.



**Theorem 1**. *An interior point $x$ minimizes at every height if and only if the pushforward of the vector measure $u\,d\mu(u)$ under the support-distance map $d_x$ is zero.*



Sufficiency follows by inserting $f_h$ into the gradient. For necessity, expand $h\nabla A_h(x)$ in the variable $h^{-2}$ for sufficiently large $h$. Its coefficients are nonzero binomial multiples of $\int d_x^{2j+1}u\,d\mu$, $j\ge0$, all of which must vanish. On the compact interval of positive distances, functions $d\mapsto d\,p(d^2)$, with $p$ polynomial, are uniformly dense in the continuous functions. Approximate $s\mapsto F(\sqrt s)/\sqrt s$ on the squared interval to see this. The measures therefore vanish. For a polygon the criterion is cancellation of the sum of edge-length-weighted normals within every equal-distance group.

# Equal endpoint centers are not enough

Consider an analytic, even support function $\lambda(\theta)>0$ with $\rho=\lambda+\lambda''>0$. It defines a strictly convex body with $d\mu=\rho\,d\theta$: the curve $\gamma=\lambda u+\lambda'u'$ satisfies $\gamma'=\rho u'$, and its scalar product with $u(\beta)$ increases up to $\theta=\beta$ on the preceding half-circle and decreases on the next. Thus it has the stated support function and normal arclength measure. For $j=-2,1,3$ set $$F_j(\lambda)=\int_0^{2\pi}\rho\,\lambda^j\cos\theta\,d\theta.$$ The corresponding sine integrals vanish by reflection. If $F_{-2}=F_1=0$, the gradients of $B_0$ and $Q$ vanish at the origin, so both endpoint centers are the origin. Eq. (3) holds as well. If $F_3\ne0$, the exact all-height criterion fails for the origin, and no other point can be a common minimizer because of the endpoint limits.

To realize these moments, fix $t=1/10$ and take $\lambda_0=1+t\cos2\theta$, $\rho_0=1-3t\cos2\theta$. All three moments vanish there by $\pi$-periodicity. Variation by $\eta$ and two integrations by parts give $dF_j[\eta]=\int\eta\,U_j$, where $$U_j=\big[(\lambda_0^j)''+j\rho_0\lambda_0^{j-1}\big]\cos\theta
       -2(\lambda_0^j)'\sin\theta .$$ These functions are even and analytic for real $\theta$. For $j=1,3$ they have distinct top Fourier degrees $2j+1$, with coefficients $-(4j^2+7j)(t/2)^j/2$ at $e^{i(2j+1)\theta}$. This follows by taking the top modes of $\lambda_0$ and $\rho_0$, whose coefficients are $t/2$ and $-3t/2$. In contrast, at a complex zero of $\lambda_0$, which is simple and has $\cos\theta\ne0$, the term $(\lambda_0^{-2})''\cos\theta$ in $U_{-2}$ has a pole of order four and the others have order at most three. Hence $U_{-2}$ is not a trigonometric polynomial, and the three $U_j$ are linearly independent.

On the family $\lambda=\lambda_0+\sum_{j}a_jU_j$, the derivative matrix of the three moments at zero is the positive definite Gram matrix $(\int U_jU_k)_{j,k}$. The inverse function theorem realizes $(F_{-2},F_1,F_3)=(0,0,\delta)$ for any sufficiently small nonzero $\delta$, preserving strict positivity of $\lambda$ and $\rho$. This refutes the second conjecture even when its condition is strengthened to simultaneous vanishing of the separate endpoint moments.

# AI Usage

OpenAI Dot constructed the clipped rectangle, derived the support-distance cancellation criterion, and proved the analytic support perturbation that fixes both endpoint centers.

# AI Reviewers

An independent OpenAI reviewer checked the conjecture statements, polygon gradient, endpoint limits, and Fourier and complex-pole independence used in the perturbation.





Belloni, Marino, Dirk Horstmann, and Bernd Kawohl. 2007. “Cones Based on Reflection Symmetric Convex Polygons: Remarks on a Problem by A. Pleijel.” *Forum Mathematicum* 19 (5): 933–53. <https://doi.org/10.1515/FORUM.2007.036>.





Cheng, B. N. 1992. “On a Problem of A. Pleijel.” *Geometriae Dedicata* 44 (2): 139–45.





Pleijel, Arne. 1955. “Problem 16.” *Mathematica Scandinavica* 3: 306. <https://geodesic.mathdoc.fr/item/MS2_1955__3_165601/>.




