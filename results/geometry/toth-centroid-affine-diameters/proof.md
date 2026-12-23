# The centroid question

An affine diameter joins points on distinct parallel supporting hyperplanes. After stating that any regular point in his sense lies on at least $n+1$ affinely independent affine diameters, Tóth writes (Tóth 2009, 289):

> “it is not known whether or not the centroid has this property.” *Gábor Tóth, [*Asymmetry of convex sets with isolated extreme points*](https://math.camden.rutgers.edu/files/Toth_013.pdf#page=3), online 2008, printed 2009, p. 289*

The question is reiterated in 2014 (Tóth 2014, 306), explicitly apart from regularity. We disprove even the count $n+1$ at the centroid.



**Theorem 1**. *For every $n\ge3$, there are real-analytic convex bodies arbitrarily close to the ball in the smooth topology, with everywhere positive principal curvatures and constant width $2$, for which exactly one affine diameter passes through the volume centroid.*



# An odd height with zero first moment

Write $u=(x_1,\ldots,x_{n-1},s)\in S^{n-1}$, and set $$W(r)=\frac{\int_0^r(1-v^2)^{(n-1)/2}\,dv}
           {\int_0^1(1-v^2)^{(n-1)/2}\,dv}\quad(0\le r\le1).$$ Choose a smooth $\beta:[0,1/2]\to[0,\pi]$ identically zero near $0$ and identically $\pi$ near $1/2$. Define $\gamma(t)=\beta(t)$ on the first half of $[0,1]$ and $\gamma(t)=\pi+\beta(t-1/2)$ on the second half. Then $\int_0^1e^{i\gamma(t)}dt=0$ by cancellation between the halves. The phase $\theta(s)=\gamma(W(|s|))$ is even and smooth, including near $s=0$ and the poles, where it is constant.

The function $f_0(u)=x_1\cos\theta(s)-x_2\sin\theta(s)$ is the first coordinate of the map rotating the first two coordinates by $\theta(s)$ and leaving all others fixed. That map is an antipodal-equivariant diffeomorphism, with inverse given by the opposite rotation. Thus $f_0$ is odd and has exactly two critical points, both nondegenerate. Its spherical first moment is zero. Indeed, the latitude at $s$ has integration weight $(1-s^2)^{(n-3)/2}ds$ in unit-sphere coordinates, and the latitude averages of $x_1^2,x_2^2$ are $(1-s^2)/(n-1)$. Mixed moments vanish. Only the first two components of $\int u f_0(u)\,d\sigma$ could be nonzero. Evenness in $s$ and the substitution $t=W(s)$ for $s\ge0$ reduce them to the two parts of $\int_0^1e^{i\gamma(t)}dt$.

To use an analytic perturbation, approximate $\cos\theta(s)$ and $-\sin\theta(s)$ in $C^2$ by even polynomials $P,Q$. One may uniformly approximate their even second derivatives by even polynomials and then integrate twice, matching the value and the zero first derivative at zero. Subtract the weighted mean of each polynomial against $(1-s^2)^{(n-1)/2}ds$; this preserves arbitrarily close approximation and the exact moment identity for $f(u)=x_1P(s)+x_2Q(s)$. A sufficiently $C^2$-close approximation has precisely the two critical points in question: the gradient is bounded away from zero outside small neighborhoods of the extrema of $f_0$, and in small coordinate balls around them the Hessian is uniformly definite and the extremum persists inside.

# The centroid and the diameter count

For small $\epsilon>0$, $h=1+\epsilon f$ is the support function of a positively curved analytic body $K_\epsilon$. Indeed, $\nabla^2 h+hI$ is positive definite on the sphere and the positively homogeneous extension of $h$ is convex. In normal coordinates the boundary point is $p=hu+\nabla h$ and the area density is $\det(\nabla^2h+hI)$. The width is $2$ because $f$ is odd.

Let $c_\epsilon$ be the actual volume centroid. The divergence theorem gives $$\int_{K_\epsilon}x\,dx
 =\frac{1}{n+1}\int_{S^{n-1}}p\,h\,\det(\nabla^2h+hI)\,d\sigma.$$ At first order in $\epsilon$, the integrand is $\nabla f+(\Delta f+(n+1)f)u$, in addition to its zeroth-order term $u$. Integration by parts with the coordinate height functions gives $\int\nabla f=(n-1)\int f u$ for the spherical gradient as an ambient vector, and $\int (\Delta f)u=-(n-1)\int fu$. The first variation of the moment is therefore $\int fu=0$. Since the zeroth-order moment is zero and the volume tends to the volume of the ball, $c_\epsilon=O(\epsilon^2)$.

After translation by $-c_\epsilon$, the support is $1+\epsilon g$ with $g=f-(c_\epsilon/\epsilon)\cdot u$. This is odd and $C^2$-close to $f$, so it has exactly two critical points, antipodal by oddness. Every affine diameter is the chord of the unique exposed points for a pair of opposite normals. Since $\nabla g(-u)=\nabla g(u)$ as ambient tangent vectors, those two points are $$\pm u+\epsilon\{g(u)u+\nabla g(u)\}.$$ The line has transverse offset $\epsilon\nabla g(u)$ from zero. When this offset vanishes, the chord itself contains zero, since $|\epsilon g(u)|<1$. There is therefore exactly one such unoriented chord through the translated centroid, from the two antipodal critical normals. This proves the theorem.

# Related Work and Scope

This resolves the question about the prescribed centroid. It does not settle Grünbaum’s conjecture about existence of a common point with the point free, or a separately restricted planar question. The latitude twist is related to our earlier section-centroid construction, but here the cancellation is of the first spherical moment of a support perturbation. Targeted searches did not locate an intervening exact answer.

# AI Usage

OpenAI Dot developed the application of the latitude twist, the exact first moment cancellation, the analytic approximation, and the support-function and centroid argument, and drafted this note.

# AI Reviewers

A separate OpenAI review checked the exact primary scope, the latitude and moment calculation, critical-point stability, the first variation at the ball, and the count through the actual centroid.





Tóth, Gábor. 2009. “Asymmetry of Convex Sets with Isolated Extreme Points.” *Proceedings of the American Mathematical Society* 137 (1): 287–95. <https://doi.org/10.1090/S0002-9939-08-09499-9>.





———. 2014. “Minimal Simplices Inscribed in a Convex Body.” *Geometriae Dedicata* 170: 303–18. <https://doi.org/10.1007/s10711-013-9882-x>.




