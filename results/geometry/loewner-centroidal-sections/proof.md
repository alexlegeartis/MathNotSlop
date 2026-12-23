# Priority correction (23 December 2026)

The version posted on 22 December incorrectly described dimensions three and four as previously open. Xiong and Yang settled them in [Theorem 1.1 of arXiv:2606.19865v1](https://arxiv.org/html/2606.19865v1#S1), posted on 18 June 2026. The joint version by Wang, Xiong and Yang appeared on 31 July 2026 and contains the full answer (Wang, Xiong, and Yang 2026); it credits the independent work of Wang and of Xiong–Yang. We retain our proof as a reproduction with a different choice of phase, not as the solution of an open problem.

# Original question

For a convex body $K\subset\mathbb R^n$, write $c(K)$ for its centroid and $\mu(K)$ for the number of hyperplanes through $c(K)$ whose sections also have centroid $c(K)$. The sections are measured in their own hyperplanes, and opposite normals define one section. Grünbaum asked in 1961 whether $\mu(K)\geq n+1$ (Grünbaum 1961). Loewner asked for the sharp minimum:

> In modern notation (paraphrase): what is the minimum of $\mu(K)$ over all convex bodies $K\subset\mathbb R^n$? *Loewner, Problem 28, Copenhagen colloquium (1965), published 1967, p. 323 (Loewner 1967); formulation in [Myroshnychenko–Tatarko–Yaskin, Problem 2](https://arxiv.org/html/2404.15188v2) (Myroshnychenko, Tatarko, and Yaskin 2025).*

# Related Work

The planar value is classical. Myroshnychenko, Tatarko and Yaskin proved $\mu(n)=1$ for $n\geq5$ using non-intersection bodies (Myroshnychenko, Tatarko, and Yaskin 2025). Other 2026 papers record the then-open dimensions three and four (Huang et al. 2026; Haddad, Jiménez, and Villa 2026); for the complete solution see (Wang, Xiong, and Yang 2026, Theorem 1.1). The proof below uses the same weighted latitude twist, hemispherical transform, and Morse-stability argument as (Wang, Xiong, and Yang 2026, Lemmas 3.7–3.8 and proof of Theorem 1.1). It also uses the same exact-centering radial power. The explicit cosine phase, fixed by a Bessel zero, replaces their smooth half-shift phase; finite harmonic approximation gives analytic examples. Analytic approximation is available from the same open $C^2$ argument and does not change the answer to Loewner’s question. Grünbaum’s separate question about allowing a point other than $c(K)$ is not considered here.

# Centroidal sections as critical points

Translate $c(K)$ to the origin and write $\rho$ for the radial function, which is positive and continuous. With the ordinary surface measure on the relevant spheres, polar integration gives $$\int_K x\,dx=\frac{1}{n+1}\int_{S^{n-1}}\theta\rho(\theta)^{n+1}\,d\theta,
  \qquad
  \int_{K\cap u^\perp}x\,dx=
  \frac1n\int_{S^{n-1}\cap u^\perp}\theta\rho(\theta)^n\,d\theta.$$ Use the signed hemispherical transform $$(\mathcal H f)(u)=\int_{S^{n-1}}
          \operatorname{sgn}(u\cdot\theta)f(\theta)\,d\theta .$$ For continuous $f$ it is continuously differentiable, with $$\nabla_S(\mathcal H f)(u)
       =2\int_{S^{n-1}\cap u^\perp}\theta f(\theta)\,d\theta. \tag{1}$$ Indeed, for $v\perp u$ use coordinates $\theta=t u+\sqrt{1-t^2}\eta$, $\eta\in S^{n-1}\cap u^\perp$. When $u$ is replaced by the normalization of $u+h v$, the sign boundary moves from $t=0$ to $-h(v\cdot\eta)/\sqrt{1+h^2(v\cdot\eta)^2}$. The surface measure is $(1-t^2)^{(n-3)/2}\,dt\,d\eta$; the moving interval and continuity give (1), and the right side is continuous by rotating the equator.

Thus the desired hyperplanes are the antipodal pairs of critical points of $\mathcal H(\rho^n)$. This function always has an extremum, so $\mu(K)\geq1$.

# A height with no linear component



**Theorem 1**. *For every $n\geq3$ there is a positive-curvature convex body with real-analytic boundary and exactly one hyperplane section sharing its centroid. Such bodies can be chosen arbitrarily close to the unit ball in the smooth topology.*





*Proof.* Put $z=u_3$ for $u=(u_1,\ldots,u_n)\in S^{n-1}$, and define $$w(z)=(1-z^2)^{(n-1)/2},\qquad
 T(z)=\frac{\int_0^z w(t)\,dt}{\int_0^1 w(t)\,dt},\qquad
 \alpha(z)=a\cos(\pi T(z)).$$ Choose $a>0$ so that $\int_{-\pi}^{\pi} e^{ia\cos s}\,ds=0$. For completeness, the normalized integral is the real series $\sum_{k\ge0}(-1)^k(a^2/4)^k/(k!)^2$, by termwise integration. It is positive at $a=0$ and negative at $a=\sqrt{8}$, where the first three terms sum to zero and the remaining alternating tail is strictly negative. Continuity gives the required $a$.

The phase $\alpha$ is even and smooth on $[-1,1]$. At $z=1$, $1-T(z)$ is $(1-z)^{(n+1)/2}$ times an analytic function; the cosine is even in $1-T(z)$, so its expansion is analytic there. Evenness handles $z=-1$. Rotate the first two coordinates by a $z$-dependent angle so that the resulting first coordinate is $$F(u)=u_1\cos\alpha(z)+u_2\sin\alpha(z).$$ The rotation is a diffeomorphism of the sphere: it leaves $z$ unchanged, and the inverse rotates by the opposite angle. It is antipodal because $\alpha$ is even. Hence $F$ is odd and has exactly two nondegenerate critical points.

The first spherical-harmonic component of $F$ vanishes. For the coordinates $u_1,u_2$, its moments are proportional to the real and imaginary parts of $$\int_{-1}^{1}w(z)e^{i\alpha(z)}\,dz=0 ,$$ where the equality follows by $s=\pi T(z)$. In fact, the surface density at $z$ is proportional to $(1-z^2)^{(n-3)/2}$, and the conditional means of $u_1^2$ and $u_2^2$ are $(1-z^2)/(n-1)$; the cross term integrates to zero. The other coordinate moments vanish by reflection in the first two coordinates.

Approximate $\cos\alpha$ and $\sin\alpha$ in $C^2([-1,1])$ by even polynomials and subtract their respective $w$-weighted means. Such approximation follows by approximating the second derivative uniformly, integrating twice and symmetrizing. The resulting odd spherical polynomial $F_0$ has no degree-one part and can be made arbitrarily $C^2$-close to $F$. In particular, $F_0$ still has exactly two critical points: away from neighborhoods of the former critical points the gradient is bounded away from zero, and near each former point a small coordinate ball has definite Hessian of the same sign under the perturbation. An extremum in its interior persists by the strict value gap at the boundary, and definiteness gives uniqueness.

The transform $\mathcal H$ is invertible on finite sums of odd spherical harmonics (Rubin 2014). In fact, the Funk–Hecke formula says its multiplier on odd degree $k$ is a nonzero constant factor times $$\int_0^1 P_k(t)(1-t^2)^{(n-3)/2}\,dt
     =\frac{P_k'(0)}{k(k+n-2)}.$$ Here $P_k$ is the degree-$k$ zonal harmonic normalized to $P_k(1)=1$. The identity follows by integrating its differential equation in divergence form; the flux at $t=1$ is zero. An odd nonzero solution cannot have $P_k'(0)=0$, by uniqueness of the differential equation with data at zero. We therefore obtain a real odd spherical polynomial $g$ with $\mathcal H g=F_0$ and no degree-one component.

For small $\varepsilon>0$, define the radial body $K_\varepsilon$ by $$\rho_\varepsilon=(1+\varepsilon g)^{1/(n+1)}.$$ The squared gauge $x\mapsto |x|^2/\rho_\varepsilon(x/|x|)^2$ has Hessian uniformly close to $2I$ on the sphere and therefore positive definite at every nonzero point by homogeneity. It is strictly convex along all lines, including lines through zero: on each half of such a line it is a positive multiple of a square, with derivative zero at the join. Its unit sublevel has real-analytic boundary and positive curvature. Its centroid is exactly zero, because $\int_{S^{n-1}}\theta(1+\varepsilon g(\theta))\,d\theta=0$.

Finally, $\mathcal H(1)=0$, and $$\frac{n+1}{n\varepsilon}\,\mathcal H(\rho_\varepsilon^n)
                \longrightarrow \mathcal H g=F_0
                       \quad \text{in } C^2 .$$ Indeed the analogous scalar expansion before applying $\mathcal H$ holds in $C^2$; the operator is bounded there, since it is bounded in the uniform norm and commutes with infinitesimal rotations, which span the tangent spaces. By the same stability argument the left side has just two critical points. It is odd, so they form one antipodal pair and (1) gives precisely one section. The radial functions converge to $1$ in every $C^k$ norm. ◻



# The planar value

For $n=2$, put $f(\theta)=\rho^3(\theta)-\rho^3(\theta+\pi)$. It is antiperiodic under $\pi$, and the centroid condition gives $\int_0^\pi f(\theta)e^{i\theta}\,d\theta=0$. If $f$ has fewer than three zeros modulo $\pi$, it has exactly one sign-changing zero modulo $\pi$: antiperiodicity makes the number of sign changes odd. On the half-turn starting at such a zero $\theta_0$, the integral of $f(\theta)\sin(\theta-\theta_0)$ is nonzero, a contradiction. Each zero is a bisected chord through the centroid. This is the known planar lower bound (Myroshnychenko, Tatarko, and Yaskin 2025, sec. 3). It is sharp, for example with $\rho^3=1+\varepsilon\cos(3\theta)$ for small positive $\varepsilon$; the centroid condition holds and there are exactly three zeros modulo $\pi$. Thus the complete answer is $\mu(2)=3$ and $\mu(n)=1$ for $n\geq3$.

# AI Usage

OpenAI Dot developed the twisted height with zero degree-one moments, the realization by a centered radial perturbation, and the proof that exactly one centroidal section remains. It checked the original formulation and drafted the note, and later identified and compared the prior solution stated above. No computer-assisted proof or Lean formalization is used.

# AI Reviewers

An independent OpenAI reviewer checked the moment cancellation, hemispherical multipliers, exact centroid condition, differentiability, and stability of the two-critical-point construction, and the scope of the theorem. That review did not identify the prior preprint credited in this correction.





Grünbaum, Branko. 1961. “On Some Properties of Convex Sets.” *Colloquium Mathematicum* 8: 39–42. <https://doi.org/10.4064/cm-8-1-39-42>.





Haddad, J., C. H. Jiménez, and R. Villa. 2026. “Centroids of Sections of Convex Bodies and Lusternik–Schnirelmann Category.” *The Journal of Geometric Analysis* 36: 321. <https://doi.org/10.1007/s12220-026-02570-2>.





Huang, Yu, Sergii Myroshnychenko, Kateryna Tatarko, and Vladyslav Yaskin. 2026. “On Hyperbolic and Functional Analogues of Questions of Grünbaum and Loewner.” <https://arxiv.org/abs/2606.04482>.





Loewner, Charles. 1967. “Problem 28.” In *Proceedings of the Colloquium on Convexity, Copenhagen 1965*, edited by Werner Fenchel, 323. Copenhagen: Københavns Universitets Matematiske Institut. <https://arxiv.org/html/2404.15188v2>.





Myroshnychenko, Sergii, Kateryna Tatarko, and Vladyslav Yaskin. 2025. “Answers to Questions of Grünbaum and Loewner.” *Advances in Mathematics* 461: 110081. <https://doi.org/10.1016/j.aim.2024.110081>.





Rubin, Boris. 2014. “The $\lambda$-Cosine Transforms with Odd Kernel and the Hemispherical Transform.” *Fractional Calculus and Applied Analysis* 17 (3): 765–806. <https://doi.org/10.2478/s13540-014-0198-9>.





Wang, Shouda, Ge Xiong, and Kaiwen Yang. 2026. “A Complete Solution to the Grünbaum–Loewner Centroid Problems.” <https://arxiv.org/abs/2606.19865v2>.




