# The questions

> Does equality of section volumes on every plane supporting either of two prescribed interior convex bodies determine the outer body? Does equality of exterior cap volumes on every plane supporting one prescribed interior convex body determine the outer body? *Yaskin and Zhang, [Problems 1.3 and 1.4, p. 2 of the 2015 preprint](https://arxiv.org/pdf/1509.08174v1#page=2) (Yaskin and Zhang 2017).*

For the first question the two test bodies in our construction are strictly nested. This does not contradict the authors’ positive result for admissible planar pairs, which require a nonconvex union and common external supports (Yaskin and Zhang 2017, Theorem 3.1). Their analogous cap result for an admissible planar pair is Theorem 3.7. Makai and Martini (Makai and Martini 2016, Theorem 4) studied infinitesimal determination when the outer body is a small enlargement of the test body. Our test heights stay a positive distance from the outer boundaries. The inner bodies for caps and sections will be different, and no result for a spherical inner body is claimed.

# The outer pair and its cap difference

For $\omega\in S^{n-1}$, set $Y(\omega)=\operatorname{Re}((\omega_1+\mathrm i\omega_2)^4)$. Let $K_\varepsilon$ have radial function $r_\varepsilon=1+\varepsilon Y$. For small $|\varepsilon|$, the reciprocal radial function is $C^2$-close to 1, so it is a support function: its spherical Hessian plus itself times the identity is positive definite. Polarity gives convexity of $K_\varepsilon$, and the principal curvatures of its smooth radial boundary remain positive by $C^2$-closeness to the sphere. The bodies are origin symmetric. Rotation by $\pi/4$ in the first two coordinates takes $K_\varepsilon$ to $K_{-\varepsilon}$. Thus the outer pair is congruent and has equal volume, but its members are distinct sets for $\varepsilon\ne0$. The questions ask for equality of the sets when the data agree on exactly the same planes.

Let $C_\varepsilon(u,t)$ be the volume in $K_\varepsilon$ where $x\cdot u\ge t$, and put $F=C_\varepsilon-C_{-\varepsilon}$. Take $t$ in a compact subinterval of $(0,1)$. Write $\omega=su+\sqrt{1-s^2}v$ with $v\in S^{n-2}(u^\perp)$. The permissible radial directions have $s\ge s_\varepsilon$, where $s_\varepsilon$ is the unique root near $t$ of $s\,r_\varepsilon(\omega)=t$. Indeed the $s$-derivative stays positive on a fixed neighborhood of the height interval, and outside it the condition is decided by uniform closeness of $r_\varepsilon$ to 1. The implicit function theorem gives smooth dependence of $s_\varepsilon$, uniformly on the compact parameter set. Explicitly, $$C_\varepsilon(u,t)=\frac1n
 \int_{S^{n-2}(u^\perp)}\int_{s_\varepsilon}^1
 \big(r_\varepsilon(\omega)^n-(t/s)^n\big)
 (1-s^2)^{(n-3)/2}\,ds\,dv.$$ Use local frames in $u^\perp$ and split the inner integral at a fixed height between the range of its lower limit and 1. The moving part is smooth away from 1. On the fixed part all parameter derivatives are bounded by a constant times the integrable latitude weight, including for $n=2$, when $S^0$ has counting measure. Thus the cap volumes are smooth. The lower limit contributes zero at the first derivative, giving $$\partial_\varepsilon F(0,u,t)
   =2\int_{\omega\cdot u\ge t}Y(\omega)\,d\omega .
 \tag{1}$$

# Division and the height calculation

The polynomial $Y$ is a product of four distinct real linear forms. Its zero hyperplanes extend the four lines at angles $\pi/8+k\pi/4$ in the first coordinate plane. Reflection in any one of them exchanges $K_\varepsilon$ and $K_{-\varepsilon}$ while fixing every normal in that hyperplane. Therefore $F$ vanishes identically there. It also vanishes when $\varepsilon=0$.

First divide $F$ smoothly by $\varepsilon$. Then divide successively by the four real linear factors on the sphere. Each factor has nonzero tangential derivative on its zero set, so locally it is a coordinate, in which division is justified by $f(z)-f(0)=z\int_0^1 f'(\tau z)\,d\tau$. After each division the quotient still vanishes on the remaining zero hyperplanes, first off the previously divided zero sets and then at their intersections by continuity. The local quotients agree wherever the factors are nonzero and hence everywhere. We obtain a globally smooth function $G$ with $$F(\varepsilon,u,t)=\varepsilon Y(u)G(\varepsilon,u,t).
       \tag{2}$$

For the latitude integral in (1), put $a=u_1+\mathrm i u_2$, $b=v_1+\mathrm i v_2$. The sphere moments in $u^\perp$ are $$\mathbb E b=\mathbb E b^3=0,\qquad
 \mathbb E b^2=-\frac{a^2}{n-1},\qquad
 \mathbb E b^4=\frac{3a^4}{(n-1)(n+1)}.$$ Indeed, the projection of $e_1+\mathrm i e_2$ onto $u^\perp$ has squared norm $-a^2$ for the complex bilinear dot product. The usual second and fourth moment formulas for a uniform unit vector follow from rotational invariance and unit length, and extend to complex coefficients by polynomial identity. These formulas apply also to the two-point sphere $S^0$. Expansion of $\operatorname{Re}((sa+\sqrt{1-s^2}\,b)^4)$ shows that the latitude average is $Y(u) P_n(s)$, where $$P_n(s)=\frac{(n+2)(n+4)s^4-6(n+2)s^2+3}{n^2-1}.$$ Consequently, with $c=2|S^{n-2}|$, $$G(0,u,t)=c\int_t^1 (1-s^2)^{(n-3)/2}P_n(s)\,ds
 =\frac{c}{n^2-1}
 (1-t^2)^{(n-1)/2}t\big((n+4)t^2-3\big).
 \tag{3}$$ The last equality follows by differentiation and the endpoint value at 1. Continuity gives the same formula on the nodal hyperplanes.

# Three genuine inner bodies

For caps, the right side of (3) has a simple positive root at $t_0=\sqrt{3/(n+4)}$ in $(0,1)$. In a fixed small interval about $t_0$, its derivative is bounded away from zero and the endpoint signs differ. Both facts persist uniformly over the sphere for $|\varepsilon|$ small. Thus $G$ has one root $h_\varepsilon(u)$ in this interval for every $u$; local implicit functions coincide and give a globally smooth function, converging to $t_0$ in $C^2$. It is positive and its spherical Hessian plus $h_\varepsilon I$ is positive definite, so it is the support function of a smooth strictly convex body. This criterion follows by extending the function positively homogeneously: its Hessian is positive on tangent directions, and convexity on lines through zero follows from positivity. Since $\sup h_\varepsilon<1-|\varepsilon|$ for $|\varepsilon|$ small, the inner body is strictly contained in both outer bodies. Equation (2) gives exact cap equality at every supporting plane. This answers Problem 1.4.

For sections, Fubini gives section-volume difference $-\partial_t F$, so use $-\partial_tG$ in the same argument. At $\varepsilon=0$ this equals $c(1-t^2)^{(n-3)/2}P_n(t)$. The numerator quadratic of $P_n(t)$ in $t^2$ is positive at $t^2=0,1$, negative at its minimum $t^2=3/(n+4)$, and opens upwards. It therefore has two distinct simple roots in $(0,1)$ as a function of positive $t$. Apply the root and support argument on disjoint height intervals around these values. The two smooth inner bodies have strictly ordered support functions, so one is strictly inside the other. The same outer pair has equal section volumes on every supporting plane of either. This answers unrestricted Problem 1.3; no admissible nonnested uniqueness claim is made.

# Related Work

Counterexamples for section areas with one spherical inner body, such as Chen’s dimension-three construction (Chen 2026), concern different data. They do not address cap equality or equality on supports of two inner bodies. Matthews’s reconstruction (Matthews 2026) concerns polygonal outer bodies.

# AI Usage

An OpenAI research agent derived the quartic reflection construction, the smooth factorization of the cap difference, and the exact latitude and implicit-function arguments. The proof uses no computer search or formal proof checker.

# AI Reviewers

Two independent OpenAI reviewers checked the original questions, the smooth moving-limit integral and division at intersecting hyperplanes, the latitude moments and root counts, and the existence and strict inclusion of all three inner bodies.





Chen, Sihan. 2026. “A Counterexample to the Barker–Larman Problem in Dimension Three.” <https://hexagonmath.org/pdf/2611.00442v1>.





Makai, Endre, Jr., and Horst Martini. 2016. “Unique Local Determination of Convex Bodies.” *Acta Mathematica Hungarica* 150: 176–93. <https://doi.org/10.1007/s10474-016-0640-z>.





Matthews, Brendan. 2026. “Hedgehog Reconstruction of Polygons: Non-Central Sections and Slabs.” *Canadian Mathematical Bulletin*, 1–13. <https://doi.org/10.4153/S0008439526102355>.





Yaskin, Vladyslav, and Ning Zhang. 2017. “Non-Central Sections of Convex Bodies.” *Israel Journal of Mathematics* 220: 763–90. <https://doi.org/10.1007/s11856-017-1532-9>.




