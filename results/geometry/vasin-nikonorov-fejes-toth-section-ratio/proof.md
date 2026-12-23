# The conjecture

For a full-dimensional compact convex body $K\subset\mathbb R^n$, write $V=|K|$, let $S_K$ denote its surface-area measure on $S^{n-1}$, and set $$A_K(u)=\max_{s\in\mathbb R}|K\cap\{x:u\cdot x=s\}|_{n-1},
 \qquad T^n(K)=\int_{S^{n-1}}\frac{dS_K(u)}{A_K(u)}.$$ For a polytope this is the sum of each facet area divided by the largest section area parallel to that facet. Fejes Tóth’s planar version uses side and maximal chord lengths (Fejes Tóth 1970); Nikonorov and Rasskazova proved its sharp bounds $3$ and $4$ and classified equality (Nikonorov and Rasskazova 2002). Croft, Falconer and Guy asked for the three-dimensional analogue (Croft, Falconer, and Guy 1991, B7). Vasin and Nikonorov defined the functional above, proved attainment over convex bodies, and wrote (Vasin and Nikonorov 2003, sec. 3, p. 8):

> For $n\ge3$, the minimum and maximum of $T^n$ are attained on ellipsoids and parallelotopes, respectively. (Translated from Russian.) *D. V. Vasin and Yu. G. Nikonorov, [*A Problem of L. Fejes Tóth in a Multidimensional Euclidean Space*](https://www.mathnet.ru/links/dc69e284c70daf8912b0c35afe7767a0/mt90.pdf#page=6), 2003, p. 8*



**Theorem 1**. *For every $n\ge2$, $T^n(K)\le2n$, with equality exactly for parallelotopes. In dimension three set $f(w)=P_6(w_3)$, where $$P_6(t)=\frac{231t^6-315t^4+105t^2-5}{16}.$$ The radial function $\rho_\varepsilon(w)=\sqrt{1+\varepsilon f(w)}$ defines an analytic, positively curved convex body $K_\varepsilon$ for all sufficiently small $\lvert\varepsilon\rvert$, with $$T^3(K_\varepsilon)=4-\frac{231}{832}\varepsilon^2+O(\varepsilon^3).$$ In particular ellipsoids do not minimize in dimension three.*



# Sharp maximum

Let $X$ be uniform in $K$, $c=\mathbb E X$, and $h=h_K$ its support function. The inward depth $W=h(u)-u\cdot X$ is nonnegative and has density at most $M=A_K(u)/V$ by slicing. Thus $\mathbb P(W>t)\ge(1-Mt)_+$ for $t\ge0$, giving $$h(u)-u\cdot c\ \ge\ \frac{V}{2A_K(u)}.$$ Equality holds exactly for the uniform distribution on $[0,1/M]$, since the survival function is continuous. Integrating the inequality against $S_K$ and using $\int(h-u\cdot c)\,dS_K=nV$ by the divergence theorem gives the upper bound.

If equality holds in the integrated bound, choose a direction where equality holds in the depth bound. Every intermediate slice perpendicular to it has positive volume, so the support of $W$ is the entire height interval. The slice volumes are constant on the interior by concavity of their $(n-1)$st roots. At either supporting plane, the translated slices converge to the endpoint slice in Hausdorff distance: compactness gives upper inclusion in the limit, and interpolation of the endpoint slice with a fixed interior point gives the reverse approximation. Hence the endpoint slice volumes are the same as well. If the two endpoint slices, translated vertically into a common hyperplane, are $F_0,F_1$, the intermediate slice at relative height $s$ contains $(1-s)F_0+sF_1$. Equality in Brunn–Minkowski implies $F_0,F_1$ are translates, and the inclusion is equality at each height because volumes agree. Thus $K$ is an oblique prism.

The functional is affine-invariant (Vasin and Nikonorov 2003, Lemma 2): under an invertible linear map $L$, the normal $v$ goes to $u=L^{-T}v/\|L^{-T}v\|$. Both the area element at normal $v$ and the maximum section area perpendicular to $v$ acquire the Jacobian $\lvert\det L\rvert\|L^{-T}v\|$, which cancels. After an affine change the prism is $P\times[0,1]$. Its two bases each contribute $1$; the side measure and maximal side-parallel sections give precisely $T^{n-1}(P)$. Thus $T^n=2+T^{n-1}(P)$. With the interval convention $T^1=2$ (counting measure on the two ends and unit zero-dimensional section volume), induction gives exactly the parallelotopes, which attain the bound by the same product formula.

# The ball is not a minimizer in three dimensions

The gauge squared $H_\varepsilon(x)=|x|^2/(1+\varepsilon f(x/|x|))$ for $x\ne0$, extended by zero, has positive definite Hessian away from zero: the Hessian is zero-homogeneous and converges uniformly to $2I$ on the sphere. Its gradient extends continuously by zero at the origin, so restriction to rays and lines gives strict convexity also across zero. The level $H_\varepsilon=1$ is regular by homogeneity and has positive principal curvatures; it is analytic. It is the boundary of $K_\varepsilon$.

Let $R$ average on the unit equator perpendicular to its argument, and let $\langle\cdot\rangle$ denote normalized spherical mean. The body is centrally symmetric, so the central slice maximizes area by Brunn–Minkowski. Polar integration gives exactly $A_{K_\varepsilon}(u)/\pi=1+\varepsilon Rf(u)=1+\varepsilon r f(u)$, where $r=-5/16$. Indeed, $w_3$ on the equator is distributed as $\sqrt{1-u_3^2}\cos\theta$ for uniform $\theta$; the second, fourth and sixth cosine moments are $1/2,3/8,5/16$, giving $Rf=r f$ by substitution. The Legendre equation and normalization give $\langle f\rangle=0$ and $$\langle|\nabla f|^2\rangle=42\langle f^2\rangle,\qquad
 \langle f^2\rangle=1/13.$$

In radial coordinates $w\mapsto \rho_\varepsilon(w)w$, the unit outer normal is $$\nu=\frac{w-\nabla\log\rho_\varepsilon}{\sqrt{1+|\nabla\log\rho_\varepsilon|^2}}.$$ Thus $\nu=w-\varepsilon\nabla f/2+O(\varepsilon^2)$. The area element divided by $d\sigma(w)$ is $$\rho_\varepsilon^2\sqrt{1+|\nabla\log\rho_\varepsilon|^2}
 =1+\varepsilon f+\varepsilon^2|\nabla f|^2/8+O(\varepsilon^3).$$ Evaluating $A_{K_\varepsilon}(\nu)/\pi=1+\varepsilon r f(\nu)$ gives $1+\varepsilon r f-\varepsilon^2 r|\nabla f|^2/2+O(\varepsilon^3)$. Divide the area element by this expression and take the spherical mean to get $T^3/4$. The first-order term averages to zero. The second-order coefficient is $$\bigl[42(1/8+r/2)+r^2-r\bigr]\langle f^2\rangle
 =-\frac{231}{256\cdot13}.$$ All Taylor errors are uniform on the sphere. Multiplying by $4$ gives the claimed expansion. The ball has value $4$, hence so do all ellipsoids by affine invariance. A tetrahedron also has value $4$, since each facet is its own largest parallel section; this also refutes the proposed three-dimensional simplex co-minimum in Vasin and Nikonorov’s Remark 2. Their continuity theorem implies that polytopes also attain values strictly below $4$. The exact minimum and the minimum assertion for $n\ge4$ are not determined here.

# Related Work

The sharp planar bounds are due to Nikonorov and Rasskazova (Nikonorov and Rasskazova 2002); Vasin and Nikonorov (Vasin and Nikonorov 2003) computed the ball, simplex and parallelotope benchmarks in the higher-dimensional setting. Dann’s 2023 conference abstract (Dann 2023) discusses another planar proof and higher-dimensional analogues. Targeted searches of recent work, including 2025–2026, did not locate the sharp higher-dimensional maximum with rigidity or the degree-six counterexample established here.

# AI Usage

OpenAI Dot developed the centroid-depth bound, its equality classification, and the explicit degree-six radial perturbation, and drafted the note.

# AI Reviewers

A separate OpenAI review checked the exact source, the endpoint slices and prism equality, the affine product argument, and the radial expansion and coefficient.





Croft, Hallard T., Kenneth J. Falconer, and Richard K. Guy. 1991. *Unsolved Problems in Geometry*. Springer. <https://doi.org/10.1007/978-1-4612-0963-8>.





Dann, Susanna. 2023. “On a Problem of Fejes tóth.” <https://imath.kiev.ua/~topology/conf/agma2023/contents/abstracts/texts/dann/dann.pdf>.





Fejes Tóth, L. 1970. “Über Eine Affininvariante Maßzahl Bei Eipolyedern.” *Studia Scientiarum Mathematicarum Hungarica* 5: 173–80.





Nikonorov, Yu. G., and N. V. Rasskazova. 2002. “A Problem of L. Fejes Tóth.” *Matematicheskie Trudy* 5 (1): 102–13. <https://www.mathnet.ru/eng/mt102>.





Vasin, D. V., and Yu. G. Nikonorov. 2003. “A Problem of L. Fejes Tóth in a Multidimensional Euclidean Space.” *Matematicheskie Trudy* 6 (2): 3–13. <https://www.mathnet.ru/eng/mt90>.




