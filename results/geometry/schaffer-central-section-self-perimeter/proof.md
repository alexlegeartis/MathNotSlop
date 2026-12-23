# The question

For an origin-symmetric planar convex disk $C$ containing the origin in its interior, write $\ell_C(\partial C)$ for the length of its boundary in the norm with unit disk $C$. In their 2004 survey (Álvarez Paiva and Thompson 2004, sec. 5, p. 31), Álvarez Paiva and Thompson report Schäffer’s question: given an origin-symmetric convex body $B\subset\mathbb R^3$, is there a plane $\Pi$ through the origin with $$\ell_{\Pi\cap B}(\partial(\Pi\cap B))\le 2\pi?$$ The norm here is that of the section itself. This is not the ordinary girth problem, which minimizes over all centrally symmetric closed curves on the normed sphere, without the requirement that a curve lie in a plane (Álvarez Paiva 2006).



**Theorem 1**. *Set $\delta=1/1000$ and define $$f(x,y,z)=z^4+\delta\,\operatorname{Re}\big((x+iy)^8\big),
  \qquad (x,y,z)\in\mathbb S^2.$$ Let $B_\varepsilon$ have radial function $1+\varepsilon f$. For all sufficiently small $\varepsilon>0$, it is an origin-symmetric analytic strongly convex body and every central plane section satisfies $$\ell_{\Pi\cap B_\varepsilon}
        (\partial(\Pi\cap B_\varepsilon))>2\pi .$$*



# The second-order perimeter

Fix an orthonormal frame of $\Pi$, write $u(\theta)$ for the unit circle in that frame, $F(\theta)=f(u(\theta))$, and $G(\theta)=F(\theta+\pi/2)$. The boundary is $r u$, where $r=1+\varepsilon F$. Its derivative is $r u'+\varepsilon F'u$, with Euclidean speed $$1+\varepsilon F+\tfrac12\varepsilon^2(F')^2+O(\varepsilon^3).$$ Its tangent argument is $\theta+\pi/2-\arctan(\varepsilon F'/r)
 =\theta+\pi/2-\varepsilon F'+O(\varepsilon^2)$. To measure a vector in the section norm, divide its Euclidean length by the radial function in its own direction. At the tangent direction this denominator is $1+\varepsilon G-\varepsilon^2 F'G'+O(\varepsilon^3)$. After division and integration, the first-order term $F-G$ vanishes, and the length is $2\pi+\varepsilon^2\mathcal Q(F)+O(\varepsilon^3)$, where $$\mathcal Q(F)=\int_0^{2\pi}
     \left[\tfrac12(F')^2+F'G'+G^2-FG\right]\,d\theta.$$ The remainder is uniform in the frame because the orthonormal frame space is compact, all displayed functions are smooth, and the radial denominator is bounded away from zero for small $\varepsilon$.

Write $F=c_0+\operatorname{Re}\sum_{m=2,4,6,8}c_m e^{im\theta}$. There are only even modes, and the action of the quarter-turn on mode $m$ is multiplication by $(-1)^{m/2}$. By orthogonality the coefficient of $\pi|c_m|^2$ is $$m^2/2+(m^2-1)(-1)^{m/2}+1 .$$ Consequently the second mode cancels and $$\mathcal Q(F)/\pi=24|c_4|^2-16|c_6|^2+96|c_8|^2.$$

# A positive bound in every plane

Let $t=|n_z|$, where $n$ is a unit normal to $\Pi$. Choose the first frame vector horizontal with complex coordinate $e^{i\gamma}$; the second can be oriented so its horizontal component is $it e^{i\gamma}$. Its vertical component has magnitude $\sqrt{1-t^2}$. These rules include a vertical plane, where the second vector is vertical, and the horizontal plane, where one may start with any unit horizontal vector. On the great circle of this frame, $$z^4=(1-t^2)^2\sin^4\theta,\qquad
  x+iy=e^{i\gamma}(A e^{i\theta}+B e^{-i\theta}),
  \quad A=(1+t)/2,\quad B=(1-t)/2.$$ The fourth-degree term contributes $c_4=(1-t^2)^2/8$ at frequency four and nothing at frequencies six or eight. Each nonconstant coefficient of $\operatorname{Re}\big((x+iy)^8\big)$ in our convention has modulus at most $2$, because the function has absolute value at most $1$.

If $t\le 4/5$, the fourth-degree contribution is at least $81/5000>4\delta$. Thus $|c_4|>2\delta\ge |c_6|$, and $\mathcal Q(F)/\pi>32\delta^2$. If $t\ge 4/5$, set $q=B/A\le1/9$. The two highest coefficients are $$\begin{split}
 c_8/\delta&=A^8 e^{8i\gamma}+B^8 e^{-8i\gamma},\\
 c_6/\delta&=8\bigl(A^7 B e^{8i\gamma}+A B^7 e^{-8i\gamma}\bigr).
\end{split}$$ In particular $$\frac{|c_6|}{|c_8|}\le \frac{8(q+q^7)}{1-q^8}\le 2,
 \qquad
 |c_8|/\delta\ge (9/10)^8(8/9)>1/3 .$$ The last case gives $\mathcal Q(F)/\pi\ge32|c_8|^2>3\delta^2$. The uniform positive lower bound and uniform cubic remainder give the strict perimeter inequality for all planes at once.

Finally, off the origin the squared gauge of the radial set is $$H_\varepsilon(x)=|x|^2\bigl(1+\varepsilon f(x/|x|)\bigr)^{-2}.$$ Its Hessian is homogeneous of degree zero and tends uniformly on the unit sphere to $2I$. It is therefore positive definite away from the origin for small $\varepsilon$. At the origin, the gradient extends continuously by zero by homogeneity. The restriction to each line is then strictly convex, including lines through the origin. The level $H_\varepsilon=1$ is analytic and regular because its radial derivative is nonzero, and its second fundamental form is positive definite. The polynomial $f$ is even. This proves all assertions about $B_\varepsilon$.

# Related Work

Gołąb’s theorem, reviewed in (Álvarez Paiva and Thompson 2004, sec. 5), bounds every planar self-perimeter between $6$ and $8$. Wolansky (Wolansky 2026) uses the gauge-speed formula in the plane and studies a recursive higher-dimensional self-surface measure. The argument here uses the coefficient signs to obtain a simultaneous bound over all central planes of a single body. The duality theorem for ordinary girth (Álvarez Paiva 2006) and the quotient metric studied by Faifman (Faifman 2012) concern different minimization problems. We do not determine the largest possible minimum sectional self-perimeter.

# AI Usage

OpenAI Dot developed the radial construction and its second-order perimeter proof, checked the primary and related literature, and drafted the note.

# AI Reviewers

An independent OpenAI reviewer checked the gauge-speed expansion, Fourier coefficients, uniform positivity over the planes and convexity of the radial construction.





Álvarez Paiva, Juan Carlos. 2006. “Dual Spheres Have the Same Girth.” *American Journal of Mathematics* 128 (2): 361–71. <https://arxiv.org/abs/math/0408414>.





Álvarez Paiva, Juan Carlos, and Anthony C. Thompson. 2004. “Volumes on Normed and Finsler Spaces.” In *A Sampler of Riemann-Finsler Geometry*, edited by David Bao, Robert L. Bryant, Shiing-Shen Chern, and Zhongmin Shen, 50:1–48. MSRI Publications. Cambridge University Press. <https://doi.org/10.1017/9781009701280.002>.





Faifman, Dmitry. 2012. “An Extension of Schäffer’s Dual Girth Conjecture to Grassmannians.” *Journal of Differential Geometry* 92 (2): 201–20. <https://doi.org/10.4310/jdg/1352297806>.





Wolansky, Gershon. 2026. “Self Perimeter of Convex Sets.” <https://arxiv.org/abs/2604.01950>.




