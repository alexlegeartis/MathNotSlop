# The conjectures and the area formula

In (Belloni, Horstmann, and Kawohl 2007, sec. 4.3, author’s manuscript p. 16), Belloni, Horstmann and Kawohl ask whether a base with more than one largest-disk center always has its least-area apex projecting to one of these centers (Conjecture 1). They also conjecture that their support-function condition (3) suffices for the optimal apex projection to be independent of height (Conjecture 2). The problem of least-area cones goes back to Pleijel (Pleijel 1955); he allows the projection anywhere in the plane, whereas the formulation in (Croft, Falconer, and Guy 1991, Problem A31) constrains it to the base. Our counterexamples work under both conventions.

Write $p(u)$ for the support function of the base $K$, and let $dS(u)$ be its boundary arclength pushed to the outer unit normals. Set $d_x(u)=p(u)-x\cdot u$. Twice the lateral area at height $H>0$ is $$F_H(x)=\int\sqrt{H^2+d_x(u)^2}\,dS(u).
 \label{eq:area}$$ For a polygon this is the sum of the doubled areas of the triangles over its edges. For a smooth base, the lateral surface is parametrized by $((1-t)\gamma(s)+tx,tH)$, where $\gamma$ runs by arclength and $0\le t\le1$. Its area element is $(1-t)\sqrt{H^2+d_x(u(s))^2}\,ds\,dt$, giving <a href="#eq:area" data-reference-type="eqref" data-reference="eq:area">[eq:area]</a>. The base area is fixed. With $f_H(t)=t/\sqrt{H^2+t^2}$, the gradient of $F_H$ is $-\int u f_H(d_x(u))\,dS(u)$. Since $f_H'>0$ and the normals carrying $dS$ span the plane, $F_H$ is strictly convex. Any interior stationary point is the unique optimum under either convention.

# A trapezoid misses all incenters at every height

Take $$K=\{(x,y):-1\le y\le1,\quad 0\le x\le4+y\}.$$ The two horizontal support lines give an upper bound $1$ on the inradius. A disk of radius $1$ fits precisely at a center $(x,0)$ with $1\le x\le4-\sqrt2$: these inequalities are the distance conditions at the left and oblique edges. In particular the set of centers is a nontrivial interval.

Put $f=f_H$. The left, right, top and bottom edge lengths are $2,2\sqrt2,5,3$, respectively. Formula <a href="#eq:area" data-reference-type="eqref" data-reference="eq:area">[eq:area]</a> gives $$\begin{split}
 \partial_x F_H&=2f(x)-2f((4+y-x)/\sqrt2),\\
 \partial_y F_H&=-5f(1-y)+3f(1+y)+2f((4+y-x)/\sqrt2).
 \end{split}$$ The first derivative vanishes only at $x=(4+y)/(1+\sqrt2)$, since $f$ is strictly increasing. Along this curve the other gradient component is positive at $y=0$, since $4/(1+\sqrt2)>1$, and negative at $y=-1$, since $3/(1+\sqrt2)<2$. Consequently there is a stationary point at $-1<y<0$, strictly inside $K$. It is the unique optimum and is not an incenter. The same argument applies to every $H>0$.

# Equal endpoint centers do not give a common center

For $u(\theta)=(\cos\theta,\sin\theta)$ consider the support function $$\lambda(\theta)=1+\varepsilon\cos 2\theta+a\cos5\theta+
 b\cos7\theta,\qquad \rho=\lambda+\lambda''.$$ When the three parameters are small, $\lambda,\rho>0$. The curve $\lambda u+\lambda' u^\perp$ has velocity $\rho u^\perp$, and its scalar product with any fixed $u(\theta_0)$ is uniquely maximized at $\theta_0$. It therefore parametrizes the boundary of the associated analytic strictly convex body, with $dS=\rho\,d\theta$.

#### The endpoint equations.

The short- and tall-height objectives are respectively $$Q_0(x)=\int d_x(u)^{-1}\,dS(u),\qquad
 Q_\infty(x)=\int d_x(u)^2\,dS(u).$$ Here $Q_0=+\infty$ unless $x$ is interior. To see the limits in our smooth positive-curvature situation, compare the minimizers of <a href="#eq:area" data-reference-type="eqref" data-reference="eq:area">[eq:area]</a> to an interior point where $0<d_x\le M$. Jensen’s inequality for $\sqrt{H^2+t^2}$ applied to $|d_x|$ bounds $\int |d_x|\,dS$ uniformly by $M\int dS$, so the minimizers stay bounded. The large-height renormalization $2H(F_H-H\int dS)$ tends uniformly on bounded sets to $Q_\infty$. For the small-height limit, $\int d_x\,dS$ is constant in $x$, since $\int u\,dS=0$, and $$H^{-2}\bigl(\sqrt{H^2+d_x^2}-d_x\bigr)
   =\frac{1}{\sqrt{H^2+d_x^2}+d_x}.$$ This tends to $1/(2d_x)$ at interior $x$, uniformly in $u$. Fatou gives the corresponding lower limit along varying $x$. The limiting integral is infinite outside $K$, where $d_x<0$ on an open set of normals, and at any $x\in\partial K$: in arclength $s$ from $x$, $0\le d_x(u(s))\le s$. For any subsequential limit, comparison with each fixed interior point therefore gives the stated limiting objective. Strict convexity gives uniqueness in both cases. In particular, if both stationary equations hold at the origin, the minimizers under either convention converge to it at both ends.

For an analytic scalar function $f$ near $1$, write $$M_f=\int_0^{2\pi}\rho f(\lambda)\cos\theta\,d\theta.$$ The sine moment vanishes by reflection. Thus the endpoint stationary equations at the origin are $M_g=M_{\mathrm{id}}=0$, where $g(t)=t^{-2}$ and $\mathrm{id}(t)=t$. They imply condition (3) of (Belloni, Horstmann, and Kawohl 2007), which only requires the first Fourier coefficient of $\rho(\lambda^{-2}-\lambda)$ to vanish. The finite height $H=1$ tests $M_k=0$, where $k(t)=t/\sqrt{1+t^2}$. Here $M_{\mathrm{id}}$ vanishes identically in all three parameters: products of two even or two odd frequencies are even, and $0,2$ paired with $5,7$ do not produce frequency $1$. At $a=b=0$ all the moments vanish by $\pi$-periodicity.

#### Breaking the finite-height equation.

At $a=b=0$, write $D_m M_f$ for the derivative in the coefficient of $\cos(m\theta)$, where $m=2j+1$ and $j=2,3$. With $z=\cos2\theta$, this derivative is $$\int_0^{2\pi}\cos(m\theta)\cos\theta
 \bigl[(1-m^2)f(1+\varepsilon z)
       +(1-3\varepsilon z)f'(1+\varepsilon z)\bigr]\,d\theta .$$ Powers $z^r$ with $r<j$ do not contribute, while $\int_0^{2\pi}\cos(m\theta)\cos\theta\,z^j\,d\theta
=\pi/2^j$. Consequently $$D_m M_f=\frac{\pi\varepsilon^j}{2^j}
  \frac{f^{(j+1)}(1)+(1-m^2-3j)f^{(j)}(1)}{j!}
   +O(\varepsilon^{j+1}).$$ The displayed derivative coefficients after the common factors $\pi\varepsilon^j/2^j$ are $$\begin{array}{c|cc}
     & m=5 &m=7\\ \hline
 g   & -102 & 248\\
 k   & 189/2^{9/2} & -347/(2\cdot 2^{9/2}).
 \end{array}$$ The matrix has determinant $-29175/2^{9/2}\ne0$. Fix a sufficiently small positive $\varepsilon$. The implicit function theorem gives $a=a(b)$ with $a(0)=0$ and $M_g=0$ exactly, since $\partial_a M_g\ne0$. Independence of the two derivative rows implies that $M_k$ has nonzero derivative along this curve at $b=0$. For sufficiently small nonzero $b$, therefore, $M_g=M_{\mathrm{id}}=0$, while $M_k\ne0$. Both limiting apex projections are $0$, but the apex at height $1$ does not project there, even when constrained to the base, since $0$ is interior and the gradient is nonzero. This disproves Conjecture 2.

# An exact condition for a common interior center

For $x\in\operatorname{int}K$, push the vector measure $d_x(u)u\,dS(u)$ forward by $u\mapsto d_x(u)^2$; call the result $\nu_x$. Then $x$ is the apex projection for every positive height if and only if $\nu_x=0$. In fact the exact force balance is $\int (H^2+s)^{-1/2}\,d\nu_x(s)=0$. If this holds for all large $H$, the Taylor series in $H^{-2}$ after multiplying by $H$ shows that all polynomial moments of $\nu_x$ vanish; every coefficient of $(1+z)^{-1/2}$ is nonzero and the support is compact. Polynomial approximation gives $\nu_x=0$. The converse follows from stationarity and strict convexity. For a polygon, each group of edges at equal distance from $x$ must have zero sum of its length-weighted outward normals.

#### Related work.

The cone-area functional, reflection-symmetric special cases, and both limiting moment equations are antecedents discussed in (Belloni, Horstmann, and Kawohl 2007); the authors attribute the endpoint equations to Cheng (B. N. Cheng 1992). The examples here concern the two separate conjectures in (Belloni, Horstmann, and Kawohl 2007, sec. 4.3), not a claim of novelty for the endpoint equations or a new answer to all of Pleijel’s 1955 problem. Cheng’s 2026 quadrangle applet (B. Cheng 2026) is a related exploration of the finite-height optimum.

# AI Usage

OpenAI Dot derived the all-height trapezoid counterexample, the Fourier and implicit-function construction with equal endpoint centers, and the signed-measure criterion. It checked the original formulations and searched related work.

# AI Reviewers

An independent OpenAI reviewer checked the source formulations, both trapezoid derivative signs, the support parametrization and Fourier coefficients, the nonzero determinant and implicit-function argument, and the signed-measure criterion.





Belloni, Marino, Dirk Horstmann, and Bernd Kawohl. 2007. “Cones Based on Reflection Symmetric Convex Polygons: Remarks on a Problem by A. Pleijel.” *Forum Mathematicum* 19 (5): 933–53. <https://doi.org/10.1515/FORUM.2007.036>.





Cheng, B. N. 1992. “On a Problem of A. Pleijel.” *Geometriae Dedicata* 44 (2): 139–45.





Cheng, Benny. 2026. “Cheng–Pleijel Point Canvas.” <https://www.researchgate.net/publication/407117143_Cheng-Pleijel_point_canvas>.





Croft, Hallard T., Kenneth J. Falconer, and Richard K. Guy. 1991. *Unsolved Problems in Geometry*. New York: Springer. <https://doi.org/10.1007/978-1-4612-0963-8>.





Pleijel, Arne. 1955. “Problem 16.” *Mathematica Scandinavica* 3: 306. <https://geodesic.mathdoc.fr/item/MS2_1955__3_165601/>.




