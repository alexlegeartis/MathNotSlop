# Original question

For a finite set $P\subset\mathbb R^d$ and a common anchor $a$, consider the union of the solid balls with diameters $[a,p]$, $p\in P$. It contains $K=\operatorname{conv}P$. Yankelevsky and Bruckstein proved that its area is minimized at the Steiner point when $d=2$. They asked whether the analogous volume statement holds:

> “For higher dimensions, we conjecture that the optimal point is the $\mathbb R^d$ Steiner center, but a theoretical proof is yet to be found.” *Yankelevsky–Bruckstein, [§5, p. 14 (2013)](https://arxiv.org/pdf/1312.0233v1#page=14); [journal §4, p. 8 (2016)](https://freddy.cs.technion.ac.il/wp-content/uploads/2018/01/On-optimal-disc-covers-and-a-new-characterization.pdf#page=8)*

The question is the same if one minimizes the excess over the fixed volume of $K$.



**Theorem 1**. *The conjecture is false in every dimension $d\ge3$, with full-dimensional finite data sets. For any full-dimensional hull, the minimizing anchor is unique, interior, and the best $L^d(S^{d-1})$ linear approximation to its support function. In each dimension $d\ge3$, disagreement with the Steiner point is open and dense in the Hausdorff topology of full-dimensional convex bodies, and also of full-dimensional polytopes.*



# The actual variational center

Let $h_K(u)=\max_{x\in K}x\cdot u$, let $d\sigma$ denote usual spherical area, and write $x_+=\max(x,0)$. For $t>0$, the ray point $a+tu$ belongs to the ball of diameter $[a,p]$ exactly when $t^2\le t(p-a)\cdot u$. Consequently the cover has radial function $(h_K(u)-a\cdot u)_+$ from $a$. This proves coverage of $K$, and gives the volume and gradient $$F(a)=\frac1d\int_{S^{d-1}}(h_K(u)-a\cdot u)_+^d\,d\sigma(u),\qquad
 \nabla F(a)=-\int_{S^{d-1}}u(h_K(u)-a\cdot u)_+^{d-1}\,d\sigma(u).$$ The same formulas apply to the union over a compact convex body. The derivative follows by dominated convergence locally in $a$. A fixed-size cap of directions opposite $a$ shows coercivity because $h_K$ is bounded. For distinct $a,b$, on an open set the two residuals differ and at least one is positive: take a direction with a positive residual and omit the great sphere $(a-b)\cdot u=0$. There $t_+^d$ has strict Jensen inequality between the residuals, even if the smaller one is nonpositive. This proves strict convexity for $d\ge2$ and existence of a unique minimizer.

If $a\notin\operatorname{int}K$, take a unit vector $v$ with $(x-a)\cdot v\le0$ for all $x\in K$. For $u\cdot v>0$, reflection $R$ in $v^\perp$ gives $h_{K-a}(Ru)\ge h_{K-a}(u)$. At $u=v$, $h_{K-a}(v)\le0<h_{K-a}(-v)$ because $K$ has interior. Pairing $u$ and $Ru$ in the gradient formula therefore gives $\nabla F(a)\cdot v>0$, so the minimizer is interior. There the first-order condition is also that of the strictly convex integral $\int |h_K(u)-a\cdot u|^d\,d\sigma(u)$, proving the $L^d$ characterization. In dimension two this is exactly the Steiner-point formula.

# Six sites and an exact minimizing anchor

Take the six vertices of $$T\times[-1,1],\qquad T=\operatorname{conv}\{(-3,0),(1,4),(1,-4)\}.$$ The exterior angles at these planar vertices, respectively $\pi/2,3\pi/4,3\pi/4$, give Steiner weights $1/4,3/8,3/8$ and hence $s(T)=0$. The Steiner point of the prism is also zero: its support function splits into the sum of the two factors, and in a uniform spherical direction the planar angle is uniform and independent of the perpendicular coordinates and planar radius. The first spherical moment in the planar coordinates is thus proportional to the planar Steiner moment, and the perpendicular moment vanishes by reflection.

Put $c=\cos\theta$, $s=\sin\theta$, and $H(\theta)=\max(-3c,c+4|s|)$. By symmetry and the planar Steiner formula, $\int_0^{2\pi}cH\,d\theta=0$. On $0\le\theta\le\pi$, the two formulas for $H$ switch at $3\pi/4$. Direct integration gives $$\int_0^{2\pi}cH^2\,d\theta=\frac{16}{3}(1-1/\sqrt2),\qquad
 \int_0^{2\pi}c^2H\,d\theta=4\sqrt2+\frac83.$$ Split at $3\pi/4$ and double by symmetry. For $c^3,c^2s,cs^2$ use the primitives $s-s^3/3$, $-c^3/3$, and $s^3/3$. Parameterize the sphere by $u=(r\cos\theta,r\sin\theta,z)$ with $r=\sqrt{1-z^2}$, $d\sigma=d\theta\,dz$. With $h=h_K=rH+|z|$, the identities $\int_{-1}^1r^3\,dz=3\pi/8$ and $\int_{-1}^1|z|r^2\,dz=1/2$ give $$m_x=\int u_xh^2\,d\sigma=\pi(2-\sqrt2),\qquad
 A_{xx}=\int u_x^2h\,d\sigma=\frac{3\pi}{2}(1+\sqrt2).$$ The omitted terms in $m_x$ vanish by $\int cH=0$ and $\int c=0$. Symmetry forces the minimizing anchor onto the $x$-axis. For anchors $t e_x$ in the interior, the volume is $F(0)-t m_x+t^2 A_{xx}$, from expanding the cube and cancelling the odd cubic by antipodal symmetry. Its minimum is at $$a_*=\left(\frac{m_x}{2A_{xx}},0,0\right)
     =\left(\frac{3\sqrt2-4}{3},0,0\right),$$ which lies in the prism and differs from the Steiner point. In particular this is a counterexample even when the anchor is required to lie inside the hull.

# Every higher dimension and a density statement

For $d\ge3$, take all vertices of $T\times[-M,M]^{d-2}$, $M>0$. Its Steiner point is zero by the same separation of the planar angle and perpendicular coordinates. For a uniform spherical direction $u$, put $r=\sqrt{u_1^2+u_2^2}$, $B=\sum_{i=3}^d|u_i|$, and $(u_1,u_2)=r(\cos\theta,\sin\theta)$. The angle is uniform and independent of $(r,B)$, as is seen by normalizing a standard Gaussian vector. The support function is $rH(\theta)+MB$. The $x$-component $\mathbb E[u_1 h^{d-1}]$ of the moment is a polynomial in $M$, with coefficient of $M^{d-1-j}$ equal to $$\binom{d-1}{j}\, \mathbb E[r^{j+1}B^{d-1-j}]\,
 \frac{1}{2\pi}\int_0^{2\pi}\cos\theta\,H(\theta)^j\,d\theta.$$ For $j=0,1$ these coefficients vanish and for $j=2$ the coefficient is strictly positive. Thus the moment, and therefore the gradient, is nonzero at the Steiner point for all sufficiently large $M$.

For density, define $G(K)=\int u\, h_{K-s(K)}(u)^{d-1}\,d\sigma(u)$. The Steiner point belongs to $K$, so its support residual is nonnegative, and $G(K)\ne0$ exactly when it does not minimize. This is an open condition by continuity of support functions and the Steiner point. For an arbitrary $K$, interpolate by Minkowski combinations $(1-t)K+tP_0$ with one fixed counterexample $P_0$ in the same dimension. The Steiner point is Minkowski linear, so $G$ along the interpolation is a vector polynomial in $t$, nonzero at $t=1$. It is nonzero for arbitrarily small positive $t$. If $K$ is a polytope, the interpolants are polytopes as well.

# Related work

Elekes (Elekes 1986) gives convex-hull coverage; Milman, Milman, and Rotem (Milman, Milman, and Rotem 2020) give the radial flower identity, and Calka et al. (Calka, Demichel, and Enriquez 2021) the planar minimum. The new result concerns the higher-dimensional optimizing anchor of (Yankelevsky and Bruckstein 2016).

# AI Usage

OpenAI Dot derived the moment identity, prism and density arguments.

# AI Reviewers

An independent AI pass checked original scope, exact calculation and Hausdorff arguments.





Calka, Pierre, Yann Demichel, and Nathanaël Enriquez. 2021. “Large Planar Poisson–Voronoi Cells Containing a Given Convex Body.” *Annales Henri Lebesgue* 4: 711–57. <https://doi.org/10.5802/ahl.86>.





Elekes, György. 1986. “A Geometric Inequality and the Complexity of Computing Volume.” *Discrete & Computational Geometry* 1: 289–92.





Milman, Emanuel, Vitali Milman, and Liran Rotem. 2020. “Reciprocals and Flowers in Convexity.” In *Geometric Aspects of Functional Analysis: Israel Seminar (GAFA) 2017–2019, Volume II*, 199–227. Lecture Notes in Mathematics. Springer. <https://doi.org/10.1007/978-3-030-46762-3_9>.





Yankelevsky, Yael, and Alfred M. Bruckstein. 2016. “On Optimal Disc Covers and a New Characterization of the Steiner Center.” *Computational Geometry* 52: 1–8. <https://doi.org/10.1016/j.comgeo.2015.10.006>.




