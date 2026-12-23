# Question

In [AIM Problem 10 (2007)](https://aimath.org/WWN/fourierconvex/fourierconvex.pdf#page=3), Schneider asks whether for most origin-symmetric convex bodies $K$ the intersection body $IK$ is not the polar of a zonoid, with *most* understood in the Baire sense. This is equivalent to the density conjecture following Theorem 5.4 of his [2006 Crofton survey](https://home.mathematik.uni-freiburg.de/rschnei/Wuhan.pdf#page=21) (Schneider 2006): the Busemann hypersurface area of the norm with unit ball $K$ admits a positive Crofton measure precisely when $(IK)^\circ$ is a zonoid.



**Theorem 1**. *For $n\ge3$, the origin-symmetric convex bodies $K\subset\mathbb R^n$ for which $(IK)^\circ$ is not a zonoid form a Hausdorff-open dense set. In dimension two, every $(IK)^\circ$ is a zonoid.*



# Operators

Put $m=n-1$, let $\sigma$ be area on $S^{n-1}$, and let $R$ be the Funk transform with unnormalized spherical area on each equator. It is self-adjoint by the rotation-invariant incidence measure on perpendicular pairs, acts on distributions by duality, preserves positivity, and commutes with the spherical Laplacian $\Delta$ by rotation equivariance. A centered zonoid has support function $C\mu(u)=\int |u\cdot v|\,d\mu(v)$ for an even finite positive measure $\mu$. We have $$(\Delta+m)C\mu=2R\mu.                                      \tag{1}$$ For a point mass this follows from the derivative jump of $|u\cdot v|$ across its equator and the degree-one eigenvalue $-m$ off that equator; then integrate in $v$. We also use injectivity of $C$ on even measures (Schneider 2014), including on equators. It follows from (1) and the nonzero even-degree Funk eigenvalues; on a circle the Funk transform on even functions is twice the right-angle rotation.

For $h=h_{K^\circ}$, put $g=h^{-m}$ and $f=Rg$. Polar coordinates in each section give $\rho_{IK}=f/m$, and Busemann’s theorem gives convexity of $IK$ for symmetric $K$ (Gardner 2006). Thus $h_{(IK)^\circ}=m/f$. It suffices to test whether $1/f=C\mu$.

# An inequality forced by the walls

Suppose $K=P$ is a full-dimensional origin-symmetric polytope. On each spherical region where one vertex $a$ of $P^\circ$ attains its support, $h(u)=a\cdot u$ and $\Delta h=-m h$. The ordinary density of $\Delta g$ away from the walls is therefore $$M=m^2g+m(m+1)\frac{g|\nabla h|^2}{h^2}\ \ge\ m^2g.                  \tag{2}$$ Gradients here are spherical. The normal derivative of the maximum of linear forms defining $h$ jumps upward when measured in a fixed direction crossing a wall; that of $g=h^{-m}$ jumps downward. Group all walls by their distinct supporting equators $H_i=u_i^\perp\cap S^{n-1}$. Let $D_i=q_i\,\sigma_{H_i}$, where $q_i$ is the nonnegative downward jump, zero outside wall patches. Green’s formula on the regions gives $$\Delta g=M\sigma-\sum_i D_i.                       \tag{3}$$ Boundary terms involving $g$ itself cancel by continuity. Lower-dimensional intersections have zero wall area and contribute no extra terms in this weak differentiation of $\nabla g$. The $D_i$ are even.

Assume $1/f=C\mu$. At $u_i$ take the sum of the one-sided derivatives in tangent directions $w$ and $-w$. For $C\mu$, the contributions from outside $H_i$ cancel, and the sum is $2\int_{H_i}|w\cdot v|\,d\mu(v)$. For $f$, rotate its equator so the normal moves from $u_i$ in direction $w$. Each $v\in H_i$ moves with velocity $-u_i(w\cdot v)$. Except on intersections with other wall equators, which have zero equatorial area, the sum of the two derivatives of $g$ is $-q_i(v)|w\cdot v|$, including zero on smooth parts. Lipschitz bounds justify both differentiations under the integrals. Taking the reciprocal derivative shows $$2\int_{H_i}|w\cdot v|\,d\mu(v)
          = f(u_i)^{-2}\int_{H_i}|w\cdot v|\,dD_i(v).$$ Even cosine injectivity in $u_i^\perp$ implies $$\mu|_{H_i}=\frac{D_i}{2f(u_i)^2}.                        \tag{4}$$ Hence $\mu(H_i\cap H_j)=0$ for $i\ne j$, by absolute continuity of $D_i$ in equatorial area. The sum of the restrictions is dominated by $\mu$. With $F=\max f$, (1), (3) and positivity of $R$ give $$(\Delta+m)(1/f)=2R\mu
       \ \ge\ \sum_i f(u_i)^{-2} RD_i
       \ \ge\ F^{-2}R(M\sigma-\Delta g).                               \tag{5}$$ This is an inequality of distributions; individual transformed wall measures need no pointwise estimates.

# A contradiction at a maximal section

Let $K$ now be symmetric with $h=h_{K^\circ}$ smooth. Suppose symmetric polytopes $P_j\to K$ all satisfy the zonoid condition. Use $h_j=h_{P_j^\circ}$, $g_j=h_j^{-m}$, $f_j=Rg_j$, and define $M_j$ by (2). The supports converge uniformly on the sphere and, by homogeneous extension, on compact annuli. At differentiability points their gradients converge uniformly to those of $h$: the forward and backward finite differences of a convex support along each Cartesian coordinate squeeze its partial derivative. For fixed step the finite differences converge uniformly, and smoothness of $h$ lets the step tend to zero uniformly. Thus $M_j\to M$ in $L^1(\sigma)$, where $M$ is the smooth expression in (2).

In (5) pass to the limit against smooth tests using $g_j\to g,\ f_j\to f,\ 1/f_j\to1/f$ uniformly. The resulting smooth inequality is pointwise: $$(\Delta+m)(1/f)\ \ge\ F^{-2}(RM-\Delta f).$$ At a maximizer, $f=F$ and $\nabla f=0$. Substituting the reciprocal Laplacian cancels the terms $-F^{-2}\Delta f$ and gives $$\frac mF\ \ge\ \frac{RM}{F^2}
                       \ \ge\ \frac{m^2}{F},$$ a contradiction for $m\ge2$.

Bodies with smooth polar support are dense: mollify support functions by nonnegative approximate identities on the rotation group and then polarize. Symmetric polytopes are also dense, and the contradiction shows that sufficiently close polytopal approximants of every smooth-polar-support body fail the zonoid condition. The class of zonoids is closed, and $K\mapsto m/f$ is continuous in the Hausdorff topology here by uniform convergence of reciprocal supports and Funk transforms. Failure is therefore open and dense. In dimension two, centrally symmetric polygons are zonotopes and approximate every centrally symmetric convex body, which gives the exception.

# Related work

Schneider had already exhibited examples both with and without a positive Crofton measure arbitrarily close to the Euclidean ball (Schneider 2001, Theorem 1). His negative example detects a nonsmooth exposed face by directional derivatives, then uses the fact that a face of a zonoid is a Minkowski summand (Schneider 2006, Theorems 5.4–5.5). The generic conjecture is also restated in his 2010 Oberwolfach report. The distinction here is that we use the exact contribution of every radial wall, positivity of the remaining measure, and a smooth-limit inequality at a maximal section, rather than an obstruction in a specially constructed face.

# AI Usage

OpenAI Dot formulated the wall restrictions, derived the summed measure inequality and smooth-limit maximum argument, and checked the original formulations and relevant antecedents.

# AI Reviewers

An independent OpenAI review checked the original AIM statement, the distributional and wall formulas, positivity after removing the wall measures, the smooth limit and the open-dense conclusion. No formal verification is claimed.





Gardner, Richard J. 2006. *Geometric Tomography*. 2nd ed. Vol. 58. Encyclopedia of Mathematics and Its Applications. Cambridge University Press.





Schneider, Rolf. 2001. “On the Busemann Area in Minkowski Spaces.” *Beiträge Zur Algebra Und Geometrie* 42 (1): 263–73. <https://ftp.gwdg.de/pub/misc/EMIS/journals/BAG/vol.42/no.1/17.html>.





———. 2006. “Crofton Measures in Projective Finsler Spaces.” In *Integral Geometry and Convexity*, edited by Eric L. Grinberg, Shougui Li, Gaoyong Zhang, and Jiazu Zhou, 67–98. World Scientific. <https://home.mathematik.uni-freiburg.de/rschnei/Wuhan.pdf>.





———. 2014. *Convex Bodies: The Brunn–Minkowski Theory*. 2nd ed. Vol. 151. Encyclopedia of Mathematics and Its Applications. Cambridge University Press.




