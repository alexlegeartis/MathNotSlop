# The question

For a convex body $K$ of dimension $m$ and a point $p$ in its interior, let $$M_K(p)=\int_{S^{m-1}}\rho_{K-p}(u)\,d\omega_{m-1}(u),$$ where $\rho_{K-p}(u)=\max\{r\geq0:p+ru\in K\}$ and $\omega_{m-1}$ is normalized spherical measure in the direction space of $K$. For a section $K\cap H$ we use its own direction space. The normalization does not change any of the comparisons below.

> If $M_{K\cap H}(a)\leq M_{K\cap H}(b)$ for every affine hyperplane $H$ containing $a,b$, must $M_K(a)\leq M_K(b)$? *Herburt, Problem 7, p. 219 (2009; proceedings of the 2007 Będlewo workshop)*



**Theorem 1**. *For each $d\geq3$ there is a smooth uniformly convex body $K\subset\mathbb R^d$ and two interior points $a,b$ such that every hyperplane through them has $M_{K\cap H}(a)<M_{K\cap H}(b)$, but $M_K(a)>M_K(b)$. In dimension $2$ a disk refutes the original nonstrict implication.*



# A smooth body with a reversed comparison

Fix a unit axis $e$, set $t=e\cdot u$ for unit $u$, and put $$c=\tfrac12\left(\frac3{d+1}+\frac3{d+2}\right),\qquad
 \phi(t)=t^3-ct,\qquad
 \rho(u)=\exp\bigl(\phi(e\cdot u)/10\bigr).
 \tag{1}$$ To see that $\rho$ defines a smooth uniformly convex body, write $h=1/\rho$ on the sphere and extend it one-homogeneously to $G(x)=\|x\|h(x/\|x\|)$, with $G(0)=0$. On directions tangent to the sphere the Hessian of $G$ at a unit vector is $\nabla_S^2h+hI$, and the radial direction is a kernel direction. Now $$\nabla_S^2\phi(t)=6t\,dt\otimes dt-(3t^2-c)tI.$$ Using $0\leq c\leq1$ and $\|dt\|^2=1-t^2$, its norm is at most $9$. Consequently $$\nabla_S^2h+hI
  =h\left[I-\tfrac1{10}\nabla_S^2\phi
                  +\tfrac1{100}d\phi\otimes d\phi\right]
  \succeq (h/10)I .$$ Thus $G$ is convex along lines not through the origin by its Hessian, and along lines through the origin by the increasing slope across $0$. The set $K=\{G\leq1\}$ is a compact convex body with radial function (1). Its boundary is a smooth level set: $\nabla G(x)\cdot x=1$ there. The Hessian is positive on its tangent spaces, since its only kernel direction is radial and hence not tangent. Compactness gives uniform positivity of the second fundamental form.

Let $E$ be any $m$-dimensional subspace containing $e$, and write $F_m(s)=M_{K\cap E}(s e)$ for $s$ near zero. Axial symmetry makes $F_m$ independent of the choice of $E$. For a unit direction $u\in E$ write $r(s,u)$ for its forward radial length from $se$. Differentiating $G(se+r(s,u)u)=1$ at $s=0$ gives $$\partial_s r(0,u)
   =-t-\nabla_S\log h(u)\cdot e
   =-t+\tfrac1{10}(1-t^2)(3t^2-c).$$ Here $\nabla G(\rho(u)u)=h(u)u+\nabla_S h(u)$, so the implicit derivative divides by $h(u)>0$. The denominator has a positive minimum on the sphere, giving smooth dependence and uniform differentiation near zero. The coordinate $T=e\cdot u$ under normalized spherical measure in $E$ has $\mathbb ET=0$, $\mathbb ET^2=1/m$, and $\mathbb ET^4=3/[m(m+2)]$. Integrating yields $$F_m'(0)=\frac{m-1}{10m}
                       \left(\frac3{m+2}-c\right).          \tag{2}$$ The right side is positive at $m=d-1$ and negative at $m=d$. Choose $a=0$ and $b=se$ for sufficiently small $s>0$. Their common hyperplanes all contain the axis. Formula (2) gives the strict order on each of them and the reverse order in $K$.

In dimension two take the unit disk, $a=0$ and $b=se$ with $0<s<1$. Their common line has the same sum of its two opposite chord lengths at both points. In the full disk the radial length from $b$ is $-st+\sqrt{1-s^2+s^2t^2}$. The first term averages to zero and the second averages to less than $1=M_K(a)$.

# Prescribing the variation in every dimension

More generally, replace $\phi$ in (1) by an odd polynomial and $1/10$ by a sufficiently small positive $\varepsilon$. The same Hessian argument gives uniform convexity. If $\phi'(t)=\sum_{j=0}^{d-2}a_jt^{2j}$, the derivative is $$F_m'(0)
   =\varepsilon\frac{m-1}{m}
      \sum_{j=0}^{d-2}
      \frac{a_j(2j-1)!!}{\prod_{i=1}^{j}(m+2i)} .          \tag{3}$$ The empty product and $(-1)!!$ are one. This follows by integrating $(1-T^2)\phi'(T)$, using $\mathbb ET^{2j}=(2j-1)!!/[m(m+2)\cdots(m+2j-2)]$. Multiplication of the sum in (3) by $Q(m)=\prod_{i=1}^{d-2}(m+2i)$ gives a polynomial basis with degrees $d-2-j$, one of each degree from zero to $d-2$. All factors outside the resulting polynomial are positive for $m=2,\ldots,d$. Interpolation at these $d-1$ values prescribes the derivative vector up to the common factor $\varepsilon>0$. In particular all strict sign patterns are possible simultaneously for one small axial displacement.

# Related Work

Herburt’s original question is Problem 7 in the published Będlewo problem list (Herburt 2009). Herburt, Moszyńska and Peradzyński studied continuity and additivity for radial centres (Herburt, Moszyńska, and Peradzyński 2005); Herburt proved interiority for the order-one radial centre of a smooth convex body (Herburt 2008). Our comparison is for two prescribed interior points and their common sections.

# AI Usage

OpenAI Dot developed the explicit radial perturbation, its first-variation formula, and the interpolation of signs across dimensions. The proof uses exact moment identities and no computer-assisted case check.

# AI Reviewers

An independent OpenAI reviewer checked the source question, the level-set convexity and exact radial derivative, the strict sectional and ambient comparisons, the planar disk case, and the interpolation in all dimensions.





Herburt, Irmina. 2008. “Location of Radial Centres of Convex Bodies.” *Advances in Geometry* 8: 309–13. <https://doi.org/10.1515/advgeom.2008.019>.





———. 2009. “Dual Volumes and Affine Sections.” In *Convex and Fractal Geometry*, edited by Robert J. MacG. Dawson, Irmina Herburt, Maria Moszyńska, and Dorette Pronk, 84:219. Banach Center Publications. Institute of Mathematics, Polish Academy of Sciences. <https://www.impan.pl/shop/media/volume_intro/bc84-0-003.pdf#page=3>.





Herburt, Irmina, Maria Moszyńska, and Zbigniew Peradzyński. 2005. “Remarks on Radial Centres of Convex Bodies.” *Mathematical Physics, Analysis and Geometry* 8: 157–72. <https://doi.org/10.1007/s11040-005-2968-4>.




