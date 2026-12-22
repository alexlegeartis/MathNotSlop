# The question and answer

Problem A23 asks for the maximum of $|K|/P(K)^\alpha$ for $K$ inside a given planar convex host and $0<\alpha<2$ (Croft, Falconer, and Guy 1991, 35). Here $P$ is the full perimeter in the plane, not perimeter relative to the host. This note addresses that planar power-quotient question; it does not address the separate three-dimensional and fixed-width questions in A23.

Let $\Omega$ be the compact convex host, $B$ the closed unit disk, and $R$ the inradius. Write $$C_r=\{x:x+rB\subset\Omega\},\qquad K_r=C_r+rB,\qquad
  s(r)=\frac{rP(K_r)}{|K_r|}\quad (0\le r\le R).$$ The incenter set $C_R$ is a segment (possibly a point): an interior ball in $C_R$ would yield an inscribed disk larger than $R$. Write $L$ for its length and set $$s_R=\frac{2L+2\pi R}{2L+\pi R}.$$



**Theorem 1**. *The function $s$ increases strictly from $0$ to $s_R$. For $0<\alpha\le s_R$ with $\alpha<2$, the unique convex maximizer is $K_r$ at the unique solution of $s(r)=\alpha$. For $s_R<\alpha<2$, the maximizers are precisely the radius-$R$ stadia whose center segments are subsegments of $C_R$ of length $$\ell_\alpha=\frac{\pi R(2-\alpha)}{2(\alpha-1)} .$$ The same description applies up to null sets to arbitrary measurable competitors of finite perimeter and positive area.*



# Fixed-area shapes and the radius equation

We use the planar fixed-area isoperimetric classification (Stredulinsky and Ziemer 1997, Theorem 3.14 in the preprint); see also (Leonardi and Saracco 2022, Theorems 2.3–2.4). Up to null sets, least-perimeter sets are disks for areas at most $\pi R^2$, radius-$R$ stadia with center segment in $C_R$ up to area $\pi R^2+2RL$, and $K_r$ for the remaining areas up to $|\Omega|$. Indeed for $r<R$ the convex core $C_r$ is the closure of its interior, so the no-neck classification has no extra one-dimensional pieces at those radii. At $R$ the core is the segment $C_R$. Since a maximizer at its own area has least perimeter, it is enough to optimize over these shapes.

Let $a(r)=|C_r|$, $p(r)=P(C_r)$, $A(r)=|K_r|$, and $P(r)=P(K_r)$; at the segment limit take $p(R)=2L$ as in Steiner’s formula. Continuity of the inner parallel sets follows from compact nesting, and below $R$ also by approximating a center at radius $r$ by its convex combinations with a center at radius $R$. Thus the areas and perimeters are continuous, with the stated perimeter convention. Steiner’s formula and coarea for distance to the boundary give $$P=p+2\pi r,\qquad A=a+rp+\pi r^2,\qquad
 a(r)=\int_r^R p(t)\,dt,\qquad A'=rP'$$ where the derivative identity is almost everywhere. The inclusion $$(1-\lambda)C_r+\lambda C_t\subset C_{(1-\lambda)r+\lambda t}$$ and Minkowski additivity and monotonicity of perimeter make $p$ concave. The openings $K_r$ decrease by inclusion, since each radius-$r$ disk through a point contains a radius-$t$ disk through that point if $t\le r$. Hence $P'\le0$. These functions are locally absolutely continuous for $0<r<R$.

At a differentiability point put $d=-P'\ge0$. If $d>0$, set $D=-p'=d+2\pi$. Concavity bounds $p(t)$ for $t\ge r$ by its tangent $p(r)-D(t-r)$. Integrating the positive part of that tangent gives $D a(r)\le p(r)^2/2$, and hence $d a(r)\le p(r)^2/2$; the latter also holds for $d=0$. Now $$A^2s'=PA-rd(A-rP),\qquad A-rP=a-\pi r^2.$$ If $A-rP\le0$, the right side is at least $PA>0$. Otherwise $rd(A-rP)\le r p^2/2\le rP^2/2<PA$. Thus $s'>0$ almost everywhere, proving strict increase. Continuity and Steiner’s formula at $R$ give $s(0)=0$ and $s(R)=s_R$.

# Optimizing the quotient

Along the openings, $$\left(\frac{A}{P^\alpha}\right)'=
 \frac{A P'}{P^{\alpha+1}}(s-\alpha).$$ Thus the quotient grows up to the stated radius and falls afterward, or grows up to $R$ if $\alpha>s_R$. A flat portion away from the root has $P$ constant. Nested convex bodies with equal perimeter coincide by Cauchy’s perimeter formula, so a flat portion introduces no additional maximizing shape.

A radius-$R$ stadium with center length $\ell$ has area $2R\ell+\pi R^2$ and perimeter $2\ell+2\pi R$. The derivative of its quotient in $\ell$ has the sign of $$2(1-\alpha)\ell+(2-\alpha)\pi R .$$ For $\alpha\le s_R$ the best stadium is the full-core one, already among the openings. If $\alpha>s_R$ the derivative changes sign once at $\ell_\alpha\in(0,L)$, giving exactly the stadia in the theorem. A disk smaller than the inball has strictly smaller quotient since its quotient is proportional to $r^{2-\alpha}$. This proves the classification.

# Related work

The fixed-area shape family predates this work. The classical $\alpha=1$ case gives the inner Cheeger equation $|C_r|=\pi r^2$ (Kawohl and Lachand-Robert 2006). Cañete restates the power-quotient question and points to generalized Cheeger theory (Cañete 2022, Remark 7). Pratelli and Saracco treat, among other cases, rectangles and curved strips (Pratelli and Saracco 2017). With $q=1/\alpha$, Caroccia and Saracco prove single-valued optimal volume for $1/2<q<1$ in a larger class of planar domains (Caroccia and Saracco 2023); their general no-neck result leaves open single-valuedness for $q>1$. The strict monotonicity argument here gives the explicit selector and stadium threshold in every planar convex host, including $\alpha<1$. It is not a claim about general nonconvex hosts.

# AI Usage

OpenAI Dot derived the monotonicity inequality and the opening-to-stadium threshold, using the established fixed-area isoperimetric classification. No computer certificate or formal proof software was used.

# AI Reviewers

An independent OpenAI reviewer checked the original question’s scope, the convex-host profile input, the concave-tangent bound, and all endpoint and stadium cases.





Cañete, Antonio. 2022. “Cheeger Sets for Rotationally Symmetric Planar Convex Bodies.” *Results in Mathematics* 77: 9. <https://doi.org/10.1007/s00025-021-01539-7>.





Caroccia, Marco, and Giorgio Saracco. 2023. “Isoperimetric Sets and $p$-Cheeger Sets Are in Bijection.” *Journal of Geometric Analysis* 33: 129. <https://doi.org/10.1007/s12220-022-01157-x>.





Croft, Hallard T., Kenneth J. Falconer, and Richard K. Guy. 1991. *Unsolved Problems in Geometry*. Springer. <https://doi.org/10.1007/978-1-4612-0963-8>.





Kawohl, Bernhard, and Thomas Lachand-Robert. 2006. “Characterization of Cheeger Sets for Convex Subsets of the Plane.” *Pacific Journal of Mathematics* 225: 103–18. <https://doi.org/10.2140/pjm.2006.225.103>.





Leonardi, Gian Paolo, and Giorgio Saracco. 2022. “The Isoperimetric Problem in 2d Domains Without Necks.” *Calculus of Variations and Partial Differential Equations* 61: 56. <https://doi.org/10.1007/s00526-021-02153-9>.





Pratelli, Aldo, and Giorgio Saracco. 2017. “On the Generalized Cheeger Problem and an Application to 2D Strips.” *Revista Matemática Iberoamericana* 33: 219–37. <https://doi.org/10.4171/RMI/934>.





Stredulinsky, Edward W., and William P. Ziemer. 1997. “Area Minimizing Sets Subject to a Volume Constraint in a Convex Set.” *Journal of Geometric Analysis* 7: 653–77. <https://doi.org/10.1007/BF02921639>.




