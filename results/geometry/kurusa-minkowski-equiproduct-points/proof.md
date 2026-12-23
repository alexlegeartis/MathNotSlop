# The norm determined by a point

> Is there a convex curve in a Minkowski plane with at least two equiproduct points? If so, is the Minkowski plane a model of the Euclidean geometry? *Kurusa, Open Question 7.7.4, p. 251 (Kurusa 2024).*

The answers are yes and no. Choose an auxiliary Euclidean structure. For a convex disk $K$, an interior point $p$, and a Euclidean unit vector $u$, let $r_p(u)>0$ be the Euclidean distance from $p$ to $\partial K$ in direction $u$. In a norm $N$ the unsigned chord product is $$N(u)^2 r_p(u)r_p(-u).$$ Using signed distances instead just negates this product. After normalizing its constant value to one, the norm is thus forced: its unit ball must have radial function $$R_p(u)=\sqrt{r_p(u)r_p(-u)}.$$ This radial function is even. The only remaining requirement is convexity of the radial disk.



**Theorem 1**. *Let $K=-K$ have a $C^2$ boundary with everywhere positive Euclidean curvature. If $K$ is not an ellipse, then for every sufficiently small $p\ne0$ some non-Euclidean norm makes both $p$ and $-p$ interior equiproduct points of $\partial K$.*





*Proof.* At $p=0$ we have $R_0=r_0$. As $p\to0$, $r_p\to r_0$ in $C^2(S^1)$: in a local defining equation for the boundary, solve for $r$ in $p+ru\in\partial K$. The radial derivative is nonzero because a supporting line at the boundary point cannot contain the interior point $0$; finitely many such charts cover the curve. Hence also $R_p\to R_0$ in $C^2$. The polar curvature numerator $$R_p^2+2(R_p')^2-R_p R_p''$$ is strictly positive at $p=0$, uniformly on the circle, and remains so for small $p$. The resulting simple closed polar curve has positive curvature, so bounds a convex centrally symmetric disk. Its gauge is the required norm. Central symmetry gives $r_{-p}(u)=r_p(-u)$, so the second chord product agrees with the first in every direction.

The restrictions to $S^1$ of homogeneous quadratics form a finite-dimensional closed subspace of $C(S^1)$. Because $K$ is not an ellipse, $1/R_0^2$ does not belong to it. Uniform convergence keeps $1/R_p^2$ outside that subspace for sufficiently small $p$, so the new unit ball is not an ellipse either. ◻



For instance take $K=\{(x,y):x^2+y^2+x^4\le1\}$. The defining polynomial has positive definite Hessian and nonzero gradient on the level set, giving positive curvature. Its horizontal and vertical reflection symmetries would force any defining ellipse to have axes in those directions, making $y^2$ affine in $x^2$ along the boundary, contrary to $y^2=1-x^2-x^4$.

# Why polygons cannot give such an example

Let $K$ be a convex polygon with an interior equiproduct point $p$, and let $A$ denote the gauge of $K-p$. The chord formula becomes $N(v)=c\sqrt{A(v)A(-v)}$ for every $v$, with $c>0$. Subdivide the plane into finitely many convex angular sectors where $A(v)=L(v)$ and $A(-v)=M(v)$ are linear and positive in the sector interior. The geometric mean of two positive linear functions is concave there, whereas $N$ is convex. Equality at the midpoint of any two vectors $v,w$ in the sector therefore forces $L(v)M(w)=L(w)M(v)$, by equality in the Cauchy–Schwarz inequality. The ratio $A(v)/A(-v)$ is constant on each sector. It is continuous on $S^1$, so all these constants agree, and replacing $v$ by $-v$ shows that the constant is one. Hence $K-p$ is centrally symmetric and $N=cA$. A bounded disk cannot have two centers of symmetry, since their two reflections would give a nonzero translation preserving the disk.

# Related work

The classical Euclidean result recalled by Kurusa characterizes circles from two equiproduct points. Our construction changes the norm rather than the Euclidean theorem. Petty and Crotty (Petty and Crotty 1970, Theorem 3) had already tailored a norm so that a convex body has two *equichordal* points. Their invariant is a sum of the two radii along a chord, not the product considered here.

#### AI Usage.

OpenAI Dot derived the radial norm, the perturbation argument and the polygonal obstruction, compared them with the cited results, and drafted the note.

#### AI Reviewers.

A second OpenAI Dot agent checked the chord equation, curvature and nonellipse arguments, symmetry, and the polygonal rigidity proof. No formal verification is claimed.





Kurusa, Árpád. 2024. “Metric Characterizations of Projective-Metric Spaces.” In *Surveys in Geometry II*, edited by Athanase Papadopoulos, 225–56. Springer. <https://doi.org/10.1007/978-3-031-43510-2_7>.





Petty, C. M., and J. M. Crotty. 1970. “Characterizations of Spherical Neighbourhoods.” *Canadian Journal of Mathematics* 22 (2): 431–35. <https://doi.org/10.4153/CJM-1970-051-9>.




