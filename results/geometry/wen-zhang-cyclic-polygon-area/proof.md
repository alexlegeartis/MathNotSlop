# The conjecture

For $n\ge3$, the positive side vectors of nondegenerate convex cyclic $n$-gons form the convex cone $$\mathcal C_n=\{\ell\in(0,\infty)^n:\ 2\max_i\ell_i<\sum_i\ell_i\}.$$ Each vector determines the polygon up to congruence when the cyclic order is fixed (Kouřimská, Skuppin, and Springborn 2016, Theorem 1.1). Write $A(\ell)$ for its area. The sum of polygons used by Wen and R.-X. Zhang (J.-J. Wen and Zhang 2002) is obtained by adding corresponding side lengths and realizing the resulting cyclic polygon, not by Minkowski addition in the plane. Wen and Z.-H. Zhang (J.-J. Wen and Zhang 2010, Example 2.15, (2.53)) explicitly restate the conjecture:

> For convex cyclic $n$-gons with side vectors $\ell^{(k)}$, prove that $$\sqrt{A\!\left(\textstyle\sum_{k=1}^m\ell^{(k)}\right)}
>  \ \ge\ \sum_{k=1}^m\sqrt{A(\ell^{(k)})}.$$



**Theorem 1**. *The function $F=\sqrt A$ is smooth and concave on $\mathcal C_n$. Its Hessian has kernel exactly $\mathbb R\ell$ at $\ell$. Thus the displayed inequality holds, with equality precisely for proportional side vectors.*



# Coordinates and the area differential

Let $2\theta_i$ be the consecutive central angles and $R$ the circumradius. Then $0<\theta_i<\pi$, $\sum\theta_i=\pi$, and $$\ell_i=2R\sin\theta_i,\qquad A=R^2 S,\qquad
 S=\sum_i a_i>0,\quad a_i=\sin\theta_i\cos\theta_i.$$ The area formula sums the *signed* triangle areas from the circumcenter, so a half-angle larger than $\pi/2$ is allowed. These give smooth local coordinates. Indeed if $d\ell=0$ and all cosines are nonzero, summing $d\theta_i=-\tan\theta_i\,dR/R$ gives $dR=0$: the sum of tangents is positive when all half-angles are acute and negative if one is obtuse. In the latter case the acute angles sum to $\delta=\pi-\theta_o<\pi/2$ and $\sum_{i\ne o}\tan\theta_i<\tan\delta$ by the tangent addition formula. If $\theta_o=\pi/2$, the $o$th equation instead directly forces $dR=0$. In each case all $d\theta_i$ then vanish, using $\sum d\theta_i=0$ for the right angle. The inverse function theorem applies.

Differentiating $A$ and using $\sum d\theta_i=0$ gives the particularly simple differential $$dA=\sum_i R\cos\theta_i\,d\ell_i .$$ Since $F$ has degree one, its Hessian annihilates the radial direction in both slots. It suffices to vary the angles with $dR=0$. Set $u_i=d\theta_i$, so $\sum u_i=0$. Differentiating the coefficients of $dA$ in side-length coordinates gives $$\operatorname{Hess}A[d\ell,d\ell]=-2R^2\sum_i a_i u_i^2,\qquad
 dA[d\ell]=-2R^2\sum_i\sin^2\theta_i\,u_i.$$ Consequently, with $D=\operatorname{diag}(a_i)$ and $v_i=\sin^2\theta_i$, $$4A^{3/2}\operatorname{Hess}F[d\ell,d\ell]
 =-4R^4S\,u^{\mathsf T}\!\left(D+\frac{vv^{\mathsf T}}{S}\right)u.$$

# One negative diagonal entry

The matrix in parentheses is positive definite if every $\theta_i$ is acute. At a right angle $D$ has one zero eigenvalue and $v_o=1$ fills its kernel. It remains to consider the obtuse case. Here the matrix is positive on the coordinate hyperplane $u_o=0$, so at most one eigenvalue can be nonpositive. By the determinant lemma its determinant is $$\frac{\det D}{S}\left(S+\sum_i\frac{\sin^4\theta_i}{a_i}\right)
 =\frac{\det D}{S}\sum_i\tan\theta_i>0 .$$ Both factors $\det D$ and $\sum\tan\theta_i$ are negative. Hence the last eigenvalue is positive too. We have strict negativity of the Hessian of $F$ off the radial line. A segment with nonproportional endpoints is nowhere radial, so Jensen’s inequality is strict there. Applying concavity to the average and then using homogeneity proves the conjecture and equality criterion.

# Why the other inequality stops at four sides

A related inequality in (J.-J. Wen and Zhang 2010, Remark 2.16, (2.59)) states that $A(\sum_k\ell^{(k)})^2\le m^3\sum_k A(\ell^{(k)})^2$ for $n=3,4$ if each coordinate of the slack vector $t_i=\tfrac12\sum_j\ell_j-\ell_i$ is nondecreasing in $k$. We do not attribute an unrestricted version to that remark.



**Proposition 2**. *This upper bound cannot extend to any $n\ge5$, even for two arbitrarily near-regular polygons.*



At the regular unit side-vector $\mathbf1$, change $t_1$ alone at unit speed. The side variation has coordinates $w_i=1/(n-2)-\mathbf1_{\{i=1\}}$, since the semiperimeter is $\sum_i t_i/(n-2)$. Decompose $w=c\mathbf1+z$, with $c=2/[n(n-2)]$, $\sum z_i=0$ and $\sum z_i^2=(n-1)/n$. At the regular polygon, $\theta=\pi/n$, $A=n/(4\tan\theta)$, and symmetry gives $dA[z]=dR[z]=0$. The formulas above yield $\operatorname{Hess}(A^2)[z,z]=-A\tan\theta\sum z_i^2$. The mixed radial term vanishes by symmetry, and the radial term is $12A^2 c^2$ by homogeneity. Thus $$\operatorname{Hess}(A^2)[w,w]=
 \frac{3}{(n-2)^2\tan^2(\pi/n)}-\frac{n-1}{4}<0 .$$ The sign follows from $\tan(\pi/n)>\pi/n$ and $(n-1)(1-2/n)^2\ge36/25>12/\pi^2$ for $n\ge5$. The two vectors $\mathbf1\pm\epsilon w$ have ordered slacks, but their midpoint violates convexity of $A^2$ for sufficiently small $\epsilon>0$. By degree-four homogeneity that is exactly a violation of the proposed extension.

# Related Work

The 2002 conjecture is attributed and restated in the 2010 primary source (J.-J. Wen and Zhang 2010), which proves the three- and four-sided cases from Heron’s and Brahmagupta’s formulas. Fixed-perimeter cyclic area is classically Schur-concave (Marshall, Olkin, and Arnold 2011, sec. 6.E.6). That statement compares a side vector with its more balanced versions; it does not yield joint concavity of $\sqrt A$ along arbitrary segments. The variational proof of existence in (Kouřimská, Skuppin, and Springborn 2016) uses concavity of a different function in angle coordinates.

# AI Usage

OpenAI Dot developed the area Hessian, the rank-one argument for an exterior circumcenter, and the regular-polygon counterexample to the companion extension. It checked the source formulations and wrote the note.

# AI Reviewers

A separate Dot agent checked the angle coordinates and area derivatives, the inertia calculation in the obtuse case, the equality criterion, and the sign of the slack perturbation. No human or formal verification is asserted.





Kouřimská, Hana, Lara Skuppin, and Boris Springborn. 2016. “A Variational Principle for Cyclic Polygons with Prescribed Edge Lengths.” In *Advances in Discrete Differential Geometry*, 177–95. Springer. <https://doi.org/10.1007/978-3-662-50447-5_5>.





Marshall, Albert W., Ingram Olkin, and Barry C. Arnold. 2011. *Inequalities: Theory of Majorization and Its Applications*. 2nd ed. Springer. <https://doi.org/10.1007/978-0-387-68276-1>.





Wen, Jia-Jin, and Zhi-Hua Zhang. 2010. “Jensen Type Inequalities Involving Homogeneous Polynomials.” *Journal of Inequalities and Applications* 2010: 850215. <https://doi.org/10.1155/2010/850215>.





Wen, J.-J., and R.-X. Zhang. 2002. “Two Conjectured Inequalities Involving the Sums of Inscribed Polygons in Some Circles.” *Journal of Shanxi Normal University* 30 (supplement 1): 12–17.




