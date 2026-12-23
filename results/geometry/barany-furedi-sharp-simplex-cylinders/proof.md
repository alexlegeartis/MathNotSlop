# The conjecture

For a compact convex set $F$ and $\zeta>0$, its $\zeta$-cylinder consists of the points whose orthogonal projection onto $\operatorname{aff}F$ belongs to $F$ and is at distance at most $\zeta$. Bárány and Füredi covered the convex hull of a set $X$ in the unit ball by cylinders over the convex hulls of its $r$-element subsets, with $1\le r\le d$. They then asked, using $k$ for the number of points rather than the face dimension:



“We conjecture that the smallest value of $\zeta$ for which Lemma 2 holds is $((d-k+1)/(dk))^{1/2}$.”

[Bárány and Füredi, Remark after Lemma 2, p. 655 (1988).](https://www.renyi.hu/~barany/cikkek/29.pdf#page=6)



We prove this statement for all $X$ with at least $r$ points. With $k=r-1$, the equivalent simplex-skeleton bound is Open Problem 5 of Bezdek and Lángi (Bezdek and Lángi 2019, Open Problem 5, pp. 259–260). The spherical and hyperbolic versions are not addressed here.



**Theorem 1**. *Let $S$ be an $n$-dimensional simplex in a Euclidean unit ball, and let $S^{(k)}$ be the union of its $k$-faces. If $0\le k\le n$ and $x\in S$, then $$\operatorname{dist}(x,S^{(k)})^2
  \le A_{n,k}(1-|x|^2),\qquad
  A_{n,k}=\frac{n-k}{n(k+1)}.$$ For $1\le k<n$ and a full-dimensional simplex, equality at a positive distance holds exactly when $S$ is a regular sphere-inscribed simplex and $x=0$.*



# Proof of the estimate

For an affine subspace $E$, let $o_E$ be the orthogonal projection of the ambient ball center onto $E$. The squared radius of the section is $R_E^2=1-|o_E|^2$, and the identity $$R_E^2-|y-o_E|^2=1-|y|^2 \qquad (y\in E)$$ lets us use a centered unit ball in the affine span after scaling. It also preserves the residual factor on any subface used in the induction.

Let $x=\sum_{i=0}^n t_i v_i$ in the relative interior of $S$. The variance identity gives $\sum_i t_i|x-v_i|^2\le 1-|x|^2$, which proves the case $k=0$ (including zero weights). Let $\rho$ be the distance to the relative boundary. Deleting $v_i$ and renormalizing the remaining weights gives a point $q_i$ on the opposite facet with $$\rho\le |x-q_i|=\frac{t_i}{1-t_i}|x-v_i|.$$ Consequently, $$1-|x|^2\ge
 \rho^2\sum_i\frac{(1-t_i)^2}{t_i}
 =\rho^2\left(\sum_i\frac1{t_i}-2(n+1)+1\right)
 \ge n^2\rho^2.$$ This holds also on the relative boundary, where $\rho=0$, and proves the case $k=n-1$.

For fixed $k\ge1$, induct on $n$, with $k=n$ trivial. Use the affine span as the ambient space for the induction step. A boundary point is handled by applying the estimate on any containing facet. For an interior point $x$, put $$c=A_{n-1,k},\quad a=1-c,\quad b=x/a,\quad C=c+a/n^2=A_{n,k}.$$ For a trial point $u$ on a facet define $$F(u)=|x-u|^2+c(1-|u|^2)
     =a|u-b|^2+c(1-|x|^2/a).$$ We choose a facet and take $q$ to be the nearest point to the *original* point $x$ on that facet.

If $b$ is interior, let $y$ be a closest boundary point to $b$ and choose a facet containing $y$. Its projection $q$ of $x$ satisfies $|y-x|^2\ge |q-x|^2+|q-y|^2$. Expanding both distances to $b$ gives $$|q-b|^2-|y-b|^2
 \le -|q-y|^2+2|q-y|\,|x-b|\le |x-b|^2.$$ Use the boundary estimate at $b$ and $|x-b|=c|x|/a$ to get $$\begin{aligned}
 F(q)
 &\le F(y)+a|x-b|^2\\
 &\le C-\left(c+\frac1{a n^2}\right)|x|^2
 \le C(1-|x|^2).
\end{aligned}$$ If $b$ is not interior, let $y=x+t(b-x)$ be the first boundary point on $[x,b]$, with $0<t\le1$, and choose a facet containing it. The projection inequality $(x-q)\cdot(y-q)\le0$ yields $(q-x)\cdot(b-x)\ge |q-x|^2/t$. It follows that $|q-b|\le|x-b|$, so $F(q)\le F(x)=c(1-|x|^2)$.

Let $T$ be the smallest face containing $q$. The vector $x-q$ is perpendicular to $\operatorname{aff}T$, as $q$ is in its relative interior. If $\dim T\le k$, use $z=q$. Otherwise, the induction hypothesis gives $z\in T^{(k)}$ with $|q-z|^2\le c(1-|q|^2)$, since $A_{\dim T,k}\le c$. Thus in both cases $z\in S^{(k)}$, and Pythagoras gives $|x-z|^2\le F(q)$. The use of $b$ selects the facet; the separate projection of $x$ makes this last step orthogonal.

# Sharpness and the cylinder condition

For $1\le k<n-1$, the displayed estimate is strict at $x\ne0$ when the distance is positive: a boundary point uses a smaller coefficient, the exterior case uses $c<C$, and the interior case has $a<1$. At $x=0$ equality requires equality in the facet estimate. In the base case $k=n-1$ that same facet estimate gives the equality conditions directly. They force every vertex to be on the sphere, all $t_i$ equal, and each $q_i$ to be a closest boundary point. The vector $q_i-x=-(v_i-x)/n$ is then perpendicular to the opposite facet. Hence the equal-length vectors $v_i-x$ have equal off-diagonal inner products, so $S$ is regular with center $x$. Its vertices are on the unit sphere, whence $x=0$. For a regular unit simplex, the squared norm of an average with weights $s_i$ supported on at most $k+1$ vertices is $(1+1/n)\sum_i s_i^2-1/n$, with minimum $A_{n,k}$. For $k=0$, sphere-vertex simplices containing $0$ attain the uniform radius $1$ without needing to be regular.

Take a closest $z\in S^{(k)}$ to $x$. If $z=x$ any containing $k$-face works. Otherwise its smallest face must have dimension $k$: if it had dimension less than $k$, then each segment $[z,v_i]$ would lie in $S^{(k)}$, forcing $(x-z)\cdot(v_i-z)\le0$ for all $i$. Averaging with the barycentric weights of $x$ would give $|x-z|^2\le0$. Thus $z$ is the orthogonal projection of $x$ onto the affine hull of the $k$-face containing it in relative interior.

For general $X\subset B^d$, choose an affinely independent Carathéodory representation of $x$ with at most $d+1$ points. If it has at least $r=k+1$ points, apply the simplex bound and $A_{n,k}\le A_{d,k}$ (the single-point case is immediate). Otherwise enlarge the representation to $r$ distinct points of $X$, whose convex hull already contains $x$. This proves the exact original cylinder bound for all $X$ in its scope.

# Related Work

The endpoints $r=1,d$ and regular-simplex lower bound are due to Bárány and Füredi (Bárány and Füredi 1988, 655). Tinarrage (Tinarrage 2026, sec. 4.5, Corollary 2) proves the radius up to $r=\lfloor(d+1)/2\rfloor$ via equal-weight approximation; the same numerical estimate and projection argument extend to the adjacent odd-parity size. His projection argument uses the direction-of-improvement observation above. Our induction covers the remaining sizes and pointwise radial factor, not his stronger equal-weight claim or the separate ellipsoidal question. No full predecessor was located.

# AI Usage

OpenAI Dot derived the facet estimate and induction, checked the sources, and wrote the note.

# AI Reviewers

A separate OpenAI reviewer checked the projection comparison, induction, rigidity and original cylinder statement.





Bárány, Imre, and Zoltán Füredi. 1988. “Approximation of the Sphere by Polytopes Having Few Vertices.” *Proceedings of the American Mathematical Society* 102 (3): 651–59. <https://doi.org/10.1090/S0002-9939-1988-0928998-8>.





Bezdek, Károly, and Zsolt Lángi. 2019. *Volumetric Discrete Geometry*. CRC Press. <https://doi.org/10.1201/9780429274572>.





Tinarrage, Raphaël. 2026. “Sharp Approximate Carathéodory Theorem and Application to Iterated Delaunay Refinement.” [arXiv:2606.25854](https://arxiv.org/abs/2606.25854).




