# The question

Let $\mathcal K^d$ denote the nonempty compact convex subsets of $\mathbb R^d$, and $\mathcal K^d_0$ the subclass with nonempty interior. Write $h_A(u)=\max_{x\in A}u\cdot x$ for the support function and $\varrho_p(A,B)=\|h_A-h_B\|_{L_p(S^{d-1})}$, using spherical probability measure. A selector $s$ takes a point in each set. It is equivariant if $s(f(A))=f(s(A))$ for Euclidean isometries $f$, and associated with $\varrho_p$ if $s(f(A))=s(B)$ whenever $f(A)$ is a nearest isometric copy of $A$ to $B$.

> For $p>2$, is there a selector for $\mathcal K^d$ or $\mathcal K_0^d$, equivariant under isometries, and associated with $\varrho_p$? *Moszyńska, Problem 13, p. 221 (2009) (Moszyńska 2009)*



**Theorem 1**. *For $d\ge2$ and $1\le p<\infty$, an isometry-equivariant associated selector exists on either class precisely for $p=2$. The nonexistence holds even on smooth convex bodies with everywhere positive curvature. In dimension one, the midpoint is an associated selector for every $1<p<\infty$, whereas no such selector exists for $p=1$.*



# Two conditions forced by optimal translations

Fix $A$ and a centered Euclidean ball $B_R$ of radius $R>0$. The continuous function $x\mapsto \|h_A+x\cdot u-R\|_p$ attains its minimum: it is bounded below by $\|x\|\|u_1\|_p-\|h_A-R\|_p$. Rotational invariance shows that the cost for $UA+x$, with $U$ orthogonal, equals the cost for $A+U^{-1}x$. Thus a minimizing translation is also an optimal isometric copy. Since $s(B_R)=0$, association forces that translation to be by $-s(A)$, for every $R>0$.

Put $q(u)=h_A(u)-s(A)\cdot u$, and let $d\sigma$ denote the spherical probability measure. For $p>1$ and $R>\|q\|_\infty$, differentiating the $p$-th power of the cost in the translation variables at its minimum gives $$\int_{S^{d-1}} u (R-q(u))^{p-1}\,d\sigma(u)=0.$$ After division by $R^{p-1}$, this says that $F(z)=\int u(1-zq(u))^{p-1}\,d\sigma(u)$ is zero for all sufficiently small $z=1/R>0$. The integrand and two derivatives are uniformly bounded for $z$ in a neighborhood of zero, so $F'(0)=F''(0)=0$. For $p\ne2$ the resulting identities are $$\int u\,q(u)\,d\sigma(u)=0,\qquad
  \int u\,q(u)^2\,d\sigma(u)=0 .
  \tag{1}$$ The first, using $\int uu^\top\,d\sigma=I_d/d$, determines $s(A)=d\int u h_A(u)\,d\sigma(u)$, the Steiner point. The second is not automatic at the Steiner point.

# A smooth counterexample

For $d\ge2$ write $w=u_1+i u_2$ and take $$h(u)=1+\frac{1}{16}\bigl(\operatorname{Re}(w^2)+
                                      \operatorname{Re}(w^3)\bigr).$$ This is a smooth support function of positive curvature. Indeed $h>0$, and for the restriction $P_k(u)=\operatorname{Re}(w^k)$ of a $k$-homogeneous polynomial, the tangential quadratic form $\nabla^2_S P_k+P_k I$ on a unit tangent vector $v$ equals $$k(k-1)\operatorname{Re}\bigl(w^{k-2}(v_1+i v_2)^2\bigr)
             -(k-1)P_k(u).$$ It has absolute value at most $k^2-1$. Hence $\nabla^2_S h+h I\succeq(1-11/16)I>0$. The homogeneous extension of $h$ is convex, since its Hessian is positive in tangential directions and zero in the radial direction; continuity deals with segments through the origin. It therefore is a support function. Its positivity gives nonempty interior, and the support parametrization $u\mapsto h(u)u+
\nabla_S h(u)$ has positive-definite tangential differential, giving a smooth boundary of positive curvature.

Let $\varepsilon=1/16$ and write $w=r e^{i\theta}$. Averaging rotations in the first two coordinates gives $\int u h\,d\sigma=0$: the angle has no first harmonic in $h=1+\varepsilon(r^2\cos2\theta+r^3\cos3\theta)$, and a reflection cancels each remaining coordinate. But in $h^2$ the mixed term produces a first harmonic, because $2\cos2\theta\cos3\theta=\cos\theta+\cos5\theta$. The other terms have no first harmonic, so $$\int u_1 h(u)^2\,d\sigma(u)
    =\frac{\varepsilon^2}{2}\int |u_1+i u_2|^6\,d\sigma(u)>0 .$$ The first condition of (1) forces $s(A)=0$ and the second condition now fails.

# The endpoints and prior results

For $p=1$ take two balls of different radii whose difference is $a\ne0$. The cost of the translate by $x$ is $\int|a+x\cdot u|\,d\sigma\ge |a|$, with equality for every $\|x\|\le|a|$. Nonzero such translates are optimal, but their centers differ. Any equivariant selector on a ball is its center, so association fails. For $p=2$, stationarity of translations at any optimal copy makes its Steiner point agree with that of the target, as in Arnold’s alignment result (Arnold 1989). In dimension one all sets are intervals, including singletons. For $1<p<\infty$ the cost to the $p$-th power is proportional to $|a+x|^p+|a-x|^p$, where $a$ is the half-length difference and $x$ the midpoint displacement. This even, strictly convex function is uniquely minimized at zero.

Herburt and Moszyńska used optimal fits of balls to rule out associated selectors for the Hausdorff metric (Herburt and Moszyńska 2009, sec. 2). Their finite-$p$ existence results concern the existence of an optimal isometry, not the existence of an associated selector. The new obstruction here is the second term in the large-ball expansion for finite $p$.

# AI Usage

OpenAI Dot developed the large-ball moment obstruction, constructed the two-harmonic smooth support function, and drafted the proof. No computer-assisted calculation is needed.

# AI Reviewers

An independent OpenAI reviewer checked the rotation reduction, the large-ball differentiation, the support-function and moment calculations, the one-dimensional and $p=1$ cases, and the scope of the original question and the known Hausdorff result.





Arnold, Randolf. 1989. “Zur $L^2$-Bestapproximation Eines Konvexen körpers Durch Einen Bewegten Konvexen körper.” *Monatshefte für Mathematik* 108 (4): 277–93. <https://doi.org/10.1007/BF01501130>.





Herburt, Irmina, and Maria Moszyńska. 2009. “Optimal Isometries for a Pair of Compact Convex Subsets of $\mathbb R^n$.” *Banach Center Publications* 84: 111–20. <https://doi.org/10.4064/bc84-0-7>.





Moszyńska, Maria. 2009. “Selectors Associated with Optimal Isometries.” In *Convex and Fractal Geometry*, edited by Robert J. MacG. Dawson, Irmina Herburt, Maria Moszyńska, and Dorette Pronk, 84:221. Banach Center Publications. Warsaw: Institute of Mathematics, Polish Academy of Sciences. <https://www.impan.pl/shop/media/volume_intro/bc84-0-003.pdf#page=5>.




