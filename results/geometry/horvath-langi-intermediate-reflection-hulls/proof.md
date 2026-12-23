# The conjecture

For a convex body $K\subset\mathbb R^d$, write $V$ for its $d$-dimensional volume. Let $c_i(K)$ be the maximum of $V(\operatorname{conv}(K\cup RK))/V(K)$ over reflections $R$ in affine $i$-flats for which $K\cap RK\ne\varnothing$. Reflection fixes the flat pointwise and acts by minus identity in its normal directions. Define $c_{\mathrm{tr}}(K)$ by replacing reflections with translations, and let $\kappa_j$ be the volume of the unit $j$-ball.

Horváth and Lángi posed the lower bound $c_i(K)\ge 1+2\kappa_{d-1}/\kappa_d$ for $1<i<d-1$ and asked whether equality is possible only for Euclidean balls (Horváth and Lángi 2014, sec. 4, Conjecture 1). Horváth’s survey restates both questions for $0<i<d-1$ (Horváth 2018, Conjecture 3.1). The earlier paper establishes the same lower constant for translations, point reflections, and hyperplane reflections; the minimizers for point reflections and translations are ellipsoids, while those for hyperplane reflections are balls.



**Theorem 1**. *For every $d\ge2$, $1\le i\le d-1$, and convex body $K$, $$c_i(K)\ \ge\
 1+\max_{u\in S^{d-1}}
 \frac{w_K(u)\,V_{d-1}(K|u^\perp)}{V(K)}
 \ \ge\ c_{\mathrm{tr}}(K)\ \ge\
 1+\frac{2\kappa_{d-1}}{\kappa_d}.$$ Here $w_K(u)$ is the distance between the supporting hyperplanes normal to $u$ and $K|u^\perp$ denotes orthogonal projection. The lower constant for $c_i$ is attained exactly by Euclidean balls.*



# Proof

Fix a unit vector $u$, put $w=w_K(u)$, and use coordinates $(x,t)\in u^\perp\times\mathbb R$ with supporting planes $t=\pm w/2$. Choose support points $(p_\pm,\pm w/2)\in K$. As $i\ge1$, there is an affine $i$-flat $A\subset u^\perp$ containing both $p_+$ and $p_-$. Let $S$ be reflection in $A$ within $u^\perp$. The two reflections in $A\times\{\pm w/2\}$ are $$R_\pm(x,t)=(Sx,-t\pm w).$$ Each gives a touching pair: it preserves the chosen support point and sends the body to the opposite side of that support plane.

Put $D=K|u^\perp$. Over $x\in D$ write the fiber of $K$ as $[m(x)-s(x),m(x)+s(x)]$. For $-1\le\lambda\le1$, form $K_\lambda$ by replacing the fiber center by $\lambda m(x)$, leaving its half-length $s(x)$ unchanged. These sets are compact and convex: writing $a=m-s,b=m+s$, the new lower endpoint is $\big((1+\lambda)a-(1-\lambda)b\big)/2$, convex and lower semicontinuous, and the upper endpoint is $\big((1+\lambda)b-(1-\lambda)a\big)/2$, concave and upper semicontinuous. Their volumes equal $V(K)$. In particular $K_0$ is symmetric in the last coordinate.

Set $H_\pm(\lambda)=\operatorname{conv}(K_\lambda\cup R_\pm K_\lambda)$. The volume of $H_+(\lambda)$ is convex in $\lambda$. Indeed, index each constituent point by its original fiber and its displacement from the center of that fiber. The horizontal positions of all indexed points are fixed while each height is affine in $\lambda$. Over a fixed projected point in $\operatorname{conv}(D\cup SD)$, the admissible convex combinations are independent of $\lambda$. The upper endpoint is a supremum of affine heights and the lower endpoint an infimum. The fiber length is thus convex, and integration gives the claim. Vertical reflection sends $H_+(-1)$ to $H_-(1)$, so $$\frac{V(H_+(1))+V(H_-(1))}{2}\ \ge\ V(H_+(0)).$$

The part of $H_+(0)$ below height zero contains the lower half of $K_0$, and the part above height $w$ contains the upper half of $R_+K_0$. These contribute $V(K)$ in total. For $0\le r\le1$, the section of $H_+(0)$ at height $rw$ contains $(1-r)D+rSD$, since the two middle sections of the constituent copies at heights $0,w$ are $D,SD$. By Brunn–Minkowski this section has $(d-1)$-volume at least $V_{d-1}(D)$. Consequently at least one of the two allowed touching reflections gives hull volume at least $V(K)+wV_{d-1}(D)$.

If $d_K(u)$ is the longest chord of $K$ parallel to $u$, the biggest allowed translation in direction $u$ has length $d_K(u)$. Its hull is the Minkowski sum $K+[0,d_K(u)u]$, whose volume is $V(K)+d_K(u)V_{d-1}(D)$. Since $d_K(u)\le w_K(u)$, maximizing gives the comparison with $c_{\mathrm{tr}}(K)$. The last inequality of the theorem is Horváth and Lángi’s translation bound (Horváth and Lángi 2014, Theorem 1).

If $c_i(K)$ equals the lower constant, equality in that translation theorem makes $K$ an ellipsoid. After centering, write it as $\{x:x^{\mathsf T}Qx\le1\}$ with $Q$ positive definite. Its chord length and width are $$d_K(u)=2(u^{\mathsf T}Qu)^{-1/2},
 \qquad
 w_K(u)=2(u^{\mathsf T}Q^{-1}u)^{1/2}.$$ Their ratio exceeds one by Cauchy–Schwarz whenever $u$ is not an eigenvector of $Q$. Moreover $V_{d-1}(K|u^\perp)=\kappa_{d-1}(\det Q)^{-1/2}
(u^{\mathsf T}Qu)^{1/2}$: the determinant of the compression of $Q^{-1}$ to $u^\perp$ is the cofactor $(\det Q)^{-1}u^{\mathsf T}Qu$. Thus the chord product is constant and equals $2\kappa_{d-1}V(K)/\kappa_d$. For a nonspherical ellipsoid, a non-eigenvector makes the width product strictly larger, a contradiction. Conversely, for a ball of radius $r$, the allowed center separation is at most $2r$, attained by a reflecting flat in a tangent hyperplane through the contact point. Its hull is the Minkowski sum of a ball and the center segment, giving exactly the asserted constant.

# Related work and scope

The earlier hyperplane-reflection argument uses an exact sum for the two opposite supporting hyperplanes (Horváth and Lángi 2014, Theorem 4). For smaller positive-dimensional flats, the proof above aligns their horizontal reflections and bounds the average by moving vertical fiber centers to zero. This uses the classical shadow-system principle (Rogers and Shephard 1958); the slice argument above includes the needed convexity proof. The result uses touching pairs to attain the lower bound. It makes no claim that balls are the only minimizers for reflection in a point, nor does it address the translative constant-volume conjecture.

# AI Usage

OpenAI Dot developed the aligned reflections, fiber-center interpolation, cylinder bound, and equality argument.

# AI Reviewers

An independent OpenAI review checked the exact primary statement, the aligned flats, the fiber convexity calculation, the central section estimate, and the equality argument. No numerical or formal verification is used.





Horváth, Ákos G. 2018. “Volume of Convex Hull of Two Bodies and Related Problems.” In *Discrete Geometry and Symmetry*. Vol. 234. Springer Proceedings in Mathematics & Statistics. Springer. <https://doi.org/10.1007/978-3-319-78434-2_11>.





Horváth, Ákos G., and Zsolt Lángi. 2014. “On the Volume of the Convex Hull of Two Convex Bodies.” *Monatshefte für Mathematik* 174 (2): 219–29. <https://doi.org/10.1007/s00605-013-0526-x>.





Rogers, C. A., and G. C. Shephard. 1958. “Some Extremal Problems for Convex Bodies.” *Mathematika* 5 (2): 93–102. <https://doi.org/10.1112/S0025579300001418>.




