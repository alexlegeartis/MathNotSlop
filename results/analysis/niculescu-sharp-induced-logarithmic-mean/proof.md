# The induced mean

Niculescu (Niculescu 2012), [Problem 1, p. 665](https://www.math.ucv.ro/~niculescu/articles/2012/Niculescu_NATMA2012.pdf#page=4), asks for an induced logarithmic mean in the full Choquet setting of his Theorem 1, generalizing the interval logarithmic chord bound of Gill and coauthors. Problem 3 (p. 667) asks for a higher-dimensional analogue of his Theorem 2, including the converse. We use the classical convex roof adapted to logarithmic boundary data.

Let $K$ be a metrizable compact convex subset of a locally convex Hausdorff space, $C=\overline{\operatorname{Ext}K}$, and $f:K\to(0,\infty)$ continuous and log-convex. Put $h=\log f|_C$ and $$H(x)=\min\left\{\int_C h\,d\nu:
       \nu\in\mathcal P(C),\ b_\nu=x\right\},\qquad
 L_*(f;\mu)=\int_K e^{H(x)}d\mu(x),$$ where $b_\nu$ is the barycenter. The values on $C$ are determined by the original extreme-point values by continuity.



**Theorem 1**. *For every Borel probability $\mu$ on $K$ and every Choquet boundary measure $\lambda$ majorizing $\mu$ in convex order, $$\int_K f\,d\mu\le L_*(f;\mu)
          \le\int_{\operatorname{Ext}K} f\,d\lambda .$$ The mean is monotone, positively homogeneous and normalized on constants. It recovers the logarithmic chord mean on intervals and the analogous barycentric mean on simplices. Moreover it is the least universal upper bound for the arithmetic mean when the exact continuous extreme-point values are fixed.*



The probability measures on $C$ are compact in the weak topology; their continuous barycenter map has image $K$ by the Krein–Milman theorem. This proves existence of the minimum. The compact convex image of this measure space under $\nu\mapsto(b_\nu,\int h\,d\nu)$ shows that $H$ is lower semicontinuous and convex. By Jensen’s inequality $H\ge\log f$, and on $C$ equality holds, using the unit point mass.

For completeness the lower semicontinuous convex roof can be approximated by continuous convex functions with the same boundary data. Separation of a point strictly below its epigraph gives a continuous affine minorant of $H$ arbitrarily close at that point; the coefficient of the vertical coordinate in the strict separating functional is nonzero since the epigraph contains $(x,H(x))$. The open sets on which such minorants exceed any rational level cover the corresponding open subset $\{H>r\}$. Metrizability gives countable subcovers, so there is a sequence $a_j$ of affine minorants with supremum $H$. Put $$H_j(x)=\max\{\log f(x),a_1(x),\ldots,a_j(x)\}.$$ Each $H_j$ is continuous and convex, equals $h$ on $C$, and increases to $H$. Therefore $e^{H_j}$ is continuous and convex, and majorization gives $$\int e^{H_j}\,d\mu\le \int e^{H_j}\,d\lambda
                          =\int_{\operatorname{Ext}K}f\,d\lambda.$$ Monotone convergence proves the upper bound; the lower follows from $H\ge\log f$. Every continuous log-convex extension of the same data is bounded by $e^H$, by Jensen’s inequality. The approximants $e^{H_j}$ are such extensions and their arithmetic means tend to $L_*$, proving sharpness.

Monotonicity and normalization follow from the formula, and multiplying $f$ by a positive constant adds a constant to the roof of its logarithm. On an interval every point has unique endpoint barycentric weights, so the roof is the logarithmic chord, yielding the classical logarithmic mean for normalized Lebesgue measure. A simplex has analogous unique barycentric weights. On other convex sets different explicit chord measures can produce different upper bounds: this formula instead minimizes the logarithmic interpolation at each point. For example, on the unit disk with $f(x,y)=e^{y^2}$, the roof equals $y^2$ by Jensen and the horizontal chord, while the vertical chord interpolant of the logarithm equals $1-x^2$, strictly larger inside. We do not identify the intrinsic mean with every possible noncanonical chord choice.

# A higher-dimensional characterization

On a compact Euclidean convex body the same roof is defined for any continuous positive $f$, even if it is not log-convex. In that case it remains lower semicontinuous, but need not dominate $\log f$. For a ball $B$ and a fixed unit vector $v$, let $a_v(x),b_v(x)$ be the boundary endpoints of the line chord through $x$ parallel to $v$, and $t_v(x)$ its affine interpolation coordinate. Write $$J_v(B,f)=\int_B f(a_v(x))^{1-t_v(x)}f(b_v(x))^{t_v(x)}\,dx .$$ Degenerate boundary chords may be assigned their common endpoint value.



**Theorem 2**. *Let $f>0$ be continuous on an open convex set $\Omega\subset\mathbb R^d$. Then the following conditions are equivalent: $f$ is log-convex; its arithmetic mean is no greater than $L_*$ for every compact convex body in $\Omega$ with normalized Lebesgue measure; the same inequality holds for every compact ball in $\Omega$. For fixed $v$, the chord inequalities $\int_B f\le J_v(B,f)$ for all such balls are equivalent to convexity of $\log f$ along lines parallel to $v$.*



The forward implications have already been proved. By the definition of the roof on a ball, its value is no greater than the chord interpolation of $\log f$ in any direction: the chord endpoints are extreme and their barycentric combination is $x$. Thus the intrinsic ball inequality implies every directional chord inequality. It remains to prove their directional converse.

For a fixed ball the map $f\mapsto J_v(B,f)$ is concave on positive functions, because the weighted geometric mean of two positive values is concave. Take a nonnegative smooth mollifier of integral one supported in a small ball and average translations of $f$. On every sufficiently interior ball, the corresponding translates satisfy the chord inequality by hypothesis and translation covariance. Concavity then implies that the smooth positive mollification $f_\epsilon$ satisfies the same inequality there.

Write $g=\log f_\epsilon$. Fix an interior center $x_0$ and shrink balls of radius $R$ about it. Along each chord the difference between the endpoint affine interpolation of $g$ and $g(x)$ is $$\frac12\partial_{vv}g(x_0)
       |x-a_v(x)|\,|b_v(x)-x|+o(R^2),$$ uniformly over the ball, by the second-order Taylor expansion (linear and mixed terms along each chord cancel). Exponentiating gives the same leading term multiplied by $f_\epsilon(x_0)>0$, with uniform $o(R^2)$ remainder. The average product of distances is $c_dR^2$ for $c_d>0$, by scaling and positivity on the interior. The directional integral inequality forces $\partial_{vv}g(x_0)\ge0$. Passing to locally uniform limits of the mollifications proves log-convexity on lines parallel to $v$. All directions yield ordinary convexity of $\log f$. Conversely, directional convexity gives the chord inequality pointwise, completing the proof.

This resolves the higher-dimensional analogue in Problem 3 for normalized Lebesgue measure, with the forward bound for arbitrary probability measures already established above. In particular, the fixed-vertical disk converse in the source’s Theorem 3(ii) requires a qualification: functions independent of the vertical coordinate, for example $f(x,y)=e^{-x^2}$, give equality for that chord bound on every disk but are not log-convex in all directions. The intrinsic mean or all chord orientations avoids that obstruction. No converse for arbitrary measures supported on a proper subset is claimed.

# AI Usage

The OpenAI Dot research agent formulated the roof mean, sharpness and directional ball converse, and checked the original questions and partial results. OpenAI Dot prepared the manuscript.

# AI Reviewers

A separate coordinating OpenAI Dot review checked the Choquet and convex-roof reduction, boundary-preserving approximation, sharpness and ball converse by mollification, and verified the exact source problem statements. This is AI review, not human peer review or formal verification.





Niculescu, Constantin P. 2012. “The Hermite–Hadamard Inequality for Log-Convex Functions.” *Nonlinear Analysis* 75 (2): 662–69. <https://doi.org/10.1016/j.na.2011.08.066>.




