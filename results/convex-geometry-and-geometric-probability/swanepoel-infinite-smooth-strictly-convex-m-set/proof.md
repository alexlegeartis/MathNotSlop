> Conjecture 1 of (Swanepoel 2011), arXiv v1 p. 2: *There exists a strictly convex, smooth 4-dimensional Minkowski space admitting an infinite M-set.* The source defines an M-set on p. 1 by the conditions $\|x\|>1$ for every element and $\|(x+y)/2\|=1$ for distinct elements.
>
> [Original question](https://arxiv.org/pdf/1006.1049#page=2)

# The compact midpoint jet

Put $T=\{0\}\cup\{2^{-j}:j\geq1\}$, $X(t)=(t,t^2,t^3,t^4)$, and $$m(a,b)=\tfrac12(X(a)+X(b)).$$ Let $\widetilde E$ consist of all $m(a,b)$ with $a,b\in T$, $a<b$, together with $m(0,0)=0$. This countable set is compact: the only nonisolated parameter in $T$ is zero, so a sequence of distinct pairs cannot converge to a repeated positive parameter. Projection onto the first three coordinates is injective on $\widetilde E$, since the first two moments recover the unordered pair. Let $E$ be the resulting compact set in $\mathbb R^3$, and $f:E\to\mathbb R$ the continuous fourth-coordinate function.

For $b>0$ define $$\epsilon_b=\tfrac14\min_{t\in T\setminus\{b\}}|t-b|^2,\qquad
 P_{a,b}(t)=(t-a)^2((t-b)^2-\epsilon_b)
 =t^4+\sum_{j=1}^3 c_jt^j+c_0 .$$ This polynomial is negative at $b$, zero at $a$, and positive at every other element of $T$. Thus the average of its values at two distinct elements is uniquely minimized by $\{a,b\}$. That minimum is negative, whereas $P_{a,b}(0)\geq0$. For $(0,0)$ use $P_{0,0}=t^4$.

At the projected point $y$ corresponding to $(a,b)$ prescribe $G(y)=-(c_1,c_2,c_3)$. The preceding strict minimizing property says exactly that $$D(x,y):=f(x)-f(y)-G(y)\cdot(x-y)>0\qquad (x,y\in E,\ x\ne y).
 \tag{1}$$ The map $G$ is continuous. Positive limiting parameters are eventually fixed; if $a\to0$ and $b>0$ is fixed, the coefficients converge to those for $(0,b)$; if $b\to0$ then also $a,\epsilon_b\to0$ and the polynomial converges coefficientwise to $t^4$.

In addition, $P_{a,b}(b)$ is strictly smaller than its average at $a,b$. Hence the point $X(b)$ lies strictly below the supporting affine plane for this jet at $m(a,b)$. Choosing $a=b/2$ proves that any convex extension $F$ of the jet must satisfy $$F(b,b^2,b^3)>b^4 \quad (b\in T,\ b>0). \tag{2}$$

# A strictly convex interpolation

The derived set $A=E'$ consists of the projections of $m(0,b)$ for $b\in T$. Indeed, both positive parameters are isolated, and all the indicated limits arise. Each coordinate projection $A_i$ is compact countable.

For $x\ne y$ in $E$ let $$\eta(x,y)=\max_{1\le i\le3}\ \max_{s\in[\min(x_i,y_i),\max(x_i,y_i)]}
 \operatorname{dist}(s,A_i)>0.$$ At least one coordinate interval has positive length, and no such interval lies in a countable set. Define, with the empty infimum $+\infty$, $$\gamma(r)=\min\left(1,\inf_{\substack{x,y\in E,\ x\ne y\\ \eta(x,y)\ge r}}
 \frac{D(x,y)}{|x-y|^2}\right).$$ For every $r>0$ this is positive. Otherwise compactness provides pairs with quotient tending to zero. Distinct limits contradict (1); equal limits must lie in $A$, since an isolated point cannot be a common limit of distinct pairs. Continuity of $\eta$ would then give $\eta\to0$, a contradiction. Also $\gamma$ is nondecreasing and equals one for sufficiently large $r$.

Choose continuous $\theta(0)=0$ and $0<\theta(r)\le\gamma(r)$ for $r>0$, bounded below away from zero for all sufficiently large $r$. For example, take $$\theta(r)=\frac{r}{1+r}\int_{1/2}^1\gamma(rs/2)\,ds.$$ Continuity for $r>0$ follows on rewriting the integral as $(2/r)\int_{r/4}^{r/2}\gamma(v)\,dv$; boundedness gives continuity at zero. Define $$\phi_i''(s)=\theta(\operatorname{dist}(s,A_i)),\quad
 \phi_i(0)=\phi_i'(0)=0,\qquad
 \phi(x)=\sum_{i=1}^3\phi_i(x_i).$$ Each $\phi_i$ is $C^2$ and strictly convex, since its second derivative is positive on the complement of the compact countable $A_i$ and therefore has positive integral on every interval. Each has a quadratic lower bound $c_i s^2-C_i$ with $c_i>0$, by the lower bound on $\theta$ for large arguments.

On the segment from $y$ to $x$ in $E$ every diagonal Hessian entry of $\phi$ is at most $\gamma(\eta(x,y))$. Hence $$0\le \phi(x)-\phi(y)-\nabla\phi(y)\cdot(x-y)
 \le \frac{\gamma(\eta(x,y))}{2}|x-y|^2\le\frac{D(x,y)}2.$$ The continuous jet $(f-\phi,G-\nabla\phi)$ thus retains strict affine gaps at distinct points of $E$. Azagra and Mudarra's compact-set convex $C^1$ Whitney theorem (Azagra and Mudarra 2017, Theorem 1.10) provides a convex $C^1$ extension $F_0$ of this modified jet: nonnegative affine gaps and the implication from zero gap to equal gradients are its exact two conditions, both verified here. Set $F=F_0+\phi$. This is $C^1$, strictly convex, and coercive, indeed $\phi$ grows quadratically while $F_0$ is bounded below by an affine function. It extends the original jet, and obeys (2).

# A symmetric norm ball

Choose a smooth even probability density supported on $[-1,1]$ and positive on $(-1,1)$. Its convolution $\psi$ with $|\cdot|$ is smooth, even, convex, at least $|s|$, equal to $|s|$ for $|s|\ge1$, and strictly increasing as a function of $|s|$. It has $|\psi'|\le1$ and $\psi''>0$ on $(-1,1)$. The smooth maximum $$M(v,w)=\tfrac12(v+w+\psi(v-w))$$ is convex, symmetric, coordinatewise nondecreasing, at least $\max(v,w)$, equal to it for $|v-w|\ge1$, and satisfies $M(v+t,w+t)=M(v,w)+t$.

Choose a real $L$ so large that $F(p)+F(-p)-2L<-2$ for all $p\in E$ and $F(0)-L+\psi(0)/2<0$. Put $$J(x,z)=M(F(x)-L-z,F(-x)-L+z),\qquad
 K=\{(x,z):J(x,z)\le0\}.$$ It follows from monotone convex composition that $J$ is convex and $C^1$. It is invariant under $(x,z)\mapsto(-x,-z)$ and $J(0,0)<0$. Since $M\ge\max$, membership in $K$ implies $F(x)+F(-x)\le2L$, bounding $x$, and both branch inequalities then bound $z$. Hence $K$ is a centrally symmetric compact convex body with the origin in its interior.

For $p\in E$ the point $(p,F(p)-L)$ has first branch zero and second less than $-2$, so $J=0$. On the other hand, at $X(b)-Le_4$ with $b>0$, the first branch is strictly positive by (2).

We check strict convexity. If two distinct boundary points have different $x$-coordinates, both branch values at their midpoint are strictly smaller than the corresponding averages, by strict convexity of $F$. Monotonicity and translation equivariance of $M$, followed by its convexity, give a strictly negative midpoint value. If the $x$-coordinates coincide, the branch sum is fixed. Two distinct $z$-coordinates with zero endpoint values must give opposite nonzero arguments of $\psi$, by its strict increase in $|s|$. At their midpoint the argument is zero, strictly lowering $J$. Thus no boundary segment exists. A point with $J=0$ cannot have vanishing gradient, since it would be a global minimum of the differentiable convex $J$, contradicting $J(0,0)<0$. The implicit function theorem now makes $\partial K$ a regular $C^1$ hypersurface. Radial lines are transverse to it, since the origin is interior and the outward supporting normal has positive dot product with its boundary point. The gauge of $K$ is therefore a $C^1$ norm off zero, and it is strictly convex.

Finally $$S=\{X(2^{-j})-Le_4:j\ge1\}$$ is infinite, outside $K$, and every midpoint of distinct elements is one of the designated points of $\partial K$. This proves Conjecture 1.

# Related Work

Swanepoel's finite theorem used a moment curve and finitely many exposed points (Swanepoel 2011). We extend it to infinitely many compatible points in one fixed strictly convex body, using the established convex extension theorem (Azagra and Mudarra 2017). The countable accumulation correction and symmetric closure supply the new argument. Smoothness means $C^1$ off zero, not positive curvature or $C^2$.

A separate same-day proof was posted by [Claude and Cinna Davis](https://itsdavis.com/solved-conjectures/results/infinite-midpoint-sets/proof/) on 27 December 2026, after the public version of the present note. Their construction uses rapidly decreasing multiples of points on the cubic moment curve, provides uniform positive quadratic separation for a compact symmetric jet, and applies the convex Whitney extension theorem before restoring a quadratic term. Our proof instead uses a quartic moment-curve graph, a separable strict-convexity correction near the accumulation set, and a symmetric smooth maximum. They also establish existence in every dimension $d\ge4$ and finiteness of M-sets when the unit sphere is $C^2$ with positive definite second fundamental form. We make no broader firstness claim. The 1997 thesis and final publisher PDF were inaccessible, so the cited posing is the 2010 preprint. Conjecture 2 and the $\ell_1$ bound are not addressed.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the proof, checked the original question and prior work, and drafted the note. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot reviewer checked the midpoint jet, accumulation correction, convex Whitney conditions, symmetric smooth maximum, strict convexity, and the regular norm boundary.

## References

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-azagramudarra2017 .csl-entry}
Azagra, Daniel, and Carlos Mudarra. 2017. "Whitney Extension Theorems for Convex Functions of the Classes $C^1$ and $C^{1,\omega}$." *Proceedings of the London Mathematical Society* 114 (1): 133--58. <https://doi.org/10.1112/plms.12006>.
:::

::: {#ref-swanepoel2011 .csl-entry}
Swanepoel, Konrad J. 2011. "Midpoint Sets Contained in the Unit Sphere of a Normed Space." *Studia Scientiarum Mathematicarum Hungarica* 48 (2): 180--92. <https://doi.org/10.1556/SScMath.48.2011.2.1165>.
:::
::: {#ref-claudedavis2026midpoints .csl-entry}
Claude and Cinna Davis. 2026. [Smooth strictly convex spaces with infinite midpoint sets on the unit sphere](https://github.com/1337isnot1337/solved-conjectures/blob/ce9fba6dbb45e4e8008296b27594f6a80200f6af/results/infinite-midpoint-sets/PROOF.md). 27 December 2026.
:::
:::
