# The question

Let $U$ be compact and convex, with the origin outside $U$. For $k=2,3,\ldots$, let $u(k)$ be the unique minimizer on $U$ of $(\sum_i x_i^k)^{1/k}$, as in Melzak’s formulation.

> Is it true that for every $j$, $1\le j\le n$, the $j$-th coordinates of the points $u(2),u(3),\ldots$ form a monotone sequence? *Melzak, Problem 16, p. 568 (1965) (Melzak 1965)*

The printed expression has no absolute values. All our examples lie in the strictly positive orthant, where it is exactly the norm and the minimizing point is unique. Thus the counterexamples apply both to the printed question and to the usual norm interpretation.

# A rational counterexample and the planar threshold

Take the segment $$U=\{(1,2,4)+t(18,-9,1): |t|\le1/100\}.$$ It lies in the positive octant. The derivative at $t=0$ of the $p$-th power of the norm, divided by $p$, is $$18-9\cdot 2^{p-1}+4^{p-1}=(2^{p-1}-3)(2^{p-1}-6).$$ Its signs at $p=2,3,4$ are $+,-,+$. Strict convexity on the segment puts the respective minimizers strictly to the left, right, and left of zero. The first coordinate rises and then falls.

In one positive coordinate the minimizer is independent of $p$. In the positive quadrant write the minimizer as $(x_p,y_p)$. Distinct minimizers cannot dominate one another coordinatewise, since the objective increases strictly in each coordinate. If $p<q$ and $x_q>x_p$, then $y_q<y_p$. Applying first-order optimality at each minimizer in the direction of the other gives $$\left(\frac{x_p}{y_p}\right)^{p-1}
 \ \ge\ \frac{y_p-y_q}{x_q-x_p}\
 \ge\ \left(\frac{x_q}{y_q}\right)^{q-1}.$$ The ratio at $q$ is strictly larger than that at $p$; the inequality forces both ratios to be less than one. Interchanging the coordinates shows that $x_q<x_p$ requires both ratios to exceed one. Consequently the ratios cannot cross one; if some ratio equals one, all minimizers coincide. In the remaining cases the direction of motion of each coordinate is fixed. This proves monotonicity in the positive quadrant, for all real $p>1$.

# Infinite oscillations with a smooth boundary



**Theorem 1**. *For any sequence of signs $(\sigma_p)_{p\ge2}$, indexed by the integers, there is a compact convex body $U\subset(0,\infty)^3$ with smooth boundary and everywhere positive curvature such that $\operatorname{sgn}(u_1(p)-1/2)=\sigma_p$ for every sufficiently large integer $p$.*



#### A disk that separates the exponents.

In the last two coordinates take the disk $D$ of radius $r=3/2$ centered at $c=(3,4)$. The unique minimizer of $\max(y_1,y_2)$ is $y_*=(b,b)$, where $b=7/2-\sqrt{14}/4<3$: among points with $y_i\le b$, $(b,b)$ is uniquely closest to $c$, at distance $r$. Write $y_p$ for the minimizer on $D$ of $y_1^p+y_2^p$, and set $v_p=(y_{p,1}^{p-1},y_{p,2}^{p-1})$ and $L_p=\|v_p\|$. The normal condition is $$2(y_p-c)=-2r\,v_p/L_p .
 \tag{1}$$ Uniform convergence of the norms gives $y_p\to y_*$. For $y$ near $y_*$ on the circle, put $$Q(y)=\frac{3-y_1}{4-y_2},\qquad s=\log(y_2/y_1).$$ Here $0<Q<1$. The derivative of $s$ on the tangent $(4-y_2,y_1-3)$ is negative, so $s$ is a local coordinate vanishing at $y_*$. At the actual minimizers (1) gives $(y_{p,1}/y_{p,2})^{p-1}=Q(y_p)$. Hence the $y_p$ for large $p$ lie on the arc $s>0$, are distinct, and satisfy $p-1=-\log Q(y_p)/s_p$.

#### Prescribing a small component of the normal.

Let $a=1/2$ and use the scaled first coordinate $x=a(1+t)$. On the small arc $s>0$, prescribe the function $$G(y(s))=-\frac{2ra}{\sqrt{1+Q(y(s))^2}}\,
   \exp\!\left(-\frac{\log Q(y(s))\,\log(a/y_2(s))}{s}\right).
 \tag{2}$$ The product of the two logarithms is smooth and strictly positive near zero. Thus the expression extends by zero for $s\le0$ as a smooth function whose derivatives all vanish at zero. Extend it in a small tubular chart, constant in the normal coordinate near the circle, and multiply by smooth cutoffs in the two chart coordinates. The cutoff in $s$ equals one near zero. By taking its support small, the $C^2$ norm of the extended $G$ is arbitrarily small: the exponential in (2) and its derivatives vanish faster than any power of $s$, which dominates the cutoff derivatives. At all sufficiently large integer $p$, (1)–(2) give $G(y_p)=-2ra^p/L_p$.

#### The smooth convex body.

The distinct $y_p$ have only the separate limit $y_*$. Choose disjoint smooth bumps $\psi_p$, equal to one near $y_p$ and supported in small balls avoiding $y_*$ and $c$. Choose nonzero $b_p$ of sign $\sigma_p$, and set $$d_p=-\frac{2ra^p}{L_p}\big((1+b_p)^{p-1}-1\big),\qquad
 \eta=\sum_p b_p\psi_p,\qquad J=\sum_p d_p\psi_p.$$ Only the chosen sufficiently large integers are used. Since $d_p\to0$ as $b_p\to0$ for each fixed $p$, choose the magnitudes so small that the two bump terms have all derivatives through order $p$ bounded by $\gamma 2^{-p}$, with $\gamma>0$ as small as needed. The series are smooth, by uniform convergence in each derivative order, and small in $C^2$.

Let $\zeta,\beta$ be fixed smooth compactly supported functions of one variable with $\zeta(t)=t$ and $\beta(t)=1$ near zero. Take each $b_p$ within this neighborhood. Define $$T=t-\beta(t)\eta(y),\qquad
 \Phi(t,y)=100 T^2+\|y-c\|^2-r^2+\zeta(T)(G(y)+J(y)).$$ This is an arbitrarily small global $C^2$ perturbation of $100t^2+\|y-c\|^2-r^2$: the change in $100t^2$ is supported where $t$ belongs to the fixed compact support of $\beta$. Choose the perturbation with positive Hessian everywhere and absolute value less than $1/10$. The sublevel $\{\Phi\le0\}$ is compact, has interior since $\Phi(0,c)=-r^2$, and lies in $|t|<1/5$ with both $y_i>0$. Its boundary is a regular level since every critical point of the convex function is a global minimum. Its curvature is positive by the positive tangential Hessian. The image under $x=a(1+t)$ still has positive curvature and lies in the positive octant.

At $(b_p,y_p)$ we have $T=\Phi=0$ and $\nabla T=(1,0,0)$, since the active bump is constant nearby. The outward normal is proportional to $$\nabla\Phi(b_p,y_p)=\bigl(G(y_p)+d_p,\,2(y_p-c)\bigr)
   =-\frac{2r}{L_p}\bigl(a^p(1+b_p)^{p-1},\,v_p\bigr).$$ This is a negative multiple of the gradient of $a^p(1+t)^p+y_1^p+y_2^p$ at that point. The supporting hyperplane of the feasible convex sublevel therefore gives global first-order optimality; strict convexity gives uniqueness. The minimizing first coordinate is $a(1+b_p)$, on the prescribed side of $a$. Alternating signs gives infinitely many reversals on this one smooth body.

# AI Usage

OpenAI Dot developed the rational segment witness, proved the positive-quadrant monotonicity criterion, and constructed the smooth convex level set with prescribed normal directions. No computer-assisted calculation is needed.

# AI Reviewers

An independent OpenAI reviewer checked the original formulation, the rational and planar arguments, and the smooth construction, including flatness, the global Hessian bound by small perturbation, and first-order optimality at all selected exponents.





Melzak, Z. A. 1965. “Problems Connected with Convexity.” *Canadian Mathematical Bulletin* 8 (5): 565–73. <https://doi.org/10.4153/CMB-1965-040-x>.




