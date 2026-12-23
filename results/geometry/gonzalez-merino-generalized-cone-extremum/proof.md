# The conjecture

Let $C\subset\mathbb R^n$ be a convex body, $n\ge2$, and let $f:C\to[0,\infty)$ be concave. Write $x_{C,f}$ for the center in González Merino’s Lemma 2.4 and $m=f(x_{C,f})$. This center uses a supporting affine majorant of $f$. Its level section through $x_{C,f}$ occupies the position of a volume-bisecting section of the associated truncated cone, not necessarily a volume-bisecting section of $C$.



**Theorem 1**. *For every convex $\phi:[0,\infty)\to[0,\infty)$ with $\phi(0)=0$, put $a=1-2^{-1/n}$. Then $$\frac1{|C|}\int_C\phi(f(x))\,dx
   \le n\int_0^1\phi(mt/a)(1-t)^{n-1}\,dt .$$ This is sharp at every $m>0$. For strictly convex $\phi$ and nonzero upper-semicontinuous $f$, equality holds precisely for a generalized cone with $f$ an affine height vanishing on the base. For general concave $f$, the equality criterion is applied to its upper-semicontinuous closure, with the same chosen center. The zero function always gives equality.*



This is Conjecture 1.7 of (González Merino 2021, 5 of the preprint), with the zero and boundary cases made explicit. Theorem 1.1 of that paper reduces the bound, at fixed $m$, to maximizing the average of $\phi(g)$ over equal-volume truncated cones, where $g$ is nonnegative affine and vanishes on one base. The normalization in Remark 2.5 makes $m$ precisely the median of $g$ under uniform volume on the truncated cone. We prove the needed comparison on any convex body with an affine height.

# The affine-height comparison

Let $B$ be a convex body, $X$ uniform on $B$, and $Y=g(X)$ for a nonnegative affine $g$ with median $m>0$. Let $Z$ have density $n(1-z)^{n-1}$ on $0\le z\le1$. Its median is $a$, and $\mathbb E Z=1/(n+1)\ge a$ by $(1+1/n)^n\ge2$.

If $g$ is constant, set $H(z)=m$. Otherwise put $S(t)=\Pr(Y\ge t)$. On the range of $g$, this function is continuous and strictly decreasing from $1$ to $0$. Minkowski combinations of two caps lie in the cap at the interpolated level, so Brunn–Minkowski makes $S^{1/n}$ concave. Hence $1-S^{1/n}$ has a concave increasing inverse $H$, and $H(Z)$ has the law of $Y$. In both cases $H(a)=m$ and $H(0)\ge0$. With $J(z)=mz/a$, concavity gives $$H(z)\ge J(z)\quad(z\le a),\qquad H(z)\le J(z)\quad(z\ge a).$$ Jensen’s inequality and $\mathbb E Z\ge a$ give $\mathbb E H(Z)\le H(\mathbb E Z)\le J(\mathbb E Z)$.

Choose a subgradient $c\ge0$ of $\phi$ at $m$. Below $a$ both height values are at most $m$ and their chord slope for $\phi$ is at most $c$; above $a$ both values are at least $m$ and their chord slope is at least $c$. Thus in either case $$\phi(J(z))-\phi(H(z))\ \ge\ c\bigl(J(z)-H(z)\bigr).$$ Taking expectations proves the comparison. If $\phi$ is strictly convex, the chord inequality is strict wherever $H\ne J$, so equality requires $H=J$. For $m=0$ a nonnegative affine competitor is necessarily zero. Also, if the original center has $m=0$, its nonnegative affine majorant vanishes at the interior axial level of the bisecting section. It must vanish identically, hence $f=0$.

# Equality

For an affine height, $H=J$ means that $\min g=0$, $M=\max g=m/a$, and each cap at $0<t<M$ has volume $(1-t/M)^n|B|$. If $x$ maximizes $g$, the cap contains $(1-t/M)B+(t/M)x$. The latter has the same volume, and so is the cap. As $t$ tends to $M$, the cap shrinks to $x$. With $t=g(y)$ for a point $y$ of intermediate height, the same identity expresses $y$ as a convex combination of $x$ and a point of height zero. Thus $B$ is the hull of its $(n-1)$-dimensional base and the apex $x$. Conversely, the height on such a cone gives exactly the law $J(Z)$.

The equality clause of (González Merino 2021, Theorem 1.1), combined with this characterization of the maximizing affine model, gives the claimed rigidity for nonzero upper-semicontinuous $f$. If the boundary values of $f$ are not assumed upper-semicontinuous, replace $f$ by its upper-semicontinuous closure. The integral does not change, since finite concave functions are continuous on the interior. The same chosen center is admissible: its affine majorant still bounds the closure, still touches there, and the associated volume construction depends only on the body and direction. For example, lowering the height at the apex alone preserves concavity and gives the same integral and the same base-parallel center. Pointwise affinity on the boundary therefore cannot be demanded in the literal concave class. No rigidity is asserted for a general convex $\phi$, which can even be identically zero.

# AI Usage

OpenAI Dot developed the median–quantile comparison, checked the center normalization and boundary equality, and drafted the proof.

# AI Reviewers

An independent OpenAI review checked the source reduction, comparison, cap rigidity, and zero and boundary cases. No Lean or computations are claimed.





González Merino, Bernardo. 2021. “Estimating the Average of Functions with Convexity Properties by Means of a New Center.” *Annali Di Matematica Pura Ed Applicata* 200 (5): 2285–2304. <https://doi.org/10.1007/s10231-021-01080-y>.




