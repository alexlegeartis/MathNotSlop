# Question

For Brownian motion $B$ in $\mathbb R^d$, write $L^d=\{(s,t)\in[0,\infty)^2:B_s=B_t\}$, $\Delta=\{(s,s):s\ge0\}$ and $P_\theta(s,t)=s\cos\theta+t\sin\theta$. Evans, Pitman and Tang (Evans, Pitman, and Tang 2017, Conj. 4.3 and Open Problem 4.4) distinguished a fixed direction from the following simultaneous question:

> *Do we have almost surely for all $\theta\in[-\pi/2,\pi/2)$ that $\dim_H P_\theta(L^d\setminus\Delta)=2-d/2$ for $d=2,3$?*

The original also asks about exceptional directions if the answer is no. These questions appeared as 3.3 and 3.4 in the first preprint.



**Theorem 1**. *For $d=2,3$, with probability one, for every nonempty open time interval $J\subset[0,\infty)$ and every nonzero linear map $P:\mathbb R^2\to\mathbb R$, $$\dim_H P\{(s,t)\in J^2:s<t,\ B_s=B_t\}=2-d/2.$$*



The diagonal is deleted *before* projecting. Both coordinate projections are included. In the planar case the conclusion is dimension one, not positive length.

# Local time on a separated rectangle

Let $T=[0,1]\times[2,3]$, $X(s,t)=B_t-B_s$, and set $\mu_\epsilon(dv)=p_\epsilon(X(v))\,dv$, where $p_\epsilon$ is the centered Gaussian density with covariance $\epsilon I_d$. For $v_j=(s_j,t_j)$, let $A_j=\{0,1,s_1,\ldots,s_{j-1}\}$ and $C_j=\{2,3,t_1,\ldots,t_{j-1}\}$. In any one Brownian coordinate, the conditional variance of $X(v_j)$ given the previous increments is at least $$\tfrac12\big[\operatorname{dist}(s_j,A_j)+\operatorname{dist}(t_j,C_j)\big]=:\tfrac12 b_j.$$ Indeed, condition further on the Brownian positions at all times in $A_j\cup C_j$. The residuals at $s_j,t_j$ belong to independent Brownian bridges on disjoint bracketing intervals. At distances $u,v$ from a bridge’s endpoints its variance is $uv/(u+v)\ge\min(u,v)/2$. Since the $d$ Brownian coordinates are independent, the joint density of $X(v_1),\ldots,X(v_k)$, at *any* values, is bounded by $\prod_{j=1}^k c_d b_j^{-d/2}$ for almost every tuple. Convolution in each value with any of the probability densities $p_\epsilon$ preserves the bound.

For an arbitrary strip $S$ of half-width $0<r\le1/2$, uniformly in $w\in T$, we have $$\int_{S\cap T}|v-w|^{-d/2}\,dv\le c_d\phi_d(r),\qquad
 \phi_2(r)=r\log(e/r),\quad\phi_3(r)=r^{1/2}.$$ Inside radius $r$ this follows by radial integration. In each dyadic annulus of radius $R\ge r$ the strip occupies area at most $c rR$; sum up to the diameter of $T$. The nearest coordinate-grid points need not arise from the same previous increment. Taking the whole Cartesian product nevertheless gives $$b_j^{-d/2}\le\sum_{w\in A_j\times C_j}|v_j-w|^{-d/2}.$$ Integrating the last variable first and using $|A_j\times C_j|\le(j+1)^2$ gives $$\mathbb E[\mu_\epsilon(S)^k]\le c_d^k((k+1)!)^2\phi_d(r)^k .\label{eq:m}$$ For the unrestricted rectangle the same argument works with $\phi_d=1$.

For each continuous real $f$ on $T$, the mixed second moment $\mathbb E[\mu_\epsilon(f)\mu_\eta(f)]$ tends, as $\epsilon,\eta\downarrow0$, to the integral of $f(v)f(w)p_{X(v),X(w)}(0,0)$ over $T^2$. The joint Gaussian density is continuous for almost every pair, and the preceding two-point bound is integrable. Thus the integrals of $f$ are Cauchy in $L^2$. Taking a common deterministic subsequence for a countable dense set of tests including $1$ gives an almost sure weak limit, a positive finite measure $\mu$. Its support lies in $X^{-1}(0)$: on any neighborhood where $|X|$ is bounded away from zero the mollifiers converge uniformly to zero. Moreover $$\mathbb E\mu(T)=\int_T(2\pi(t-s))^{-d/2}\,ds\,dt>0.$$ On a positive-probability event $\mu$ is nonzero. For every fixed open strip the bound <a href="#eq:m" data-reference-type="eqref" data-reference="eq:m">[eq:m]</a> passes to $\mu$ by the open-set inequality for weak convergence and Fatou’s lemma.

# One event for all directions

At scale $r=2^{-j}$, nets of mesh $r$ for unit normals and for offsets suffice: $O(r^{-2})$ strips of half-width $c_0r$ cover, by inclusion inside $T$, all strips of half-width $r$ meeting $T$. Evaluate <a href="#eq:m" data-reference-type="eqref" data-reference="eq:m">[eq:m]</a> at $k=j$, use $((j+1)!)^{2/j}\le C j^2$, and absorb the fixed enlargement in the constant. The probability that any such net strip has mass greater than $A j^2\phi_d(r)$ is at most $C4^j(C'/A)^j$. Choose $A>8C'$; Borel–Cantelli and dyadic interpolation yield almost surely, uniformly in every strip, $$\mu(S)\le C(\omega)
 \begin{cases}
 r\log^3(e/r),&d=2,\\
 r^{1/2}\log^2(e/r),&d=3.
 \end{cases}$$ On $\{\mu(T)>0\}$ the pushforward by *each* unit projection is therefore a nonzero measure with every Frostman exponent below $2-d/2$. Indeed, the preimages of intervals are strips. Its support is contained in the projected compact double-time set on $T$, which thus has dimension at least $2-d/2$ in all directions at once.

Inside each rational open time interval choose countably many disjoint deterministic blocks, each an affine time-copy of $[0,3]$. On each block, rescale Brownian increments and apply exactly the same measure construction. These independent trials have the same positive probability of giving a nonzero simultaneous witness. Almost surely at least one succeeds in each rational interval. Time translations and common dilations affect no projected dimensions. Taking a countable base gives the lower bound in every open time interval and for every nonzero projection. For the upper bound apply Lipschitz monotonicity to the entire off-diagonal set, whose almost sure dimension is $2-d/2$ by Rosen (Rosen 1983, 1984); see also (Evans, Pitman, and Tang 2017, Thm. 1.4).

# Related Work

Marstrand’s theorem already gives almost every direction for almost every path. Evans, Pitman and Tang identified the span direction $-\pi/4$ and recalled the coordinate projection result from Kaufman’s dimension-doubling theorem. Rosen’s intersection local times also predate the question. The point here is control of the same measure on *all* strips, including possible exceptional directions depending on the path. The earlier one-dimensional SLOP note on span invariance is unrelated to these $d=2,3$ projection assertions.

# AI Usage

OpenAI Dot developed the Cartesian-grid strip moment bound, the simultaneous Frostman estimate and the independent-block localization, and drafted the proof.

# AI Reviewers

A separate OpenAI Dot review checked the two-bridge conditional variances, mixed-coordinate grid bound, construction and nontriviality of the limiting measure, strip net and block amplification against the two original questions. No human or proof-assistant verification is claimed.





Evans, Steven N., Jim Pitman, and Wenpin Tang. 2017. “The Spans in Brownian Motion.” *Ann. Inst. Henri Poincaré Probab. Stat.* 53 (3): 1108–35. <https://doi.org/10.1214/16-AIHP749>.





Rosen, Jay. 1983. “A Local Time Approach to the Self-Intersections of Brownian Paths in Space.” *Comm. Math. Phys.* 88 (3): 327–38.





———. 1984. “Self-Intersections of Random Fields.” *Ann. Probab.* 12 (1): 108–19.




