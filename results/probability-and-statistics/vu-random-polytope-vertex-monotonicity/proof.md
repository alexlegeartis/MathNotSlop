# Original question

For a full-dimensional compact convex body $K\subset\mathbf R^d$, let $P_n$ be the convex hull of $n$ independent uniform points of $K$. Vu (Vu 2005) wrote $Z_n=f_0(P_n)$ and asked:

> Question. Is it true that $E(Z_{n+1})\ge E(Z_n)$? *[Vu, *Sharp concentration of random polytopes*, §8.1, p. 1311 (2005)](https://doi.org/10.1007/s00039-005-0541-8).*



**Theorem 1**. *If $d\ge4$ and $n\ge d+1$, then $$\mathbf E f_0(P_{n+1})-\mathbf E f_0(P_n)
 >2^{2-n}\sum_{j=0}^{d-2}\binom{n-2}{j}.$$*



For $n\le d$, the points are a.s. in simplex position, so the increment is exactly one. Strict monotonicity in dimensions two and three is due to Devillers et al. (Devillers et al. 2013) and Aiger (Aiger 2026), respectively. In dimension one the count is one for the first point and two thereafter. We make no claim for higher face numbers in dimension $d\ge4$.

# Reduction to a centroid-body inequality

Normalize $K$ to volume one and centroid zero. For $0<w<1$ let $B_w$ consist of all $w^{-1}\int_K xa(x)\,dx$ with $0\le a\le1$ and $\int_K a=w$. It is compact and convex. Write $v(w)=|B_w|$ and $q_K(w)=w^d v(w)$. Complementing the weight gives $q_K(1-w)=q_K(w)$. In unit normal $u$ the unique maximizing weight is the indicator of the upper cap of volume $w$: subtract the cap threshold $t=t(w,u)$ from $u\cdot x$ in the maximization. Its centroid is the support point of $B_w$; the support function $h=h(w,u)>0$ is the upper-cap conditional mean of a nonconstant centered projection. The threshold is continuous in $(w,u)$ by uniqueness and the zero measure of hyperplanes, and $$w\partial_w h=t-h .$$ This follows by integrating the quantile of $u\cdot X$ over the upper $w$-fraction.

For $e\in\mathbb S^{d-1}$, let $r=r(w,e)$ be the radius of $B_w$ on the ray $e$. It is the minimum of $h(w,u)/(u\cdot e)$ over $u\cdot e>0$. The minimizing normal is unique: if two normals support at the same point, their cap indicators both maximize the first normal’s objective. They agree a.e., so their oriented cutting planes, both crossing $\operatorname{int}K$, coincide. On compact $w$-intervals, the normal’s cosine $u\cdot e$ is bounded below by the minimum support value divided by a common outer radius. Compactness gives continuity of the minimizer and comparison at neighboring minimizers gives the envelope derivative $w\partial_w r=r(t-h)/h$. Thus polar integration gives $$\label{q}
 Q(w):=v(w)-wv'(w)=\frac1d\int_{\mathbb S^{d-1}}
                 r^d(d+1-dt/h)\,d\sigma(e)>0 .$$ All integrands are continuously differentiable in $w$ locally uniformly in the radial direction in this computation.

Put $V_n=\mathbf E|P_n|$. A dimension-free form of Aiger’s centroid-body volume transform is $$\label{vol}
 V_n=(d+1)\binom n{d+1}\int_0^1(1-w)^{n-d-1}q_K(w)\,dw .$$ Here is a derivation. For $N\ge d+1$ independent uniform points form the empirical lift zonotope $N^{-1}\sum_{i=1}^{N}[0,(1,X_i)]$ and denote by $S_N(w)$ its section at first coordinate $w$. A.s. each $d$-set $I$ of generators gives two opposite facets. Choose its plane as $u_I\cdot x=t_I>0$ in the sample space, and let $B_I$ count all other points above that plane. The lower facet over the $x$-projection has first coordinate $b_I=(B_I+\sum_{i=1}^d s_i)/N$, $s_i\in[0,1]$, because the outward normal $(-t_I,u_I)$ has negative first coordinate. The opposite facet has reflected coordinate $1-b_I$. Their projections are parametrized with determinant $N^{-d}|\det X_I|$; each of the lower and upper projections partitions the base up to null sets. Integrating $(n-d)(1-w)^{n-d-1}$ along the vertical intervals and then over the base thus gives $$(n-d)\int_0^1(1-w)^{n-d-1}|S_N(w)|\,dw
 =\sum_{|I|=d}\frac{|\det X_I|}{N^d}
   \int_{[0,1]^d}\big[(1-b_I)^{n-d}-b_I^{n-d}\big]\,ds.$$ Given $X_I$, $B_I$ is binomial with parameters $N-d$ and the upper cap volume $W$ cut off by its plane. Bounded convergence therefore replaces $b_I$ by $W$ in the mean. The limit of the right side is $V_n/\binom nd$, by signed pyramids over the facets of $P_n$: a facet through $X_I$ counts $+|\det X_I|/d!$ when all other points are below, and negative when they are above. This identity is the divergence theorem and does not require 0 to be inside $P_n$. On the left, for fixed $w$ the empirical upper-cap support converges a.s. to that of $wB_w$. Indeed, using the true cap threshold gives an upper bound $wt+N^{-1}\sum(u\cdot X_i-t)_+$; the true cap indicator weights adjusted to mass $w$ give the matching lower bound by the law of large numbers. A dense set of directions and uniform boundedness give Hausdorff convergence. Since $S_N(w)\subset wK$, bounded convergence yields <a href="#vol" data-reference-type="eqref" data-reference="vol">[vol]</a>.

By Efron’s identity the vertex increment is $1-[(n+1)V_n-nV_{n-1}]$. Write $k=n-d-1$, $C=(d+1)\binom n{d+1}$, and set $V_d=0$. Fold <a href="#vol" data-reference-type="eqref" data-reference="vol">[vol]</a> using symmetry and define $$G=w^{d+2}(1-w)^k+w^{n+1}-(k/n)w^n,\qquad
 \kappa=G/w^2 .$$ The folded difference is $C\int_0^{1/2}G'v/w$. For $k=0$, $\kappa=2w^d$; otherwise $$\kappa=w^d(1-w)\big[(1-w)^{k-1}-w^{k-1}\big]
              +(d+1)w^{n-2}/n>0 .$$ Using $(v/w)'=-Q/w^2$ and $Q(1/2)=(d+1)v(1/2)$ from symmetry, integration by parts gives $$(n+1)V_n-nV_{n-1}
 =C\left[\frac{2^{1-n}}{n}Q(1/2)+\int_0^{1/2}\kappa(w)Q(w)\,dw\right].$$ The boundary term at zero vanishes since $v\le1$. We will prove $Q<1$ throughout $(0,1/2]$, so the vertex increment strictly exceeds the difference when this functional is applied to 1: $$\begin{aligned}
 1-C\left[\frac{2^{1-n}}n+\int_0^{1/2}\kappa(w)\,dw\right]
 = C\int_0^{1/2}w^k
     \big[(1-w)^d-w^d-dw^{d-1}(1-2w)\big]\,dw .
\end{aligned}$$ The beta-binomial identity evaluates the first term as $2^{-n}\sum_{j=0}^d\binom nj$; the subtractions together give $2^{-n}[\binom{n-1}d+2\binom{n-2}{d-1}]$, since $C=n\binom{n-1}{d}$. Pascal’s identity twice gives the lower bound in the theorem.

# Weighted slice interpolation and a cap inequality

Fix $0<w\le1/2$ and a radial direction. On this ray let $z_*$ be the boundary point of $K$, and $xz_*$ the boundary point of $B_w$; because the cap centroid is interior to $K$, $0<x<1$. Use its $B_w$-normal $u$ and any $K$-normal $\nu$ at $z_*$. On the reflected body $L=z_*-K$ put $$U(y)=\frac{u\cdot y}{u\cdot z_*},\qquad
 V(y)=\frac{\nu\cdot y}{\nu\cdot z_*}.$$ The denominators are positive, $V\ge0$, and $U,V$ have mean one on $L$ and mean $\delta=1-x$ on the cap $U\le\tau$, where $\tau=1-t/(u\cdot z_*)$. Set $\eta=\tau-\delta>0$ and $\gamma=(1-w\delta)/(1-w)>\tau$, their common bulk mean. Comparing the radial integrand in <a href="#q" data-reference-type="eqref" data-reference="q">[q]</a> with that of $|K|$ shows that it suffices to prove $$\label{eta}
 \eta<\frac{1-x^d}{d x^{d-1}} .$$

Write $f(s)^{d-1}$ for the slice volume at $U=s$, including the fixed coarea factor, $m(s)$ for its mean of $V$, and $M(s)=f(s)^{d-1}m(s)$. These functions are continuous in the interior of the $U$ range $[a,b]$, by dominated convergence of slice indicators off the transversal boundary; $f>0$ there. For $s_\lambda=(1-\lambda)s+\lambda u'$ we have $$\label{weighted}
 M(s_\lambda)\ge[(1-\lambda)f(s)+\lambda f(u')]^{d-1}
                      [(1-\lambda)m(s)+\lambda m(u')].$$ If $U,V$ are proportional they are equal by their total means; $V$ is constant on each slice and this follows from Brunn–Minkowski. Otherwise use common coordinates $U,V$ and $d-2$ transverse coordinates, absorbing the fixed volume Jacobian into the transverse volume. For slices $i=0,1$, let $a_i(v)$ be that transverse volume at $V=v$ and $v_i(p)$ the $V$-quantile in the uniform slice. Then $v_i'(p)=f_i^{d-1}/a_i(v_i(p))$, since the transverse volumes are positive and continuous inside the projection. Match quantiles at $p$. At $v_\lambda=\sum\lambda_i v_i(p)$, $\lambda_0=1-\lambda,\lambda_1=\lambda$, Brunn–Minkowski bounds the intermediate transverse volume below by $(\sum\lambda_i a_i^{1/(d-2)})^{d-2}$. Multiplication by $v_\lambda'=\sum\lambda_i f_i^{d-1}/a_i$ gives at least $(\sum\lambda_i f_i)^{d-1}$, by Hölder’s inequality. Now multiply by $v_\lambda\ge0$ and integrate in $p$ to get <a href="#weighted" data-reference-type="eqref" data-reference="weighted">[weighted]</a>. The change of variable can first be done on closed subintervals of $(0,1)$, then extended by monotone convergence.

Let $W(s)=\int_a^s f^{d-1}$, $W_1(s)=\int_a^s W$, $g=W^{1/d}$, $b_0=(1-W)^{1/d}$, $p=w^{1/d}$ and $q=(1-w)^{1/d}$. Both $g,b_0$ are concave by Brunn–Minkowski on lower and upper truncations. The following three estimates are useful: $$\begin{aligned}
 (1-w)^{-1}\int_\tau^b f^d&\ge\frac d{d+1}q\,\sup_{s\le\tau}f(s),\label{cb1}\\
 \theta'(s)&\ge\frac1{d+1},\qquad
 \theta=W_1/W,\quad \theta(\tau)=\eta,\label{cb2}\\
 x/\eta&\ge d(1-p)/p.\label{cb3}
\end{aligned}$$ For <a href="#cb1" data-reference-type="eqref" data-reference="cb1">[cb1]</a>, $-b_0'=f^{d-1}/(d b_0^{d-1})$ is nondecreasing. Thus $f(\xi)\ge b_0(\xi)\sup_{s\le\tau}f(s)$ in the bulk, and integrate against $dW$. For <a href="#cb2" data-reference-type="eqref" data-reference="cb2">[cb2]</a>, the tangent to $g$ at $s$ lies above $g$ to the left and vanishes at or left of $a$. Integrating its $d$th power from its zero to $s$ gives $W_1\le g^{d+1}/[(d+1)g']$, hence the derivative inequality. For <a href="#cb3" data-reference-type="eqref" data-reference="cb3">[cb3]</a>, the tangent at $\tau$ reaches 1 no later than $b$; integrate $1-W$ from $\tau$ using this tangent upper bound on $W^{1/d}$: $$(1-w)(\gamma-\tau)\ge
       \frac{d-(d+1)p+p^{d+1}}{(d+1)g'(\tau)}.$$ The preceding tangent bound gives $1/[(d+1)g'(\tau)]\ge\eta/p$. Then $x=(1-w)(\gamma-\tau+\eta)$ gives <a href="#cb3" data-reference-type="eqref" data-reference="cb3">[cb3]</a>.

Set $N(s)=\int_a^s M$. In <a href="#weighted" data-reference-type="eqref" data-reference="weighted">[weighted]</a>, interpolate $\xi\in[r,s]\subset(a,\tau]$ toward $u'>\tau$. The limit of the integrated difference quotient on its left is $\int_r^sM+(u'-s)M(s)-(u'-r)M(r)$, by changing variables $\xi\mapsto(1-\lambda)\xi+\lambda u'$. The lower bound from the right is the integral of $\big[(d-1)f(u')/f(\xi)-d\big]M(\xi)+f(\xi)^{d-1}m(u')$; Taylor expansion in $\lambda$ is uniform on $[r,s]$. Discard the nonpositive boundary term, let $r\downarrow a$, bound $f(\xi)$ by the cap supremum, and average $u'$ against its bulk conditional volume law. Using <a href="#cb1" data-reference-type="eqref" data-reference="cb1">[cb1]</a> gives $$YN'+AN\ge\gamma W,\qquad
 Y=\gamma-s,\qquad A=d+1-\frac{d(d-1)}{d+1}q.$$ Take $c=(A+1)(d+1)/(d+2)=d+1-d(d-1)q/(d+2)$. For $\widetilde N=\gamma W_1/(Y+c\theta)$ the residual in the same differential equation, multiplied by $(Y+c\theta)^2/(\gamma W_1)$, is $$(A-c)(Y+c\theta)+Y(1-c\theta')
 =cY\big[1/(d+1)-\theta'\big]+(A-c)c\theta<0$$ by <a href="#cb2" data-reference-type="eqref" data-reference="cb2">[cb2]</a> and $A<c$. Both functions vanish at $a$, and $Y>0$ through $\tau$. Thus $\big[Y^{-A}(N-\widetilde N)\big]'>0$, so $N(\tau)=w\delta>\gamma w\eta/(\gamma-\tau+c\eta)$, or $\gamma/\delta-(\gamma-\tau)/\eta<c$.

To finish, suppose <a href="#eta" data-reference-type="eqref" data-reference="eta">[eta]</a> fails and put $z=1-x^d$. By <a href="#cb3" data-reference-type="eqref" data-reference="cb3">[cb3]</a>, $z/[d(1-z)]\le\eta/x\le p/[d(1-p)]$, so $z\le p\le2^{-1/d}$ and $q^d\le1-z^d$. Substituting $\gamma=\delta+x/(1-w)$ in the strict inequality just obtained now gives $$\label{final}
 \Psi_d(x):=\frac{x}{1-x}-\frac{d x^d}{1-x^d}
 <(d-1)\left(q^d-\frac d{d+2}q^{d+1}\right)
 \le\frac{d-1}{d+2}(2-z^d).$$ The last step is the tangent bound $q^{d+1}\ge (1+1/d)q^d-1/d$. The function $\Psi_d(x)$ is the mean of $j$ under weights proportional to $x^j$, $0\le j<d$, hence strictly increasing. For $d=4$, $z\le2^{-1/4}<17/20$ implies $x>3/5$. If $x\ge2/3$, then $\Psi_4(x)\ge66/65>1$. Otherwise $z>3/4$, so the right side of <a href="#final" data-reference-type="eqref" data-reference="final">[final]</a> is less than $1-81/512<123/136=\Psi_4(3/5)$. For $d=5$, $z\le2^{-1/5}<7/8$ implies $x>13/20$; direct substitution gives $\Psi_5(13/20)>8/7$, a contradiction.

For $d\ge6$, $1-2^{-1/d}>(2/3)^d$, so $x>2/3$. The inequality holds at $d=6$ using $2^{-1/6}<9/10$; thereafter the ratio of successive left sides is at least $d/(d+1)>2/3$ by concavity of $t\mapsto1-2^{-t}$. Also $d(d+2)(2/3)^d<6(1-(2/3)^d)$: verify $d=6$, after which the left side decreases and the right side increases. Consequently $\Psi_d(2/3)>2(d-1)/(d+2)$, contradicting <a href="#final" data-reference-type="eqref" data-reference="final">[final]</a> in all remaining dimensions. This proves <a href="#eta" data-reference-type="eqref" data-reference="eta">[eta]</a>, then $Q<1$ by <a href="#q" data-reference-type="eqref" data-reference="q">[q]</a>, completing the proof.

# Related work

Vu introduced the question while studying concentration of the vertex count (Vu 2005). Devillers et al. proved the planar vertex claim and eventual facet monotonicity under a power-law asymptotic (Devillers et al. 2013). Aiger (Aiger 2026) proved the three-dimensional theorem, with the same strict lower bound as the one above when $d=3$. We build on his empirical lift transform and cap subsolution for that dimension, using weighted slice interpolation and a dimension-dependent comparison in $d\ge4$. The bound here concerns vertex counts for fixed $K$, not monotonicity under inclusion of bodies.

# AI Usage

OpenAI Dot developed the higher-dimensional slice interpolation, extended the folded centroid-body transform and cap differential comparison to general $d$, and derived the binomial lower bound and scalar inequalities.

# AI Reviewers

Two independent OpenAI research agents checked the source and scope of Vu’s question, the volume transform, slice and cap inequalities, and the final all-dimensional comparison. The geometric review also checked the exact binomial coefficient identity and corrected the left-tangent endpoint description.





Aiger, Dror. 2026. “Monotonicity of Expected Face Numbers of Random Polytopes in $\mathbf R^3$.” <https://arxiv.org/abs/2612.05819>.





Devillers, Olivier, Marc Glisse, Xavier Goaoc, Guillaume Moroz, and Matthias Reitzner. 2013. “The Monotonicity of $f$-Vectors of Random Polytopes.” *Electronic Communications in Probability* 18 (23): 1–8. <https://doi.org/10.1214/ECP.v18-2469>.





Vu, Van H. 2005. “Sharp Concentration of Random Polytopes.” *Geometric and Functional Analysis* 15 (6): 1284–1318. <https://doi.org/10.1007/s00039-005-0541-8>.




