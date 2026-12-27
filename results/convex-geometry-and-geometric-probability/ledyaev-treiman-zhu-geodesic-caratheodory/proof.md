::: slopquestion
For $H(A,B)$ the union of segments with endpoints in $A,B$, define $H_0(X)=X$ and $H_j(X)=H(X,H_{j-1}(X))$. In an $N$-dimensional manifold of nonpositive curvature, does $\operatorname{conv}(X)=H_N(X)$ hold for every $X$ in a convex set?
:::

::: theorem
**Theorem 1**. *For every sufficiently small $\varepsilon>0$ there is a three-point set $X_\varepsilon\subset\mathbb H^2\times\mathbb R$ and a point $p_\varepsilon\in\operatorname{conv}(X_\varepsilon)\setminus H_3(X_\varepsilon)$.*
:::

# Geodesic interpolation

Use rescaled Klein disk coordinates $z=\varepsilon Z$, $Z=(x,y)$, on the hyperbolic factor, restricting $Z$ to the Euclidean triangle $\Delta$ with vertices $O=(0,0)$, $B=(1,0)$, $C=(0,1)$. Write $P(Z)=x|Z|^2/3$. For product height $w$ define normalized excess $$k=3\bigl(w-x-\varepsilon^2P(Z)\bigr)/\varepsilon^2.$$ Lift the three vertices by $w=x+\varepsilon^2P(Z)$, defining $X_\varepsilon$ with excess zero. All geodesics project to straight Klein segments. If $A,B'$ are base points with $D=B'-A$ and $C_s=A+sD$, the hyperbolic metric is $$g_z(V,V)=\frac{|V|^2}{1-|z|^2}+\frac{(z\cdot V)^2}{(1-|z|^2)^2}.$$ This follows by differentiating the hyperboloid embedding $(1,z)/\sqrt{1-|z|^2}$. Along the segment, arclength density for $D\ne0$ is $$\varepsilon|D|\bigl[1+\varepsilon^2 q(s)+O(\varepsilon^4)\bigr],\quad
q(s)=\tfrac12\left(|A+sD|^2+\frac{((A+sD)\cdot D)^2}{|D|^2}\right).$$ The error is uniform because $|Z|\le1$ and the scalar projection is bounded by $|Z|$. Expand $q(s)=q(0)+2(A\cdot D)s+|D|^2s^2$. The ratio of accumulated arclength to total arclength is $$t(s)=s-\varepsilon^2s(1-s)\left[A\cdot D+\tfrac{1+s}{3}|D|^2\right]+O(\varepsilon^4).$$ Product heights interpolate at fraction $t(s)$. Direct expansion gives $$\begin{aligned}
(1-s)P(A)+sP(B')-P(C_s)
=\tfrac{s(1-s)}3\bigl[2D_x A\cdot D+A_x|D|^2+(s+1)D_x|D|^2\bigr].
\end{aligned}$$ Consequently, for bounded endpoint excesses, $$k(C_s)=(1-s)k_A+sk_{B'}+s(1-s)D_y\det(A,B')+O(\varepsilon^2).
\label{law}$$ Here $A_x|D|^2-D_x A\cdot D=D_y\det(A,B')$. The error is uniform even as $D\to0$. For $D=0$, take $s=t$ for the vertical segment and the formula holds exactly. By induction the excesses of all interpolations with a bounded number of leaves remain bounded. Thus the leading excess is the weighted mean of the children's costs plus the explicit determinant reward in [\[law\]](#law){reference-type="eqref" reference="law"}, starting with zero costs.

# All three-step representations

By definition $H_3$ adds one original vertex at each step, so each representation has at most four leaves, possibly repeated or given zero weight. Base weights are effective Euclidean weights; all such choices are realizable because $t(s)$ covers $[0,1]$. Write $a,b,c$ for the final weights of $O,B,C$, summing to one. The final base is $(b,c)$. For a prefix of total weight $t=a_t+b_t+c_t$ add weight $v$ and write $T=t+v$. The reward in [\[law\]](#law){reference-type="eqref" reference="law"} multiplied by $T$ equals zero for an $O$ step, $vc_t^2/(Tt)$ for a $B$ step, and $vb_t(a_t+b_t)/(Tt)$ for a $C$ step. Zero-weight and initial steps contribute zero. The potential $b_tc_t/t$ decreases by $vb_tc_t/(Tt)$ on an $O$ step, increases by $vc_t(a_t+c_t)/(Tt)$ on a $B$ step and increases by exactly the reward on a $C$ step. Telescoping therefore gives the leading sequential cost $$L=bc+\sum_{O\text{ steps}}\frac{vb_tc_t}{Tt}
-\sum_{B\text{ steps}}\frac{va_tc_t}{Tt}.
\label{seq}$$ Fix the target $b=1/5$, $c=1/2$, $a=3/10$. All three vertex types are necessary, and at most one type repeats. Ignore the nonpositive last term in [\[seq\]](#seq){reference-type="eqref" reference="seq"}.

-   If $O$ repeats, positive $O$ gains occur only after both $B$ and $C$ are present. Their sum telescopes to at most $bc[(b+c)^{-1}-1]$, hence $L\le1/7$.

-   If $B$ repeats, the single $O$ gain is zero unless $C$ is present and otherwise equals $ab_0c/[(b_0+c)(a+b_0+c)]$ for $0\le b_0\le b$. This is increasing in $b_0$ since $c(c+a)-b_0^2>0$. At $b_0=b$ the resulting bound is again $L\le1/7$.

-   If $C$ repeats, the single $O$ gain is at most $$\max_{0\le c_0\le c}\frac{abc_0}{(b+c_0)(a+b+c_0)}
    \le\frac{ab}{(\sqrt b+\sqrt{a+b})^2}<\frac1{22},$$ by AM--GM (and zero if $c_0=0$). Here the denominator is $7/10+2/\sqrt{10}>33/25$. Thus $L<8/55$.

It follows uniformly that at the target, $k\le8/55+O(\varepsilon^2)$ for every point of $H_3$.

# A point in the full convex hull

Construct $V$ by combining $B,C$ at effective weights $1/5,1/4$ and then adding $O$ of weight $11/20$. Its base is $(1/5,1/4)$ and [\[seq\]](#seq){reference-type="eqref" reference="seq"} yields $L_V=1/9$. Construct $W$ by combining $B,C$ at weights $1/5,9/40$, adding $O$ of weight $1/20$, and adding the remaining $C$ of weight $21/40$. Its base is $(1/5,3/4)$. Equation [\[seq\]](#seq){reference-type="eqref" reference="seq"} gives $L_W=3/20+18/1615>161/1000$. Both points are in the geodesic convex hull. Take on the segment from $V$ to $W$ the point $p_\varepsilon$ projecting to their Euclidean midpoint $(1/5,1/2)$. In [\[law\]](#law){reference-type="eqref" reference="law"}, $D_y=1/2$, $\det(A,B')=1/10$, and $s=1/2$. Consequently $$k(p_\varepsilon)=\frac12\left(\frac19+\frac3{20}+\frac{18}{1615}\right)+\frac1{80}+O(\varepsilon^2).$$ The leading constant is greater than $297/2000>8/55$. For all sufficiently small $\varepsilon$ the positive gap dominates the uniform remainders. Therefore $p_\varepsilon\notin H_3(X_\varepsilon)$.

# Scope

This refutes the exact left-nested iteration of Conjecture 5.1, even in a complete simply connected smooth manifold. The point belongs to the actual geodesic convex hull, so the counterexample also works with a closed-hull convention. It makes no claim about compactness of the hull of three points, the ordinary all-pairs threading iteration, or the number of original points needed to generate a convex-hull point.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the Klein-metric expansion and rational interpolation trees; numerical exploration suggested endpoints, and the final argument is analytic. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked the source definition, uniform geodesic expansion, telescoping costs, repeated-leaf cases and rational strict separation.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
