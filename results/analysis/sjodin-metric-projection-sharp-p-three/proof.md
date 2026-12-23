# Question and related work

Sjödin (Sjödin 2018, Theorem 1 and Remark, p. 944) proved almost-everywhere differentiability of the $i$th coordinate at points where $P_i(x)\ne x_i$, and a Hölder bound at almost every remaining center. He asked:

> *It remains an open question if $P_i(x)$ is differentiable a.e. for closed sets $F$ or at least for convex sets, when $P_i(x)-x_i=0$.*

Asplund (Asplund 1973) treated the Euclidean norm. Zajíček (Zajíček 1983, Theorem 3) treated arbitrary strictly convex norms in the plane. Our theorem concerns the remaining dimensions. All differentiability below is ordinary Fréchet differentiability, not approximate differentiability.



**Theorem 1**. *Fix $n\ge3$, $2<p<\infty$. For every closed nonempty convex $F\subset\mathbb R^n$, $P$ is differentiable almost everywhere if $p\le3$. If $p>3$ there is a compact convex counterexample, independent of $p$. For every $p>2$ there is a compact, not necessarily convex counterexample. In both negative results there are positively many centers (in Lebesgue measure) where $P$ is unique and $P_3(x)=x_3$, but along a sequence of unique-projection centers the difference quotients of $P_3$ are unbounded.*



# A vertical fiber estimate for convex sets

Let $\phi(v)=\sum_j|v_j|^p/p$, $H(x)=\min_{w\in F}\phi(x-w)$ and $G(x)=\nabla\phi(x-P(x))$. For closed convex $F$ the minimizer is unique and continuous by strict convexity, coercivity and finite dimensionality. Its first-order condition is $G(x)\cdot(w-P(x))\le0$ for all $w\in F$. In particular convexity of $\phi$ gives $H(y)\ge H(x)+G(x)\cdot(y-x)$. Suppose $P_i(x)=x_i$ and $P(x)\pm\delta e_i\in F$. The normal condition at $P(y)$, convexity of $\phi$, and the preceding support inequality imply $$\delta |G_i(y)|\le G(y)\cdot(P(y)-P(x))
 \le \phi(y-P(x))-H(y)\le C|y-x|^2.$$ The last step is Taylor’s inequality at $x-P(x)$, since $\phi$ has bounded Hessian on bounded sets. The constant is uniform for $x,y$ in any fixed bounded set, since $P(x)$ stays bounded. Write $x=(a,s)$, isolating its $i$th coordinate. Let $u(a)$ minimize the other-coordinate cost over the *closure* of the projection of $F$ onto the other coordinates. It exists uniquely and is continuous. The condition $P_i(x)=s$ is equivalent to $(u(a),s)\in F$: one direction uses the supporting normal with vanishing $i$th coordinate, the reverse follows by minimizing the two costs separately. The vertical sections of this locus are intervals. Except for their endpoints it is covered by the closed sets $$Z_m=\{(a,s):(u(a),s-1/m),(u(a),s+1/m)\in F\}.$$ The union misses an $n$-dimensional null set by Fubini, and almost every point $x$ of that union has density one in some $Z_m$. Such an $x$ satisfies $\operatorname{dist}(y,Z_m)=o(|y-x|)$: otherwise there would be holes of comparable radius in balls about $x$. Applying the uniform estimate with baseline a nearest point of $Z_m$ gives $$|y_i-P_i(y)|=o\!\left(|y-x|^{2/(p-1)}\right).$$ For $p\le3$ this gives derivative $e_i^\top$ at $x$, including at the endpoint $p=3$. Sjödin’s theorem deals with the other centers; there are only finitely many coordinates.

# Fat Cantor gaps

In each stage $k-1$ interval of $[0,1]$ delete the open central fraction $\alpha_k=(k+2)^{-2}$, $k\ge1$. The remaining set $C$ has positive measure because $\prod(1-\alpha_k)>0$. The parent interval length $L_{k-1}\asymp2^{-k}$ and the gap length $\ell_k=\alpha_kL_{k-1}\asymp2^{-k}k^{-2}$ are independent of the chosen parent. For $u\in C$, let $g_k$ be the gap center of its stage $k-1$ interval; then $|g_k-u|\le L_{k-1}$.

#### Closed sets, every $p>2$.

Use the portion $(b,-b,t)$ of a plane with $0\le b\le1$, $|t|\le2$. Over $b\in C$ retain every $t$; over each gap of stage $k$ retain only the grid $t\in\delta_k\mathbb Z$, where $\delta_k=c_0\ell_k^{2/p}$. The resulting $F$ is compact: over an open gap a convergent sequence eventually sees just its fixed grid. At $x=(u+c,-u+c,s)$, $u\in C$, $1\le c\le2$, $s\in[0,1]$, the unique nearest point is $(u,-u,s)$. Indeed $A_c(a)=|c+a|^p+|c-a|^p$ has its strict minimum at zero. At $y_k=(g_k+c,-g_k+c,s)$, any $b$ outside the selected gap costs at least $A_c(0)+c_p\ell_k^2$ in the first two coordinates: $A_c''$ is uniformly bounded below on $|a|\le1$, $1\le c\le2$. Inside the gap the minimum total cost is $A_c(0)+\operatorname{dist}(s,\delta_k\mathbb Z)^p$. Choose $c_0$ small enough to make this strictly cheaper. Then $P(y_k)$ is unique with $b=g_k$ and closest grid coordinate, excluding only the countable set of all grid midpoints in $s$. The set $\{s\in[0,1]:\operatorname{dist}(s,\delta_k\mathbb Z)\ge\delta_k/4\}$ has measure at least $1/2-O(\delta_k)$, so its limsup has measure at least $1/2$. For such $s$ away from midpoints, the ratio $|P_3(y_k)-s|/|y_k-x|$ is unbounded, since $\ell_k^{2/p}/L_{k-1}\to\infty$. The affine transformation from $(u,c,s)$ to $x$ is nonsingular, proving positive measure.

#### Convex sets, $p>3$.

Use coordinates $(u,v,s)$ and put $q(u)=u+u^2$. For a deleted gap of length $\ell$ and center $g$, set $b_g=\ell^2/8$, $L_g(u)=q(g)+q'(g)(u-g)$. Intersect the convex compact set $0\le u,s\le1$, $q(u)\le v\le4$ with the closed halfspaces $$v\ge L_g(u)+b_g s\qquad\text{for all gaps }g.$$ Outside the gap of $g$ one has $q(u)-L_g(u)=(u-g)^2\ge\ell^2/4$, so its halfspace is inactive. Hence $(u,q(u),s)$ with $u\in C$ has supporting outward normal $(q'(u),-1,0)$. At a gap center $(g,q(g)+b_gs',s')$ is feasible for every $0\le s'\le1$ and has outward normal $(q'(g),-1,b_g)$. Put $\alpha=1/(p-1)$. For $u\in C$, $1\le c\le2$, $1/4\le s\le3/4$, set $$x=(u+cq'(u)^\alpha,\ q(u)-c,\ s).$$ Its projection is $(u,q(u),s)$ by the first-order condition, since $\nabla\phi$ of the displacement is $c^{p-1}$ times the first normal. At $g=g_k$ put $s'=s-cb_g^\alpha$, which is in $[0,1]$ for all large $k$, and take $$y_k=(g+cq'(g)^\alpha,\ q(g)+b_gs'-c,\ s).$$ Its unique projection is $(g,q(g)+b_gs',s')$ by the second normal. The third coordinates of the centers coincide but those of their projections differ by $cb_g^\alpha$. As $|y_k-x|\le C_p(L_{k-1}+b_g)$, the difference quotient diverges for $p>3$. The image of the positive-measure parameter set has positive measure: the $(u,c)$ Jacobian determinant is $-[1+c\alpha q'(u)^{\alpha-1}q''(u)+q'(u)^{1+\alpha}]<-1$, so local diffeomorphism charts suffice. For $n>3$ take either example times $[-3,3]^{n-3}$ and use interior extra coordinates; minimization separates.

# AI Usage

OpenAI Dot developed the vertical-fiber estimate and the two Cantor-gap constructions, computed their distinct thresholds and checked the exact normal and closest-point formulas. No simulation or formal proof assistant was used.

# AI Reviewers

A separate OpenAI Dot mathematical review checked the source question, the endpoint little-$o$ argument, both examples including uniqueness and positive measure, and the distinctions from the previously known planar, Euclidean and nondegenerate-coordinate cases.





Asplund, E. 1973. “Differentiability of the Metric Projection in Finite Dimensional Metric Spaces.” *Proceedings of the American Mathematical Society* 38: 218–19. <https://doi.org/10.2307/2038801>.





Sjödin, Tord. 2018. “On Almost Everywhere Differentiability of the Metric Projection on Closed Sets in $l^p(\mathbb R^n)$, $2<p<\infty$.” *Czechoslovak Mathematical Journal* 68: 943–51. <https://doi.org/10.21136/CMJ.2018.0038-17>.





Zajíček, L. 1983. “On Differentiation of Metric Projections in Finite Dimensional Banach Spaces.” *Czechoslovak Mathematical Journal* 33: 325–36.




