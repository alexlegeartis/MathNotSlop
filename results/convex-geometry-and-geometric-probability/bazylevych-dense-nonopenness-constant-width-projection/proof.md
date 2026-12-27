> Question 2 on p. 228 of (Bazylevych 2006) asks whether, for every $n>m\ge2$, the points of non-openness of $\operatorname{pr}:\mathrm{cw}_d(\mathbb R^n)\to\mathrm{cw}(\mathbb R^m)$ are dense in $\mathrm{cw}_d(\mathbb R^n)$. Projection preserves $d$, and we prove this even relative to the target of fixed width $d$.
>
> [Original question](https://mathvisnyk.lnu.edu.ua/VLUsMath-66/VisnM-66-225.pdf#page=4)

# The projection theorem

For a Euclidean space $E$ and $d>0$ let $\mathcal W_d(E)$ denote the compact convex bodies of constant width $d$, with their Hausdorff metric. Let $M\subset\mathbb R^n$ be an $m$-plane, $n>m\ge2$, and write $\pi$ for orthogonal projection. It preserves constant width. We prove that the set of points where $$\pi:\mathcal W_d(\mathbb R^n)\longrightarrow \mathcal W_d(M)$$ is not open is dense. This is stronger than the literal target notation in Question 2, which omits the fixed-width subscript on the target.

# A local perturbation of the projected support points

Fix $A_0\in\mathcal W_d(\mathbb R^n)$ and $\varepsilon>0$. Smooth strongly convex width-$d$ bodies are dense: average the support function against a smooth rotation approximate identity, then Minkowski-average with a small positive coefficient of the radius-$d/2$ ball. These operations preserve width and ensure a strictly positive spherical curvature form $\nabla^2_S h+h I$. Start with the homogeneous support function $H$ of such a body within $\varepsilon/2$ of $A_0$.

Choose $u_0\in M\cap S^{n-1}$, and choose a unit vector $v\in M\cap u_0^\perp$ which is an eigenvector of the restriction of $D^2H(u_0)$ to $M\cap u_0^\perp$. Put $$L=\operatorname{span}(u_0,v),\quad W=M\cap L^\perp,\quad Z=M^\perp.$$ Choose a unit $z_1\in Z$. In the affine chart $u_0+tv+w+z$ with $w\in W,z\in Z$, put $${\cal H}(t,w,z)=H(u_0+tv+w+z),\quad
 g(t)=D_w{\cal H}(t,0,0),\quad \Delta(t)=g(t)-g(0).$$ The eigenvector property gives $g'(0)=0$, so for $|t|\le2b$ the function $\Delta$ and its first two derivatives are $O(b^2),O(b),O(1)$. Choose a smooth cutoff $\chi_b$ supported in the chart ball of radius $2b$ and equal to one on the ball of radius $b$. Replace the chart function by $${\cal H}_*={\cal H}-\chi_b\,w\cdot\Delta(t)
              +\kappa\chi_b\,t(z\cdot z_1).$$ Extend the change homogeneously on the chart's positive hemisphere, oddly to its antipodal image, and by zero outside these two patches. Its spherical $C^2$ norm is $O(b)+O(|\kappa|)$: before multiplying by the cutoff the first perturbation is $O(b^3)$, its first and second derivatives are $O(b^2)$ and $O(b)$; the second has the corresponding bounds $O(|\kappa|b^2),O(|\kappa|b),O(|\kappa|)$. Cutoff derivatives of order $j$ are $O(b^{-j})$. The homogeneous chart factors have bounded derivatives.

Choose $\kappa$ sufficiently small and distinct from $-\partial_t\partial_{z_1}{\cal H}(0,0,0)$, then choose $b$ sufficiently small. The perturbed curvature form remains positive and the Hausdorff change is less than $\varepsilon/2$. Oddness preserves $H_*(x)+H_*(-x)=d|x|$. A smooth homogeneous function with this positive curvature form is convex: its Euclidean Hessian is nonnegative off zero, and convexity on lines through zero follows from continuity and the width identity. Thus $H_*$ is a support function of a body $A\in\mathcal W_d(\mathbb R^n)$ within $\varepsilon$ of $A_0$.

Let $C=\pi A$ and $R=\operatorname{pr}_L C$. For $u(t)=(u_0+tv)/|u_0+tv|$, $|t|<b$, denote the corresponding support points by $p_A(u),p_C(u),p_R(u)$. Every Euclidean constant-width body of width $d$ has diameter $d$ and is strictly convex: two points of one support face and a point of the opposite face cannot all be at distances at most $d$ unless the first two coincide. Furthermore its antipodal support points satisfy $$p(u)-p(-u)=du.$$ The vector between the support points projects to length $d$ on $u$ and has length at most $d$, proving the identity.

The support point of $A$ is the homogeneous gradient; its orthogonal projections give the support points of $C,R$. In the small chart the $W$-gradient of the perturbed function at $(t,0,0)$ is $g(0)=w_0$, and its $Z$-gradient is $D_z{\cal H}(t,0,0)+\kappa t z_1$. The last function has a nonzero derivative in its $z_1$ component at zero. Choose $t_-<t_+$ in $(-b,b)$ with different $Z$-coordinates of the support points of $A$. On the closed normal arc $\Gamma=\{u(t):t_-\le t\le t_+\}$ and on its antipode we have $$p_C(u)=p_R(u)+w_0.
 \tag{1}$$ The antipodal identity above proves (1) on the opposite arc too.

# A finite diameter chain in each approximating projection

By the classical density of planar Reuleaux polygons (Blaschke 1915), explicitly recalled in (Bazylevych 2006, 227), choose Reuleaux polygons $R_j\subset L$ of width $d$ converging to $R$. Each has a finite pinching set $V_j$: every diameter has an endpoint in $V_j$. For each $q\in V_j$, the set of $u\in\Gamma$ for which $p_{R_j}(u)=q$ is a closed subinterval of $\Gamma$ or empty, being a normal cone intersected with this arc of length less than $\pi$. The same statement holds with $-u$. These finitely many intervals cover $\Gamma$, since $[p_{R_j}(u),p_{R_j}(-u)]$ is a diameter.

Partition $\Gamma$ at their endpoints. Every successive partition subinterval is contained in at least one of the pinching intervals: an interior point belongs to one and there is no interval endpoint in the interior. Consequently the antipodal diameter pairs at the two ends of the subinterval share a pinching vertex. The set $D_j$ of endpoints of all partition-endpoint diameters has connected diameter graph, and contains both support points $p_{R_j}(u(t_-))$ and $p_{R_j}(u(t_+))$.

Support points of $R_j$ converge uniformly to those of $R$ over the circle. Otherwise use convergent directions and a convergent subsequence of offending support points; Hausdorff convergence makes the limit a support point of $R$, necessarily the unique one. Set $F_j=D_j+w_0\subset M$. Its diameter is $d$, its diameter graph connected, and (1) shows $$\eta_j=\max_{x\in F_j}\operatorname{dist}(x,C)\to0.$$ In particular $F_j$ contains points $x_{j,\pm}\to p_C(u(t_\pm))$.

# Completion and obstruction to lifting

Choose $c+rB_M\subset C$ with $r>0$. For every $p\in C$, $|p-c|\le d-r$, as follows by comparing $p$ with the point of the inscribed ball in the opposite direction. Choose $\delta_j>0$ tending to zero, less than one for sufficiently large $j$, with $\delta_jr\ge\eta_j$. Put $$C'_j=(1-\delta_j)C+\delta_j c,\qquad U_j=C'_j\cup F_j .$$ For $q\in F_j$ choose $p\in C$ with $|q-p|\le\eta_j$. Then for $y\in C$, $$|q-[(1-\delta_j)y+\delta_jc]|
 \le\eta_j+(1-\delta_j)|p-y|+\delta_j|p-c|
 \le d+\eta_j-\delta_jr\le d.$$ Each of the two subsets has diameter at most $d$, and $F_j$ has a diameter of length $d$. Thus $U_j$ has diameter $d$. The classical Euclidean diameter-completion theorem (see (Eggleston 1965)) yields $C_j\in\mathcal W_d(M)$ containing $U_j$. Every such completion converges to $C$. Indeed $C'_j\subset C_j$ and the width identities give, for unit $u\in M$, $$h_C(u)-\delta_j(h_C(u)-c\cdot u)\le h_{C_j}(u)
 \le h_C(u)+\delta_j(h_C(-u)+c\cdot u).$$ The error is at most $\delta_jd$ uniformly.

If $\pi$ were open at $A$, from $C_j\to C=\pi A$ one could choose lifts $A_j\in\mathcal W_d(\mathbb R^n)$ with $\pi A_j=C_j$ and $A_j\to A$ (choose lifts in successively smaller neighborhoods). But any length-$d$ diameter pair $x,y$ of the connected graph $F_j\subset C_j$ forces all its lifts $x',y'$ to have equal $Z$-coordinate: $$d^2\ge |x'-y'|^2=d^2+|\operatorname{pr}_Z(x'-y')|^2 .$$ As each vertex has such a neighbor, its fiber is a singleton, and the graph gives a common exterior coordinate for the entire chain. In particular the lifts of $x_{j,-},x_{j,+}$ have the same $Z$-coordinate. Hausdorff convergence and uniqueness of the support point of $A$ in each of the directions $u(t_\pm)$ imply that these lifts converge to $p_A(u(t_-))$ and $p_A(u(t_+))$: every limit point belongs to $A$, projects to the indicated support point of $C$, and hence attains the corresponding support value. These limits had different $Z$-coordinates by construction, a contradiction.

Thus $\pi$ is not open at $A$. Since $A$ was constructed within arbitrary $\varepsilon$ of arbitrary $A_0$, the non-openness points are dense.

# Related Work

The original paper's Theorems 1--2 already handle the target dimension two using Reuleaux approximations and the obstruction from unequal exterior coordinates (Bazylevych 2006). The earlier work (Bazylevych and Zarichnyi 2006) discusses non-openness, not the general dense set asked for here. We do not rely on its example. Our extension uses the local support-gradient perturbation to arrange the planar chain in a projection of arbitrary dimension, and retains that chain through diameter completion. No statement about Question 1, all non-openness points, or normed-space analogues is made.

# AI Usage {#ai-usage .unnumbered}

The mathematical construction and proof were developed by OpenAI Dot in the SLOP autonomous research workflow. The primary-source comparison and priority screens used AI-assisted retrieval. The proof is not Lean-formalized. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review and root mathematical/source audit passed (27 December 2026). No human peer review is claimed.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale (Kravatskiy and Oseledets 2026).

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-bazylevych2006 .csl-entry}
Bazylevych, Lidiya. 2006. "Openness Points of the Projection Map of Convex Bodies of Constant Width." *Visnyk Lviv Univ., Ser. Mech.-Math.* 66: 225--29. <https://mathvisnyk.lnu.edu.ua/VLUsMath-66/VisnM-66-225.pdf>.
:::

::: {#ref-bazylevychzarichnyi2006 .csl-entry}
Bazylevych, Lidiya, and Mykhailo Zarichnyi. 2006. "On Convex Bodies of Constant Width." *Topology and Its Applications* 153: 1699--1704. <https://doi.org/10.1016/j.topol.2004.08.025>.
:::

::: {#ref-blaschke1915 .csl-entry}
Blaschke, Wilhelm. 1915. "Konvexe Bereiche Gegebener Konstanter Breite Und Kleinsten Inhalts." *Mathematische Annalen* 76: 504--13. <https://doi.org/10.1007/BF01458221>.
:::

::: {#ref-eggleston1965 .csl-entry}
Eggleston, H. G. 1965. "Sets of Constant Width in Finite Dimensional Banach Spaces." *Israel Journal of Mathematics* 3: 163--72. <https://doi.org/10.1007/BF02759749>.
:::

::: {#ref-kravatskiy2026slop .csl-entry}
Kravatskiy, Alexey, and Ivan Oseledets. 2026. "SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale." <https://mathnotslop.github.io/overview/>.
:::
:::
