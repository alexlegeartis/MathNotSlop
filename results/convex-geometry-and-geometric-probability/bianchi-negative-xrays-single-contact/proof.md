## Question

For a point $p$ outside a compact convex body $K$ and a unit vector $u$, define $$X_{-1,p}K(u)=\int_{\mathbb R}1_K(p+tu)|t|^{-2}\,dt.$$ Bianchi (Bianchi 2009), Remark 4.2 (p. 71), conjectured that his uniqueness theorem for two external sources extends to arbitrary convex bodies

> if $l$ supports $K$ at a single point.

Here $l$ is the line through the two sources. His Theorem 1.8 handles the nonunique support-segment case by a projective image of unbounded convex sets with parallel X-rays. We show that the single-point condition does not suffice either.

## Staircase construction

::: theorem
**Theorem 1**. *For any $d\ge2$ and distinct sources $p_1,p_2\in\mathbb R^d$, there are different full-dimensional compact convex bodies $K^+,K^-$ avoiding the sources, with identical order-minus-one X-rays at both sources and with a common supporting hyperplane meeting each body only at $(p_1+p_2)/2$.*
:::

Set $a_i=i(i-1)/2$, $o_i=(a_i,a_{i+1})$, and let $\psi$ exchange the coordinates. The chain through $o_i$ is the graph of an increasing concave piecewise-linear function $G$ with slopes $\alpha_i=(i+1)/i$ and $G(X)/X\to1$. Put $$L=\{X,Y\ge0:\ Y\le G(X),\ X\le G(Y),\ X+Y\ge1\}.$$ It is closed, convex and full-dimensional, bounded by the two chains and the middle segment $[o_1,\psi o_1]$. Fix $h=1/10$ and put $$h_i=h/i,\quad \mu_i=(1+h)/2-h/i,\quad
q_i=(1-\mu_i)o_i+\mu_i o_{i+1}+h_i(0,1).$$ Define $T_i=\operatorname{conv}(o_i,q_i,o_{i+1})$ for $i\ge1$, and $T_0=\operatorname{conv}(o_1,(\mu_1,\mu_1),\psi o_1)$. Add the caps $$H^+=L\cup T_0\cup\!\bigcup_{i\ge1\ \mathrm{even}}(T_i\cup\psi T_i),
\qquad
H^-=L\cup\!\bigcup_{i\ge1\ \mathrm{odd}}(T_i\cup\psi T_i).$$ Each triangle meets $L$ along exactly its base; upper and lower caps are on opposite sides of the diagonal and the middle cap is below $X+Y=1$. Interiors are disjoint and the family is locally finite.

On an upper edge selected for a cap the two new slopes are $\alpha_i+h/(\mu_i i^2)$ and $\alpha_i-h/((1-\mu_i)i^2)$. Since $0.45\le\mu_i<0.55$, both modifications have magnitude below $3h/i^2$. The original successive gap is $1/[i(i+1)]$; consecutive edges are never both selected, so the modified slopes remain decreasing, all greater than one. Write $G_\pm$ for the resulting increasing concave upper functions. The reflected lower chains are given by $X\le G_\pm(Y)$. At the middle, the lower bound $Y\ge c_\pm(X)$ uses the graph of the segment $1-X$ or the two segments through $(\mu_1,\mu_1)$, respectively, for $0\le X\le1$, extended by zero for $X\ge1$. In both cases $c_\pm$ is convex. Hence $$H^\pm=\{X,Y\ge0:\ Y\le G_\pm(X),\ X\le G_\pm(Y),\ Y\ge c_\pm(X)\},$$ proving closedness and convexity. The sets differ because the middle apex is in $H^+$ only. They lie in $X+Y\ge1-h$, and $G_\pm(X)/X\to1$. Therefore along any unbounded sequence in either set, $X,Y\to\infty$ and $Y/X\to1$ (use both upper inequalities). Both contain the diagonal ray from $(1,1)$.

## Matching parallel X-rays

Pair $T_i$ with $\psi T_{i+1}$ for each $i\ge1$, and pair $T_0$ with $\psi T_1$. These match opposite parity. In the first pairing the two base endpoint heights agree by $Y(o_j)=X(o_{j+1})$. The two apex heights agree by $$\mu_{i+1}-\mu_i=h/[i(i+1)],\quad
Y(q_i)=a_{i+1}+\mu_i(i+1)+h/i.$$ Both apex heights are strictly between the base heights. The horizontal chords through the apices have lengths $h_i/\alpha_i=h/(i+1)$ and $h_{i+1}$, respectively. A triangular horizontal chord profile is a piecewise-linear tent determined by the endpoint heights and the apex height and chord length. It follows that the paired chord profiles agree at every height. The middle pairing has base heights $0,1$ and apex height $\mu_1$ with chord length $1-2\mu_1=h=h_1$. All pairings exhaust the caps. On a horizontal line the sum of cap lengths is finite, and overlaps along the nonhorizontal bases have zero length. Adding to the same common region $L$ gives identical horizontal chord profiles of $H^+,H^-$. By reflection they also have identical vertical profiles. This cap-matching mechanism is Bianchi's; the essential change is the staircase with slopes tending to one.

## Projective compactification

Work in $\mathbb R^d$ with coordinates $(X,Y,Z)$, $Z\in\mathbb R^{d-2}$, and fix a bounded full-dimensional closed box $B$ in the final coordinates (a singleton when $d=2$). Set $$K^\pm=\overline{\left\{\left(\frac Y{X+Y},\frac1{X+Y},\frac Z{X+Y}\right):
 (X,Y)\in H^\pm,\ Z\in B\right\}}.$$ This inverse projective map is nonsingular on $X+Y>0$ and preserves convexity there; the images are bounded since $X+Y\ge1-h$. Thus the closures are compact convex bodies with nonempty interior. Relative closedness at $y>0$ follows by continuity of the direct inverse. At $y\to0$ the asymptotic diagonal ratio and bounded $Z$ force the sole limit $(1/2,0,0)$. It is attained in the closure, so $y=0$ supports both bodies exactly at that midpoint. They differ by invertibility in $y>0$.

For $p_1=(0,0,0)$ and $p_2=(1,0,0)$, take a unit direction $(a,b,c)$ with $b>0$ (the ray sign can be reversed). The direct projective map $(x,y,z)\mapsto((1-x)/y,x/y,z/y)$ sends the positive ray from $p_1$ to $$(1/(bt)-a/b,a/b,c/b).$$ The absolute derivative of the variable coordinate with respect to $t$ is $1/(bt^2)$, so the weighted ray integral is $b$ times the horizontal chord length in $H^\pm\times B$. The positive ray from $p_2$ maps to $(-a/b,1/(bt)+a/b,c/b)$, giving the corresponding vertical chord length. The profiles agree. For $b=0$ the ray lies in the supporting hyperplane and meets the bodies at most at one point, so the integral is zero. This proves the desired equalities at normalized sources, and similarity gives arbitrary distinct sources.

## Related work and scope

Bianchi's earlier construction in Theorem 1.8 uses slopes tending to two, leading to a nondegenerate support segment. The present change of staircase and recession direction gives exactly one contact point, as required in his Remark 4.2. The source's other source-count problems are not addressed. The example does not contradict uniqueness under the weighted-integrability or local-polyhedral hypotheses discussed by Bianchi.

## AI Usage {#ai-usage .unnumbered}

OpenAI Dot discovered the modified slope sequence and checked the exact parity matching, closure, convexity and projective limit. The prior construction is explicitly credited; targeted literature checks found no earlier exact solution of the single-point conjecture.

## AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot reviewer independently checked the source statement, all chord profiles, convexity, compactification and weighted ray identities. No human or proof-assistant verification is claimed.

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-bianchi .csl-entry}
Bianchi, Gabriele. 2009. "Geometric Tomography of Convex Cones." *Discrete and Computational Geometry* 41: 61--76. <https://doi.org/10.1007/s00454-008-9061-2>.
:::

::: {#ref-kravatskiy2026slop .csl-entry}
Kravatskiy, Alexey, and Ivan Oseledets. 2026. "SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale." <https://mathnotslop.github.io/overview/>.
:::
:::
