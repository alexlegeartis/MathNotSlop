# The question

Take $1\le q\le n-2$ and $q+1$ independent offsets $x_0,\ldots,x_q$ in an affine $q$-plane. Let $L$ be its linear orthogonal complement, $m=n-q$, and choose nonempty compact convex sets $K_i\subset E_i=x_i+L$. For $K=\operatorname{conv}\bigcup_i K_i$, let $\mathcal A$ consist of $\operatorname{aff}(H\cap K)$ as $H$ runs over supporting hyperplanes with each $H\cap K_i$ a singleton. In [§2, p. 105](https://www.tha.de/~glasauer/publ/geomded.pdf#page=5), Glasauer (Glasauer 1997) asks whether the family can be covered, at every sufficiently small $\epsilon>0$, by $O(\epsilon^{-(m-1)})$ subsets of diameter $\epsilon$ in the affine Grassmannian.



**Theorem 1**. *The proposed covering bound holds for all choices of the sets if $m=2$, and fails for every $m\ge3$ and $q\ge1$. In the latter case, the $K_i$ may all be relative outer parallel bodies; $\mathcal A$ then contains a compact family of Hausdorff dimension at least $1+(q+1)(m-2)$.*



# Common support directions

Translate the offset plane to $P=L^\perp$. Write the normal of $H$ as $(\beta,u)\in P\oplus L$. The $L$-component $u$ cannot vanish: meeting every $E_i$ would force $\beta\cdot x_i$ to be constant and thus $\beta=0$. Conversely, if a nonzero $u\in L$ exposes a unique point $p_i$ in every $K_i-x_i$, solve the $q+1$ independent affine interpolation equations $$\beta\cdot x_i+h_{K_i-x_i}(u)=c$$ for $(\beta,c)$. This hyperplane supports all the bodies on the same side, so it exposes exactly $\operatorname{conv}\{x_i+p_i\}_{i=0}^q$ on $K$. Its affine span is the graph of the unique affine map $P\to L$ sending $x_i$ to $p_i$. Evaluation at the offsets is the inverse graph chart. On bounded compact tuple sets this chart is bi-Lipschitz for any smooth Riemannian distance: derivatives of the chart and inverse are bounded on compact neighborhoods, and pairs separated by a fixed distance are controlled by compactness.

If $m=2$, the support-point function of each planar set, wherever the support point is unique, has bounded variation over a full turn of the normal. For example, approximate its support function by smooth angular convolutions plus a small positive constant. The resulting positive-curvature curves have uniformly bounded perimeters, and support points converge at every direction of unique support. The variation bound passes to each finite ordered list of directions, including for degenerate planar sets. Thus the tuple, and also its graph-chart image, has bounded variation. Sort any finite $\epsilon/2$-separated family by its normal angles and sum the distances of consecutive points. Its size is $O(\epsilon^{-1})$. A maximal separated family supplies a diameter-$\epsilon$ cover, which is the required bound.

# A rough graph of simultaneous support points

Let $r=(q+1)(m-2)$. We first build $g:[0,1]\to[0,1]^r$ whose graph has Hausdorff dimension $r+1$. At step $k$ of a binary Cantor construction, keep two endpoint intervals of length $\ell_k=2^{-k}/(k+1)$ in each parent. The smallest gap between step-$k$ intervals is $d_k=\ell_{k-1}-2\ell_k=2^{-(k-1)}/[k(k+1)]$. Write $(\xi_j)$ for a point’s binary address, and set on the Cantor set $$g_a(t)=\sum_{h=1}^\infty 2^{-h}\xi_{((h-1)r+a)^2}(t),\qquad 1\le a\le r.$$ Uniform convergence gives continuity there, and linear interpolation across gaps gives a continuous extension.

Put independent fair bits on the addresses and push this measure onto the graph. For a radius-$\epsilon$ ball, choose $k$ so that $d_{k+1}\le2\epsilon<d_k$. The projection to the $t$-axis meets at most one step-$k$ interval, of mass $2^{-k}$. Given its address prefix, the $g$-coordinates are uniform on one dyadic box of volume $2^{-\lfloor\sqrt k\rfloor}$: precisely $\lfloor\sqrt k\rfloor$ of their initial binary digits have been fixed. The ball’s mass is therefore at most $$2^{-k+\lfloor\sqrt k\rfloor}(2\epsilon)^r.$$ Since $-\log\epsilon=k\log2+O(\log k)$, this is $O_\eta(\epsilon^{r+1-\eta})$ for every $\eta>0$. The mass distribution principle yields the asserted dimension.

Split $g$ into $q+1$ blocks $g_i\in\mathbb R^{m-2}$. In $\mathbb R^m=L$, let $C_i$ be the convex hull of $$p_i(t)=(t,g_i(t),-t^2/2),\qquad 0\le t\le1,$$ and the radius-$1/4$ ball centered at $(0,0,-2)$. In direction $u_t=(t,0,1)$, the curve’s support value is $ts-s^2/2$, uniquely maximized at $s=t$; the additional ball gives a strictly negative support value. For any fixed $\delta>0$, use $K_i=x_i+C_i+\delta B_L$. Its support point relative to $x_i$ is $p_i(t)+\delta u_t/\|u_t\|$. The middle coordinates recover $g_i(t)$ exactly, and $t$ is a Lipschitz function of the first coordinate $t+\delta t/\sqrt{1+t^2}$. Evaluating the affine planes as in the graph chart gives a Lipschitz projection of this compact family onto the graph of $g$. Hence its Hausdorff dimension is at least $r+1>m-1$. The proposed covering estimate would imply finite $(m-1)$-dimensional Hausdorff measure, a contradiction.

# Relation to the kinematic problem

The covering question is separate from Glasauer’s normal-cone transversality conjecture in the same section. Schneider (Schneider 1999) proved that conjecture, as Glasauer himself records in his later paper (Glasauer 1999). Neither result is contradicted by the examples here. Targeted searches located no earlier answer to the specific covering question, but the full text of Schneider’s 1999 paper was not available for this check.

# AI Usage

OpenAI Dot developed the support-plane chart reduction, the planar bounded-variation argument and the parabolic exposing construction with sparse Cantor digits.

# AI Reviewers

A separate OpenAI review checked the exact original question, the affine chart and common-normal argument, the planar variation estimate, and the full-dimensional parallel-body counterexamples with their covering bounds.





Glasauer, Stefan. 1997. “A Generalization of Intersection Formulae of Integral Geometry.” *Geometriae Dedicata* 68 (1): 101–21. <https://doi.org/10.1023/A:1004976306108>.





———. 1999. “Kinematic Formulae for Support Measures of Convex Bodies.” *Contributions to Algebra and Geometry* 40 (1): 113–24. <https://www.tha.de/~glasauer/publ/algeom.pdf>.





Schneider, Rolf. 1999. “Convex Bodies in Exceptional Relative Positions.” *Journal of the London Mathematical Society* 60 (2): 617–29. <https://doi.org/10.1112/S0024610799007978>.




