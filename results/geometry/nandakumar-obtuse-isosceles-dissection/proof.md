# Question

Nandakumar [@mo] asks whether all polygons can be dissected into obtuse isosceles triangles and how to minimize their number. The post's parenthetical angle inequality is reversed relative to the title and repeated question. We address the intended strict obtuse condition, i.e. an angle greater than $90^\circ$. The public answer treats the separately posed non-isosceles version. We permit T-junctions, with disjoint interiors and full coverage.

# Construction

Triangulate the polygon into nondegenerate triangles $S$. For each, let $D,r,\ell$ be its diameter, inradius and shortest side, and put $\delta=r\ell/(2D^2)$. Choose $Y$ within distance $r/2$ of the incenter and join it to the vertices. Each angle of the resulting three triangles is at least $\delta$: for a side $AB$ the sines of the endpoint angles are at least $r/(2D)$, and $$\sin\angle AYB=\frac{|AB|\operatorname{dist}(Y,AB)}{|AY||BY|}\ge\delta.$$ Choose $Y$ so none of the nine child angles is a dyadic rational multiple of $\pi$. Every excluded angle at an old vertex restricts $Y$ to a ray; an excluded subtended angle restricts it to circular arcs. Their countable union has planar measure zero.

In each child drop the altitude from its largest angle. The two opposite-side endpoint angles are acute, at least $\delta$ and at most $\pi/2-\delta/2$ since neither exceeds the largest angle and the third angle is at least $\delta$. Both resulting right triangles have acute angles at least $\delta/2$. Joining their right vertices to hypotenuse midpoints yields isosceles triangles with apex angles twice the acute angles. These apices are at least $\delta$ and not dyadic rational multiples of $\pi$.

For an acute isosceles triangle with apex $a<\pi/2$, join the interior circumcenter to the three vertices. The three triangles thereby formed have apex angles $\pi-a,\pi-a,2a$. The first two are strictly obtuse; only the last may need refinement. Repeated doubling never hits $\pi/2$ and terminates after at most $\lceil\log_2((\pi/2)/\delta)\rceil$ steps. There are at most twelve initial isosceles pieces per $S$, and at most two extra pieces per doubling step. Thus the number in the final dissection is $$O\left(\sum_S \left[1+\log\frac{D_S^2}{r_S\ell_S}\right]\right).$$ The first altitude and hypotenuse-midpoint construction is classical; cf. the poster's 2019 discussion [@blog] on isosceles partitions. The recursive circumcenter construction ensures strict obtuseness.

# Sharp order for thin triangles

Let $T_\varepsilon=\{(x,y):0\le x\le1,\ 0\le y\le\varepsilon x\}$ for $0<\varepsilon<1$. For any tile $U$ write $w_U(x)$ for its vertical section length, and define $$Q(U)=\frac1\varepsilon\int_0^{1-\varepsilon}\frac{w_U(x)}{1-x}\,dx .$$ By additivity almost everywhere, the total charge for the host is $\log(1/\varepsilon)-1+\varepsilon$.

Every strictly obtuse isosceles tile has charge at most four. First $w_U\le\varepsilon$. If its horizontal span $L\le2\varepsilon$, then $Q(U)\le2$ since $1-x\ge\varepsilon$ on the integration interval. Otherwise let $B_1,B_2$ be the endpoints of the base and $A$ the obtuse apex. Its altitude $h<|B_2-B_1|/2$ by strict obtuseness. The horizontal displacement of $A$ from the base midpoint is at most $h|B_{2,y}-B_{1,y}|/|B_2-B_1|\le\varepsilon/2$. The base horizontal span exceeds $\varepsilon$ (otherwise the full span is at most $3\varepsilon/2$); thus $A$ lies strictly between the base horizontal endpoints, which realize span $L$. If $M$ is the right endpoint, then $M-A_x\ge L/2-\varepsilon/2>L/4$. The section length on $[A_x,M]$ is affine, zero at $M$ and at most $\varepsilon$ at $A_x$. Hence $$w_U(x)\le4\varepsilon(M-x)/L$$ throughout the footprint, also on its left part where the right-hand side exceeds $\varepsilon$. Since $M\le1$, integration gives $Q(U)\le4$. Every dissection therefore needs at least $(\log(1/\varepsilon)-1+\varepsilon)/4$ tiles. Conversely $D\le\sqrt2$, $\ell=\varepsilon$, and $r\ge\varepsilon/4$ for $T_\varepsilon$, so the previous construction uses $O(\log(1/\varepsilon))$ pieces. The matching order is $\Theta(\log(1/\varepsilon))$; no bound solely in the number of sides is possible.

# Finite exact minimization

For algebraic vertices, feasibility with $k$ triangles is expressible over the real closed field of real algebraic numbers. Introduce their vertex coordinates, impose nondegenerate triangles with two equal adjacent side lengths and negative dot product of those legs (allow any apex label), containment in the polygon through a fixed triangulation, disjoint interiors and equality of the total areas. Full coverage follows: a missing point has an open neighborhood outside the finite closed union, intersecting the polygon's interior in positive area. Conversely every dissection meets these conditions. Quantifier elimination decides feasibility and can produce algebraic witnesses. Test $k$ in increasing order until the first feasible value; the existence proof guarantees termination. For arbitrary real parameters exact sign access is needed. No efficiency or bit-complexity claim is made.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot's research agent developed the recursive construction, the lower-bound charge argument and the exact minimization formulation, and drafted the proof. No computational or formal verification is claimed.

# AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot review checked the entire construction, the angle avoidance and termination, the charge estimate and the primary question and priority scope.

Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale.
