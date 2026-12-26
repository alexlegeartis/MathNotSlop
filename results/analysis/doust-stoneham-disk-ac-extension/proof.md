# Proof

For a compact convex planar body $K$ translated to contain $0$ in its interior, let $p=h_{K^\circ}$ be the gauge and $r(z)=z/(1\vee p(z))$ the radial retraction. For $c>0$, the preimage of $n\cdot w>c$ is the intersection of $n\cdot z>c$ and the convex cone $n\cdot z>cp(z)$; likewise for weak inequalities. Since $p(z)\ge a|z|$, the cone is a pointed planar wedge, hence described by two homogeneous halfplanes. A degenerate ray is described by equality to its line, its ray sign forced by $n\cdot z\ge c>0$. The zero cone gives an empty preimage. Negative thresholds follow by complementation and reversal; zero thresholds keep their sign. Thus each halfplane preimage indicator has planar variation at most three.

For any source list $S$ and target line, crossings of $r(S)$ are bounded by one plus the curve variations of its two closed halfplane indicators, hence by $1+6\operatorname{vf}(S)\le7\operatorname{vf}(S)$. Therefore composition by $r$ is bounded on $BV$ with norm at most seven and preserves the supremum norm.

Let $L_j$ be polygons inscribed in the polar $L=K^\circ$ along its boundary with arc-length mesh at most $\epsilon_j\to0$. The support functions $p_j=h_{L_j}$ are continuous piecewise affine. At almost every direction the support maximum $q$ and minimum on $L$ and the maximizing sampled vertex $v$ are unique. On both boundary arcs from the maximum to minimum the linear functional is nonincreasing, by convexity of the line sections. Hence $v$ is one of the first samples along these two arcs, within $\epsilon_j$ of $q$. The support gradients satisfy $|\nabla p-\nabla p_j|\le\epsilon_j$ almost everywhere. Mollification gives the global Lipschitz bound for the difference; since both functions vanish at zero, their uniform and planar variation norms on each compact domain converge. Thus $p\in AC$.

The known max and reciprocal closure properties of $AC$ show that the coordinates of $r$ are in $AC$. Composition therefore maps coordinate polynomials into $AC$, and its boundedness in variation norm extends it to their closure. This proves the claimed extension.

A singleton extends by a constant. For a segment use its affine coordinate projection clipped to the coordinate interval. The Stieltjes variation measure of a continuous one-variable BV function bounds the composition's list variation by its one-dimensional variation times the variation factor: for each intermediate level, crossing count is at most that factor, except the finitely many list levels which have zero variation measure. Polynomial compositions are continuous piecewise polynomial, so closure gives the segment result.

See the note for the precise original question and literature context.

