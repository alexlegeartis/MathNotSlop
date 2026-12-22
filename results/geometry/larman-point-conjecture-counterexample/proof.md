# A Smooth Counterexample to the Larman-Point Conjecture (2023)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

## Original question

For a convex body $K\subset\mathbb R^n$, $n\ge3$, a Larman point $p\in\operatorname{int}K$ has a reflection in an $(n-2)$-plane in every hyperplane section through it. It is a revolution point if the reflecting plane can always be chosen to contain $p$. Conjecture 2 asks whether, if $K$ has a Larman point that is not a revolution point, “either $K$ is an ellipsoid or $K$ is a body of revolution.”

[Alfonseca, Cordier, Jerónimo-Castro and Morales-Amaya (2023), Conjecture 2, p. 3](https://arxiv.org/pdf/2307.09585v1#page=3); [revised interior-point formulation, arXiv v2 (2025), p. 3](https://arxiv.org/pdf/2307.09585v2#page=3); [journal article, 2024](https://doi.org/10.1515/advgeom-2024-0007).

**Theorem.** Let $a=x_1^2+x_2^2$, $b=x_3^2+x_4^2$, and $K=\{x\in\mathbb R^4:a+b+a^2\le1\}$. This centrally symmetric body has smooth boundary with positive principal curvatures. Every interior point is a Larman point; $p=(1,1,1,1)/8$ is not a revolution point, whereas $q=(1,0,0,0)/8$ is a noncentral revolution point. The body is neither an ellipsoid nor a body of revolution. The conjecture in its stated range $n\ge3$ is therefore false.

## Proof

Let $A=\operatorname{span}(e_1,e_2)$, $B=\operatorname{span}(e_3,e_4)$, and $F=a+b+a^2$. Its Hessian is at least $2I$ since $a^2$ is convex. On $F=1$ the gradient is nonzero, since $x\cdot\nabla F=2(a+b)+4a^2>0$. The second fundamental form of the level surface is $\nabla^2F/\|\nabla F\|$ restricted to the tangent space. This proves positive curvature and smoothness. The body is compact and centrally symmetric. Both specified points are interior: $F(p)=1/16+1/1024$ and $F(q)=1/64+1/4096$.

### Every hyperplane section has plane reflections

For an affine hyperplane $\Pi$ with direction $S$, both $A\cap S$ and $B\cap S$ have dimension at least one. Choose unit vectors $u_A,u_B$ in those intersections. The ambient linear reflections with these normals preserve $a,b$ and preserve $\Pi$ because their normals belong to $S$. They restrict to plane reflections within $\Pi$. This proves the Larman claim. For any section through $q\in A$, the reflection normal to $u_B$ fixes $q$, so $q$ is a noncentral revolution point.

### A section through $p$ has no reflecting plane through it

Put $\varepsilon=1/4$ and choose $\Pi=\{x_1+x_3=\varepsilon\}$, with coordinates $(s,y,z)=(x_1,x_2,x_4)$ of metric speeds squared $2,1,1$. The section is $P\le0$, where
$$P=z^2+(s^2+y^2)+(\varepsilon-s)^2+(s^2+y^2)^2-1.$$
Let $T$ be any plane reflection preserving the section. Divide $P\circ T$ by $P=z^2+C(s,y)$ as polynomials in $z$. The remainder $U(s,y)z+V(s,y)$ vanishes at both $z=\pm\sqrt{-C(s,y)}$ on the nonempty open set $C<0$, since both points are on the boundary and $T$ preserves the boundary. Thus $U=V=0$ identically. Both polynomials have total degree four, so $P\circ T=\gamma P$ with $\gamma\ne0$.

The top term is $Q^2$ with $Q=(\sqrt2s)^2/2+y^2$ in orthonormal coordinates $(\sqrt2s,y,z)$. For the orthogonal linear part $O$ of $T$, $(Q\circ O)^2=\gamma Q^2$. Nonnegativity and invariance of trace give $Q\circ O=Q$, hence $O$ preserves the three distinct eigenspaces of $Q$. The unique negative eigendirection of the reflection is a coordinate axis. Thus it changes just one variable $r$ by $r\mapsto2r_0-r$. For $r=s$ and $r=y$, equality of cubic coefficients gives $-8r_0=0$. For $r=z$, equality of linear coefficients also forces $r_0=0$. Negating $s$ changes the term $-2\varepsilon s$. The only reflections are therefore those in $y=0$ and $z=0$, neither containing $p$.

### Excluding both global shapes

All Euclidean symmetries fix the unique center $0$. The boundary radius $t$ in a unit direction $u$ satisfies $t^2+t^4\|P_Au\|^4=1$, where $P_A$ is the orthogonal projection onto $A$. Thus every symmetry preserves $\|P_Au\|^2$. Conversely $O(A)\times O(B)$ preserves $K$. A body of revolution would admit all rotations about a line through $0$: its perpendicular sections would be Euclidean balls centered on that line. For such rotations an invariant quadratic form is scalar on the three-dimensional orthogonal complement, with no mixed terms with the axis. This is inconsistent with multiplicities $2+2$ for the form $\|P_Au\|^2$. And an ellipsoid with the stated symmetries would have equation $c_Aa+c_Bb\le1$, while the boundary instead has $b=1-a-a^2$ on an interval.

## Related Work

The two orthogonal reflecting normals in each $\Pi$ produce a half-turn about a line in $\Pi$. Thus $K$ also refutes the proposed H(i) and H(ii) higher-dimensional variants for all hyperplane sections ([arXiv v2, pp. 2–3](https://arxiv.org/pdf/2307.09585v2#page=2)). H(iii), requiring sectional bodies of revolution, is not addressed.

The point $q$ refutes the literal higher-dimensional Theorem 1 of [arXiv v2, p. 3](https://arxiv.org/pdf/2307.09585v2#page=3). Its proof [p. 15](https://arxiv.org/pdf/2307.09585v2#page=15) asserts that if a reflecting plane $M$ is not perpendicular to a line $L$ through the marked point, its reflection changes $L\cap K$. It instead fixes $L$ pointwise if $L\subset M$, as in $L=q+\mathbb R e_2$, $\Gamma=\{x_1=1/8\}$, $M=\Gamma\cap\{x_3=0\}$. The journal abstract likewise states the higher-dimensional conclusion; the theorem number and proof reference here are to the checked preprint. The corresponding [v1 theorem, p. 4](https://arxiv.org/pdf/2307.09585v1#page=4) is in dimension three and is not contradicted. No conclusion in dimension three or on [Morales-Amaya's fixed-parallel-plane theorem](https://arxiv.org/pdf/2509.17326#page=3) is asserted.

## AI Usage

OpenAI Dot developed the quartic body, the reflection classification by polynomial division, and the exclusion of the two global shapes. The proof does not use a numerical or formal verification certificate.

## AI Reviewers

An independent OpenAI reviewer checked the primary statement and version scope, the classification of reflections, and the full geometric proof.
