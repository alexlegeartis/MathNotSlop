# The question and the cut statistic

In Definition 8.2 of (Bárány and Domokos 2024), one chooses a uniform normal on the sphere and then a uniform offset between the two supporting planes in that direction. A three-dimensional convex polytope is *critical* if the mean number of vertices of the two pieces, averaged over this experiment, equals the original vertex count $V$. In (Bárány and Domokos 2024, sec. 8.2.3, p. 136), after discussing their centrally symmetric result, the authors write of parallelepipeds: *Perhaps they are the only critical polytopes.* This question appears in the 2023 preprint (Bárány and Domokos 2023, 13) as well.

For a nonzero normal $z$ let $w_P(z)=\max_{x\in P}z\cdot x-
\min_{x\in P}z\cdot x$, and write $A(P,z)$ for the mean number of vertices of a section over the stated offset interval. The section vertices at a non-vertex offset correspond to the edges crossing that level, so $$A(P,z)=\frac{\sum_{[a,b]\in E(P)} |z\cdot(a-b)|}{w_P(z)}.
 \label{eq:cross}$$ This holds even in exceptional directions, since there are still only finitely many vertex offsets. For a cut with $k$ section vertices the mean vertex count of the pieces is $V/2+k$: each old vertex belongs to one piece and each section vertex to both. Thus criticality means that the spherical mean of $A(P,z)$ equals $V/2$.

# The prism counterexample and affine adjustment

Let $Q$ be a convex $m$-gon and $P=Q\times[0,h]$. For a normal $(u,v)\in\mathbb R^2\times\mathbb R$, $$A(P,(u,v))=
 \frac{4w_Q(u)+m h|v|}{w_Q(u)+h|v|}.$$ Each base cycle contributes $2w_Q(u)$ to the numerator in <a href="#eq:cross" data-reference-type="eqref" data-reference="eq:cross">[eq:cross]</a>, from its two monotone chains. The $m$ vertical edges contribute $m h|v|$, and the widths add. With $m=4$, $A\equiv4=V/2$. Taking $Q$ to be a non-parallelogram quadrilateral gives a critical non-parallelepiped even for each direction separately.

The affine class of any $P$ has a critical representative if and only if either $A(P,\cdot)\equiv V/2$ or $$\min_z A(P,z)<V/2<\max_z A(P,z).
 \label{eq:criterion}$$ Indeed $A(TP,z)=A(P,T^Tz)$ for invertible $T$, by <a href="#eq:cross" data-reference-type="eqref" data-reference="eq:cross">[eq:cross]</a>. The transformation of the sphere of directions is a homeomorphism with full-support pushforward of uniform measure. Hence if $A$ lies on one side of the target and differs from it somewhere, its transformed integral is strictly on that side. Conversely take a unit direction $e$ and enlarge only that direction by a factor $s\to\infty$. For almost every $z$, the transformed direction tends to $e$ or $-e$. Since $A$ is even, continuous and bounded on the sphere, the spherical average tends to $A(P,e)$ by dominated convergence. Under <a href="#eq:criterion" data-reference-type="eqref" data-reference="eq:criterion">[eq:criterion]</a>, two finite positive-definite stretches therefore give averages on opposite sides. The straight path between them remains positive definite and its averages vary continuously, giving the desired representative.

# The exact vertex counts



**Theorem 1**. *There is a critical convex three-dimensional polytope with $V$ vertices exactly for the integers $V\ge7$. Each such count is attainable by a non-prism.*



Every non-vertex section between the extremes has at least three vertices. Moreover choose a supporting plane whose exposed face is one edge $[a,b]$. For normals near its normal, both $a,b$ still lie strictly above all remaining vertices. Offsets in the gap cut off just $a,b$ and cross $\deg a+\deg b-2\ge4$ edges. Therefore $A>3$ on an open set of directions, and its spherical mean is strictly greater than three. At criticality this yields $V>6$.

For $V=7$, cap a triangular prism $Q\times[-1,0]$ by the point $(0,1)$ with $0\in\operatorname{int}Q$. Horizontal sections are triangles both in the prism and in its cap: above the joint they are homothetic copies of the top triangle. This follows by joining the apex to the top triangle; other lines from the apex to lower points meet the top level inside $Q$. There are seven vertices, two triangle cycles, three prism connectors and three cap spokes. Thus $A(P,e_3)=3$, whereas for a nonzero horizontal $u$, $$A(P,(u,0))=4+
 \frac{\sum_{q_i\in\operatorname{vert}Q}|u\cdot q_i|}{w_Q(u)}>4 .$$ This straddles $7/2$. For $V=8$ cap both triangular bases with opposite vertical apices over the interior point $0$. The vertical statistic remains three, and the extra positive term in the horizontal statistic doubles, so the two values straddle four. In both cases the vertices of a capped triangular base have degree four, ruling out a prism, and <a href="#eq:criterion" data-reference-type="eqref" data-reference="eq:criterion">[eq:criterion]</a> gives a critical affine representative.

For $V\ge9$, let $m=V-2$ and take a bipyramid over a planar $m$-gon $Q$ with the origin interior and vertices $(1,0),(-1,0)$, all remaining vertices having first coordinate $|x_i|\le\varepsilon$, where $0<\varepsilon<\min\{1,(V/2-4)/(m-2)\}$. For example choose the remaining vertices on the two arcs $y=\pm(1-x^2)$, at least one per arc, with first coordinates in $(-\varepsilon,\varepsilon)$. Strict concavity and convexity give the desired polygonal chains. Place the poles at $(0,\pm1)$ in planar/vertical coordinates. The edge set consists of the equatorial cycle and the $2m$ spokes; each pole has degree $m>3$, ruling out a prism. In the vertical direction only spokes contribute, giving $A(P,e_3)=m$; in direction $e_1$ the cycle contributes four and the spokes contribute $2\sum_i |x_i|$. Thus $$A(P,e_1)=2+\sum_i |x_i|
 \le 4+(m-2)\varepsilon<V/2<m=A(P,e_3).$$ The affine adjustment applies at every such $V$.

#### Scope.

The conclusions concern the first cut under Definition 8.2. They do not classify all critical shapes or predict limits for repeated fragmentation. The paper’s example of a non-zonotope with constant statistic four (Bárány and Domokos 2024, Example 5.3) has ten vertices, so it is not itself critical.

# AI Usage

OpenAI Dot developed the prism counterexample, the affine stretching criterion, and the capped-prism and bipyramid constructions giving every admissible count. No computer search or formal kernel replay was used.

# AI Reviewers

An independent OpenAI reviewer checked the source’s random-cut convention, the crossing formula and strict lower bound, the affine limits, and the vertex and edge counts of the constructions.





Bárány, Imre, and Gábor Domokos. 2023. “Same Average in Every Direction.” <https://arxiv.org/abs/2310.18960v1>.





———. 2024. “Same Average in Every Direction.” *Bulletin Mathématique de La Société Des Sciences Mathématiques de Roumanie* 67 (115) (2): 125–38. <https://real.mtak.hu/212572/1/articol_1.pdf>.




