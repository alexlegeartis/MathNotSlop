# No generous tetrahedron in three-dimensional Euclidean space (2021)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

A nondegenerate tetrahedron in three-dimensional Euclidean space is never generous. If every pair of points of a compact set belongs to a congruent copy of the tetrahedron contained in that set, the host is itself congruent to the tetrahedron. Diameter alignment reduces the possible copies to finitely many one-parameter families. A dimension argument forces every two host facets to share an edge; the host is then tetrahedral, and a boundary argument gives congruence. This resolves Question 4.5 of Fruchard, Yuan and Zamfirescu.

## The question

For a compact set $L\subset\mathbb R^3$, write $\mathcal G_L$ for the family of its congruent copies. A compact set $K$ with at least two points is $\mathcal G_L$-convex if every pair of its points belongs to some member of $\mathcal G_L$ contained in $K$. Fruchard, Yuan and Zamfirescu [1] call $L$ *generous* if such a $K$ exists that is not congruent to $L$. In the three-dimensional part of Section 4, [Question 4.5, p. 1276](https://journalofconvexanalysis.com/articles/jca28074/jca28074.pdf#page=12) asks:

> Is there any generous tetrahedron?

We show that there is none in $\mathbb R^3$.

**Theorem.** Let $L$ be a nondegenerate tetrahedron in $\mathbb R^3$. If a compact set $K\subset\mathbb R^3$ with at least two points is $\mathcal G_L$-convex, then $K$ is congruent to $L$.

## Proof

### 1. Vertices and diameters

Every pair of points in $K$ belongs to a convex subset of $K$, so $K$ is convex. It contains a copy of $L$, hence is full-dimensional. An extreme point of $K$ contained in a convex subset $T\subset K$ must be extreme in $T$. Given any two distinct extreme points of $K$, some copy $T$ of $L$ contains both. They are therefore vertices of $T$, and their distance is at least the shortest edge length of $L$. The extreme points of compact $K$ are positively separated and thus finite. By the finite-dimensional extreme-point representation theorem, $K$ is a convex polytope. This reduction is the one used in [1, Theorem 4.4].

Write $D=\operatorname{diam}K$. Every copy of $L$ contained in $K$ has diameter at most $D$, and some copy contains a pair attaining $D$. Thus $\operatorname{diam}L=D$, as in [1, Theorem 3.3]. Every endpoint of a diametral pair is extreme: if $x=ty+(1-t)z$, $y\ne z$, $0<t<1$, then for each $w\in K$ strict convexity of squared Euclidean distance gives

$$
|x-w|^2<t|y-w|^2+(1-t)|z-w|^2\le D^2.
$$

Fix an ordered diametral pair $p,q$ of $L$. Every admissible isometry sends it to an ordered diametral pair $a,b$ of vertices of $K$. There are finitely many possibilities for $a,b$. Once these are fixed, the remaining isometries form two one-parameter families, since the isometries fixing $a,b$ individually act as $O(2)$ on the perpendicular plane about the axis $\ell=ab$. One family consists of rotations about the axis, the other of a fixed reflection followed by such rotations. In each family, parameterized by $\theta\in[0,2\pi]$, the vertex positions vary smoothly and each of the two vertices off $\ell$ traces a nondegenerate circle perpendicular to $\ell$. We may ignore containment temporarily to describe these families.

### 2. Every two facets share an edge

Let $F,G$ be distinct facets of $K$, with supporting planes $H_F,H_G$. Suppose first the planes are nonparallel.

In any fixed placement family, at least one of the planes, say $H_F$ after possible interchange, is not perpendicular to the axis. The circle traversed by an off-axis vertex intersects $H_F$ in at most two points. Thus outside finitely many angles no off-axis vertex is in $H_F$. For a valid copy $T\subset K$, its intersection with a supporting plane is the convex hull of its vertices in that plane. Consequently, outside the exceptional angles, $T\cap F$ is contained in the line $\ell$, a set of zero area in $F$.

Exclude the corresponding trace from one facet for each of the finitely many placement families. The excluded pairs have zero product area in $F\times G$. On the remaining set, every covering placement must come from a finite list of exceptional orientations. Discard invalid copies. If a valid listed $T$ has $\dim(T\cap F)\le 1$ or $\dim(T\cap G)\le 1$, its contribution $(T\cap F)\times(T\cap G)$ also has zero product area. The product of relative interiors of $F,G$ has positive area in dimension four. It follows that some valid copy meets both supporting planes in two-dimensional faces. These are distinct triangular faces of the tetrahedron $T$; they share an edge. Therefore $F,G$ share an edge.

Now suppose the two supporting planes are parallel. They are disjoint, since distinct facets of a convex polytope cannot lie in the same supporting plane. Families whose axis is not perpendicular to these planes again contribute only a null set of pairs: the finite exceptional orientations cannot have two disjoint triangular faces.

In a family with axis perpendicular to both planes, the heights along the axis of all four vertices are constant. Let $I,J$ be the disjoint index sets of vertices lying on $H_F,H_G$. Empty index sets give no covering pairs. Otherwise all covered pairs from valid copies lie in the image of the map

$$
(\theta,s,t)\longmapsto
\left(\sum_{i\in I}s_i v_i(\theta),\;
\sum_{j\in J}t_j v_j(\theta)\right),
$$

defined on $[0,2\pi]\times\Delta^{|I|-1}\times\Delta^{|J|-1}$, where $\Delta^r$ is a standard barycentric simplex and $v_i(\theta)$ is the position of vertex $i$. The map is Lipschitz on this compact domain, whose dimension is

$$
1+(|I|-1)+(|J|-1)=|I|+|J|-1\le 3.
$$

Its image has zero four-dimensional measure in $H_F\times H_G$: cover the parameter domain by $O(\varepsilon^{-3})$ cubes of side $\varepsilon$ and their images by balls of four-dimensional volume $O(\varepsilon^4)$. Let $\varepsilon\to0$. The finitely many families together cover only a null set of pairs, contrary to $\mathcal G_L$-convexity. Hence parallel distinct facets are impossible.

Thus every two facets of $K$ share an edge. The dual graph of a convex three-polytope is a planar graph, drawn on its spherical boundary, with one vertex per facet and one edge per adjacent facet pair. Our dual graph is complete, hence has at most four vertices by planarity. A bounded full-dimensional three-polytope has at least four facets. With four facets it is a tetrahedron, for example by polarity about an interior point.

### 3. Equality of the tetrahedra

Write $K=\operatorname{conv}(v_1,v_2,v_3,v_4)$, and let $\lambda_1,\ldots,\lambda_4$ be its barycentric coordinate functions. Consider $F=\operatorname{conv}(v_1,v_2,v_3)$ and $G=\operatorname{conv}(v_2,v_3,v_4)$.

The nonparallel case of Step 2 gives a finite list of valid copies of $L$ and a finite union of proper line or point traces in $F$ or $G$. For each pair of relative-interior points avoiding those traces, at least one copy in the list contains the pair and meets both planes in triangular faces.

For each sufficiently small $\varepsilon>0$, choose points $x_\varepsilon\in\operatorname{relint}F$, $y_\varepsilon\in\operatorname{relint}G$ avoiding the traces and satisfying

$$
\begin{aligned}
\varepsilon<\lambda_2(x_\varepsilon)<2\varepsilon,\quad&
\varepsilon^2<\lambda_3(x_\varepsilon)<2\varepsilon^2,\\
\varepsilon<\lambda_3(y_\varepsilon)<2\varepsilon,\quad&
\varepsilon^2<\lambda_2(y_\varepsilon)<2\varepsilon^2.
\end{aligned}
$$

The bands define nonempty relatively open subsets of their respective faces, so the choices are possible. Then $x_\varepsilon\to v_1$ and $y_\varepsilon\to v_4$. Along a sequence tending to zero, some fixed valid copy $T$ from the finite list covers both points for infinitely many terms. By closedness $v_1,v_4\in T$, and by extremality they are vertices of $T$. The triangular sections of $T$ in $F$ and $G$ must consequently be

$$
T\cap F=\operatorname{conv}(v_1,w,z),\qquad
T\cap G=\operatorname{conv}(w,z,v_4)
$$

for the other two vertices $w,z\in[v_2,v_3]$.

For a point $x\in T\cap F$ with $\lambda_2(x)+\lambda_3(x)>0$ the ratio

$$
\frac{\lambda_3(x)}{\lambda_2(x)+\lambda_3(x)}
$$

belongs to the closed interval with endpoints $\lambda_3(w),\lambda_3(z)$: normalize the combined barycentric coefficient of $w,z$ in the displayed triangle. This ratio for $x_\varepsilon$ tends to zero, forcing $w=v_2$ or $z=v_2$. Likewise the ratio $\lambda_2(y_\varepsilon)/(\lambda_2(y_\varepsilon)+\lambda_3(y_\varepsilon))$ tends to zero and forces one of $w,z$ to equal $v_3$. Thus $\{w,z\}=\{v_2,v_3\}$, so $T=K$. Because $T$ is congruent to $L$, this proves the theorem. $\square$

## Related work

The notion of $\mathcal F$-convexity, selfishness and generosity comes from the work of Zamfirescu and collaborators. Yuan and Zamfirescu [2] and Yuan, Zamfirescu and Zhang [3] study selfishness using similar, rather than only congruent, copies. Fruchard, Yuan and Zamfirescu [1, Theorem 4.1] exclude generous planar triangles. Theorem 4.4 uses separated extreme points for a planar polygon in three dimensions; Theorem 3.3 establishes diameter equality; Theorem 5.4 uses diameter alignments to obtain finitely many admissible isometries in the plane. Our treatment of the remaining rotational parameter in three dimensions, the resulting facet restriction, and the final two boundary limits are the ingredients that settle the tetrahedron question.

The theorem concerns a tetrahedron in ambient $\mathbb R^3$ and every possible compact host there. It does not assert nongenerosity for a tetrahedron embedded in higher-dimensional space or address Question 4.6 on pentahedra.

## References

1. A. Fruchard, L. Yuan and T. Zamfirescu. [Generous Sets](https://doi.org/10.68381/jca28074). *Journal of Convex Analysis* 28(4) (2021), 1265–1280.
2. L. Yuan and T. Zamfirescu. Selfishness of convex bodies. *Journal of Nonlinear and Convex Analysis* 18 (2017), 525–534.
3. L. Yuan, T. Zamfirescu and Y. Zhang. [Selfishness of convex bodies and discrete point sets](https://doi.org/10.1016/j.ejc.2018.02.012). *European Journal of Combinatorics* 80 (2019), 416–431.

## AI Usage

OpenAI Dot developed the proof and exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original question, mathematical proof and related literature.
