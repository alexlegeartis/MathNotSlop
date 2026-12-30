# Noninjective Wachspress maps between convex octahedra (2023)

Alexey Kravatskiy, 30 December 2026

Research led by OpenAI Dot

## Original question

Martin Winter, [*Rigidity, Tensegrity and Reconstruction of Polytopes under Metric Constraints*](https://arxiv.org/pdf/2302.14194v1#page=25), February 2023, §5.7, asks the following for combinatorially equivalent convex polytopes.

> **Conjecture 5.11.** The Wachspress map $\phi:P\to Q$ is injective.

The [journal article](https://doi.org/10.1093/imrn/rnad298), IMRN 2024(9), 7721–7747, retains this question. The source's Definition 4.2 specifies the map using Wachspress coordinates of points of the source polytope and the corresponding vertices of the target. The two-dimensional result of [Floater–Kosinka](https://doi.org/10.1007/s10444-008-9098-z) is positive. The following counterexample refutes the assertion in every dimension at least three. In the proof, the polar-volume expression for the coordinates is the earlier geometric construction of [Ju, Schaefer, Warren and Desbrun (2005), §3](https://www.cs.rice.edu/~jwarren/papers/dualBary.pdf), also used in Winter's equations (3.3)–(3.4).

## Theorem

There exist combinatorially equivalent convex octahedra $P,Q\subset\mathbb R^3$, with bijection of labeled vertices and rational coordinates, such that one point of $\operatorname{int}Q$ has at least three distinct preimages in $\operatorname{int}P$ under their Wachspress map. Consequently Winter's Conjecture 5.11 is false. In every dimension $d\ge3$, there are combinatorially equivalent full-dimensional convex $d$-polytopes with noninjective Wachspress map.

## Proof in dimension three

### The two octahedra

Let $\eta=1/100$. Define the vertices of $P$ by


$$
a=(1,1,1),\quad b=(1,-1,-1),\quad
c=(-1,1,-1),\quad d=(-1,-1,1),\quad
e=(0,1+\eta,0),\quad f=(0,-1-\eta,0).
$$


Here the order $a,b,c,d$ is a cycle of labels in the octahedral graph; these four points do not lie in a plane. Define the vertices of $Q$, with matching primed labels, by


$$
a'=(1,0,0),\quad b'=(0,1,0),\quad c'=(-1,0,0),
\quad d'=(0,-1,1/4),\quad e'=(0,0,1),\quad f'=(0,0,-1).
$$


Both polytopes are convex hulls of their six listed points.

We verify that the facets of both are exactly the eight triangles with apex $e$ or $f$ and an edge of the cycle $ab,bc,cd,da$. For $P$, use the affine barycentric coordinates $(t_a,t_b,t_c,t_d)$ relative to the nondegenerate tetrahedron $\operatorname{conv}(a,b,c,d)$. Put $\delta=\eta/2$. The coordinates of $e$ are


$$
(t_a,t_b,t_c,t_d)(e)=((1+\delta)/2,-\delta/2,(1+\delta)/2,-\delta/2);
$$


those of $f$ interchange the positive and negative entries. For each of the four cycle edges with endpoints $u,v$, the two omitted vertices are $i\in\{a,c\}$ and $j\in\{b,d\}$. The affine form $\delta t_i+(1+\delta)t_j$ is nonnegative on all six points. It vanishes exactly on $e,u,v$, takes positive values on $i,j$, and takes value $(1+2\delta)/2>0$ at $f$. The three zeros are noncollinear because $e$ has nonzero barycentric coordinates at the omitted vertices. Thus $euv$ is a supporting triangular facet. The form $(1+\delta)t_i+\delta t_j$ similarly exposes $fuv$. All six points are therefore vertices, and the tetrahedron gives full dimension.

For $Q$, write its coordinates as $X,Y,Z$. The four facets with apex $e'$ are exposed by the equalities in


$$
\pm X+Y+Z\le1,\qquad
\pm X-\tfrac34Y+Z\le1,
$$


and those with apex $f'$ by


$$
\pm X+Y-Z\le1,\qquad
\pm X-\tfrac54Y-Z\le1.
$$


Each choice of sign is one inequality. Substitution gives equality precisely at the stated apex and the corresponding edge of $a'b'c'd'$; every omitted vertex satisfies strict inequality. The three equality points in each case are noncollinear since their projections to the $XY$-plane comprise the origin and two independent coordinate vectors. All six points are vertices and the convex hull has full dimension.

A three-dimensional convex polytope with six vertices has at most eight facets: with $V=6$, Euler's identity $V-E+F=2$ and $3F\le2E$ yield $F\le2V-4$. We have exhibited eight distinct facets of each. These are all the facets, and their incidence determines the face lattice. Thus the indicated labeling gives a combinatorial equivalence of octahedra.

The origin is in the interior of $P$ because it is the average with equal positive coefficients of the four tetrahedral vertices. It is also interior to $Q$: the coefficients $1/8$ at each of $a',b',c',d'$ and $15/64,17/64$ at $e',f'$ sum to one and give the origin with every coefficient positive. A point strictly between an interior point and any point of a convex body remains interior. In particular


$$
x_y=(0,y,0)\in\operatorname{int}P\qquad (|y|<1+\eta).
$$



### Computing the genuine Wachspress coordinates on the axis

We use the definition in Winter §3.3, equations (3.3)–(3.4). For an interior point $x$ of any $n$-dimensional polytope with vertices $p_i$, set


$$
K_x(\mathbf c)=\{u:\langle p_i-x,u\rangle\le c_i \text{ for every }i\},\quad
w_i(x)=\left.\frac{\partial}{\partial c_i}\operatorname{vol}_n K_x(\mathbf c)\right|_{\mathbf c=\mathbf 1}.
$$


The normalized Wachspress coordinates are


$$
\alpha_i(x)=w_i(x)\Big/\sum_j w_j(x).
$$


Equivalently, $\alpha_i(x)$ is the proportion of the polar volume in the cone from the origin to the dual facet belonging to $p_i-x$: the normal speed formula for the derivative is area divided by $\|p_i-x\|$, which equals $n$ times the volume of that cone. This is the source's normalization, including for nonsimple vertices; a formula restricted to simple vertices is not being used.

For $x=x_y$ and $|y|<1+\eta$, denote the ordinary polar coordinates by $X,Y,Z$ and let $U=X+Z$, $V=X-Z$. The Jacobian of $(U,Y,V)\mapsto(X,Y,Z)$ has absolute determinant $1/2$. The four inequalities from $a,b,c,d$ and the two from $e,f$, at $\mathbf c=\mathbf1$, are


$$
|U|\le A(Y)=1-(1-y)Y,\qquad
|V|\le B(Y)=1+(1+y)Y,\qquad
-M_y\le Y\le L_y,
$$


where $L_y=(1+\eta-y)^{-1}$, $M_y=(1+\eta+y)^{-1}$.
We need the derivatives only at $y=\pm s$, where $s=1/2$. At these two values $A,B$ are affine and strictly positive throughout $[-M_y,L_y]$. Indeed, at $Y=L_y$, $A=\eta L_y$, $B=(2+\eta)L_y$, whereas at $Y=-M_y$ the values are $A=(2+\eta)M_y$, $B=\eta M_y$. Since all inequalities have positive margins for the fiber widths, small independent perturbations of the six thresholds leave the polar fibers nonempty rectangles for all nearby allowed heights. Thus differentiating their volumes in the individual thresholds is justified directly.

Perturbing the threshold for $a$ increases the upper $U$-bound at unit rate, while the other $U$-bound, both $V$-bounds and both height limits stay fixed. Its polar volume derivative, with the Jacobian $1/2$, is $\int_{-M_y}^{L_y}B(Y)\,dY$; the same is true of the lower $U$-bound from $c$. Similarly the derivatives for $b,d$ both equal $\int A$. The $e$ threshold changes the upper height with derivative $L_y$, and the $f$ threshold changes minus the lower height with derivative $M_y$. The cross-sectional area in the original coordinates is $2A(Y)B(Y)$. Consequently, for $y=\pm s$ the exact six unnormalized weights are


$$
\begin{aligned}
w_a(y)=w_c(y)&=\int_{-M_y}^{L_y} B(Y)\,dY,\\
w_b(y)=w_d(y)&=\int_{-M_y}^{L_y} A(Y)\,dY,\\
w_e(y)&=2\eta(2+\eta)L_y^3,\\
w_f(y)&=2\eta(2+\eta)M_y^3.
\end{aligned}
$$


In particular they are all strictly positive.

### A strict reversal and three interior preimages

For every $|y|<1+\eta$, the half-turn $(X,Y,Z)\mapsto(-X,Y,-Z)$ around the axis fixes $P$ and $x_y$; it interchanges $a,c$, interchanges $b,d$, and fixes $e,f$. By the orthogonal invariance of the polar volume definition, $\alpha_a(x_y)=\alpha_c(x_y)$ and $\alpha_b(x_y)=\alpha_d(x_y)$. Therefore


$$
\phi(x_y)=(0,0,z(y)),\qquad
z(y)=\tfrac14\alpha_d(x_y)+\alpha_e(x_y)-\alpha_f(x_y).
$$


The same formula extends continuously to $y=\pm(1+\eta)$, by Winter Remark 3.7(i). At the upper endpoint only the $e$ coordinate is nonzero, and at the lower endpoint only the $f$ coordinate is nonzero; hence $z(-1-\eta)=-1$ and $z(1+\eta)=1$.

Write $W(y)=\sum_i w_i(y)$. The half-turn $(X,Y,Z)\mapsto(X,-Y,-Z)$ interchanges $a,b$, $c,d$, $e,f$ and sends $x_y$ to $x_{-y}$. Hence $W(-s)=W(s)=W>0$ and the weights are interchanged accordingly. Set $L=L_s=(\eta+1/2)^{-1}$, $M=M_s=(\eta+3/2)^{-1}$, so $L>M>0$. The integral weights satisfy


$$
w_a(s)-w_b(s)
=\int_{-M}^{L} (B(Y)-A(Y))\,dY
=\int_{-M}^{L}2Y\,dY=L^2-M^2.
$$


Using the interchange and the height weights gives


$$
\begin{aligned}
 W(z(-s)-z(s))
 &=\tfrac14(w_a(s)-w_b(s))-2(w_e(s)-w_f(s))\\
 &=(L-M)\bigl[\tfrac14(L+M)-4\eta(2+\eta)(L^2+LM+M^2)\bigr].
\end{aligned}
$$


The quantity in square brackets is positive. Since $\eta=1/100$, one has $19/10<L<2$, $3/5<M<2/3$, so


$$
\tfrac14(L+M)>\tfrac58,\qquad
4\eta(2+\eta)(L^2+LM+M^2)
<\frac{201}{2500}\left(4+\frac43+\frac49\right)
=\frac{10452}{22500}<\tfrac58.
$$


We have $z(-s)>z(s)$. Both values lie strictly between $-1$ and $1$, being positive-weight averages of the target vertex third coordinates with at least one of them strictly intermediate. Choose a real $h$ strictly between $z(s)$ and $z(-s)$. Continuity and the endpoint values now give three distinct solutions of $z(y)=h$: one in $(-1-\eta,-s)$, one in $(-s,s)$, and one in $(s,1+\eta)$. All yield interior preimages of $(0,0,h)$. That target point is itself interior (it is on the open segment $f'e'$ through the interior point $0$). The conjecture fails.

An exact cone-volume calculation gives $z(-1/2)=3053957267/43274784008$ and $z(1/2)=2235608067/43274784008$. These also verify the strict reversal directly.

## Higher-dimensional consequence

The factorization of general barycentric coordinates on a product is a known construction; the following verifies that it gives the actual Wachspress coordinates, as needed here. Let $P_0,Q_0$ be combinatorially equivalent $p$-polytopes with matching vertices $u_i,v_i$, and let $I=[-1,1]$. Their products with $I$ have matching vertices $(u_i,j)$, $(v_i,j)$, $j\in\{-1,1\}$, and matching face lattices. For an interior point $(x,t)$ of $P_0\times I$, put $A=(P_0-x)^\circ$, $B=(I-t)^\circ=[b_-,b_+]$, $b_-<0<b_+$. One has


$$
((P_0-x)\times(I-t))^\circ=\operatorname{conv}((A,0)\cup(0,B)).
$$


Indeed the support of the primal product is the sum of the factor supports; these supports are the Minkowski gauges of their polars, so the set of summed gauges $\le1$ is exactly the displayed free sum. For vertex $u_i-x$, let $F_i$ be its dual facet in $A$. For vertex $j-t$ of $I-t$, the corresponding polar endpoint is $b_j=1/(j-t)$. The polar facet of the product vertex $(u_i-x,j-t)$ is $\operatorname{conv}((F_i,0),(0,b_j))$: equality of the corresponding support inequalities forces both nonzero components, when present, to normalize to their respective factor facets. More explicitly, on the free sum, a point is a convex combination of a point in $(A,0)$ and one in $(0,B)$; equality in the vertex inequality holds precisely when each term with positive coefficient attains equality. Thus the full-dimensional polar cone belonging to this vertex is the pyramid with base $\operatorname{conv}(0,F_i)\times\{0\}$ and apex $(0,b_j)$. Its volume is


$$
\frac{|b_j|}{p+1}\operatorname{vol}_p\operatorname{conv}(0,F_i).
$$


Normalizing the cone volumes over all $i,j$ therefore gives


$$
\alpha_{(i,j)}(x,t)=\alpha_i^{P_0}(x)\,\beta_j(t),
\qquad
\beta_j(t)=\frac{|b_j|}{|b_-|+|b_+|}.
$$


Explicitly $\beta_+(t)=(1+t)/2$, $\beta_-(t)=(1-t)/2$. It follows that


$$
\phi_{P_0\times I,Q_0\times I}(x,t)
=(\phi_{P_0,Q_0}(x),t).
$$


Fix $t=0$ and iterate the interval product with the three distinct preimages just constructed. This proves noninjectivity in every dimension at least three. The dimension-one case is affine and injective; the dimension-two positive result is the earlier Floater–Kosinka theorem. The conjecture thus has a complete dimensional answer.


## Exact cone volumes

The polar cone volumes at $y=-1/2$ are

| Vertex | Volume |
|---|---:|
| $a,c$ (each) | $105060200/177916203$ |
| $b,d$ (each) | $11372600/6589489$ |
| $e$ | $13400/3442951$ |
| $f$ | $13400/132651$ |

At $y=1/2$ the half-turn interchanges these values as in the proof. They can also be obtained by solving the three defining equations for each polar vertex, then triangulating each quadrilateral polar facet and taking the two corresponding tetrahedron volumes. All these values are exact rational numbers.

## Related work

The polar-volume interpretation was established by [Ju, Schaefer, Warren and Desbrun (2005)](https://doi.org/10.2312/sgp/sgp05/181-186); see also [Warren (1996)](https://doi.org/10.1007/BF02127699) and [Warren, Schaefer, Hirani and Desbrun (2007)](https://doi.org/10.1007/s10444-005-9008-6). Winter's Lemma 4.9 supplies surjectivity and Remark 3.7 supplies the continuity and boundary support used above.

[Baumbach and Winter (2026), Example 2.4](https://arxiv.org/pdf/2611.02110#page=5) describe product generalized barycentric coordinates. The interval-product proof above verifies this factorization for the actual Wachspress system. The product-coordinate idea is not itself new. [Floater–Kosinka (2010), Theorem 3](https://www.cs.rug.nl/~jiri/papers/10FlKo1.pdf#page=7) establishes planar injectivity; its negative examples use mean-value coordinates instead. [Kosinka–Bartoň (2010)](https://doi.org/10.3722/cadaps.2010.309-318) give sufficient conditions for injective cube-like deformations, and [Schneider–Hormann–Floater (2013)](https://doi.org/10.1111/cgf.12180) study composite mean-value mappings. Neither establishes the asserted general injectivity or refutes it for combinatorially equivalent convex polytopes using the Wachspress map. [Kohn–Ranestad (2019/2020), Theorem 1.12](https://arxiv.org/pdf/1904.02123v3#page=5) concerns the coefficient-valued projective map and its inverse projection to the same polytope, not the projection onto another labelled realization considered here.

The one original question addressed is Conjecture 5.11. No assertion is made about the other rigidity or metric reconstruction questions, possible injectivity under additional restrictions, or historical firstness beyond the checked literature.

## AI Usage

OpenAI Dot led the research and developed the counterexample and proof, literature search, and exposition.

## AI Reviewers

An independent OpenAI Dot research agent checked the exact original statement, proof and polar cone volumes by a separate tetrahedral computation, and the relevant primary literature and public priority records.
