# Zalgaller’s Polyhedral Isodiametric Conjecture (2009)

Alexey Kravatskiy

Research led by OpenAI Dot.

## Original question

Intrinsic diameter is measured by paths along the surface. In [§2.3 of his article](https://www.emis.de/journals/SMZ/2009/05/1070.pdf#page=5), Zalgaller defines a right pyramid $M(n)$ on a regular $(2n+1)$-gon with height determined by prescribed diameter pairs.

> For each $n=1,2,\ldots$, in the class of closed convex polyhedra with unit geodesic diameter and $2n+2$ vertices, the pyramid $M(n)$ has the greatest surface area.
>
> Viktor A. Zalgaller, [§2.4, p. 1075](https://www.emis.de/journals/SMZ/2009/05/1070.pdf#page=6) (2009), our translation from the Russian.

**Theorem.** A right pyramid on a regular nonagon of circumradius $1$, with height $1/20$, has strictly larger surface area than $M(4)$ after normalization to intrinsic diameter $1$. The pyramid has exactly ten vertices.

## Area of the proposed maximizer

Put $\theta=\pi/9$, $c=\cos\theta$, and $s=\sin\theta$. The identity $4c^3-3c=1/2$ and monotonicity on $c>1/2$ give $0.939<c<0.94$; consequently $s>0.341$. All terminating decimals below are exact rationals.

Let $x\in[0.46,0.5]$ be the base circumradius of $M(4)$. Its base apothem $xc$ and lateral slant height sum to $1$, by [Zalgaller's equation (2)](https://www.emis.de/journals/SMZ/2009/05/1070.pdf#page=6). Since the side length is $2xs$, the total surface area is $9xs$. The edge length from the apex to a base vertex is $r=\sqrt{1-2xc+x^2}$. In the half-development of the side faces, the angle at the apex from a base vertex to the opposite face bisector is $\alpha=9\arcsin(xs/r)$. The designated antipode lies at distance $x$ along this bisector, and its unfolded distance from the base vertex is $1$; see [equations (4)–(5) and Fig. 5](https://www.emis.de/journals/SMZ/2009/05/1070.pdf#page=7). Thus the cosine law gives
$$
  1=x^2+r^2-2xr\cos\alpha,\qquad
  x-c-r\cos\alpha=0.
$$

If $x\ge0.48$, monotonicity of $1-2xc+x^2$ on $[0.48,0.5]$ and the bounds on $c$ give $0.55<r<0.574$. Then $xs/r>0.48(0.341)/0.574>0.2851$, so $\arcsin t\ge t+t^3/6$ gives $\alpha>9(0.2851+0.2851^3/6)>2.6$. Since $r\ge x$, also $\alpha\le\pi$. By $\pi<22/7$ and $\cos t\ge1-t^2/2$,
$$
 -\cos\alpha=\cos(\pi-\alpha)>1-\tfrac12(22/7-2.6)^2>0.85.
$$
This gives $x-c-r\cos\alpha>0.48-0.94+0.55(0.85)=0.0075$, a contradiction. Hence the area of $M(4)$ is less than $9s(0.48)$.

## The shallow pyramid

Let $B$ denote the regular nine-gon of circumradius $1$, let $P$ be its right pyramid with apex height $h=1/20$, and write $A,D$ for the actual surface area and intrinsic diameter of $P$. The base area is $9cs$. Since the lateral facets project onto $B$ without overlapping interiors, $A\ge18cs$.

On the double of $B$, same-sheet points connect by a segment no longer than the largest chord $d_B=2\cos(\theta/2)$. For opposite-sheet projections $u,v$, choose the chord $a,u,v,b$ through them in that order. The routes through $a$ and $b$ have lengths summing to $2|a-b|$, so at least one is no longer than $d_B$. When $u=v$, choose any line through that point.

For the nine unit edge normals $\nu_j$ of $B$, put $g(w)=\max_j \nu_j\cdot w/c$. This function is $1/c$-Lipschitz. The map $w\mapsto(w,h(1-g(w)))$ lifts the top sheet onto the lateral faces: on each triangle from the center to an edge it has the affine height function of the corresponding face. The bottom sheet stays fixed, and the two maps agree on the glued boundary. Each route just described increases in length by at most $\sqrt{1+(h/c)^2}$, proving $D\le2\cos(\theta/2)\sqrt{1+(h/c)^2}$.

Scaling by $1/D$ gives intrinsic diameter $1$ and area
$$
  \frac{A}{D^2}\ge9s\,\frac{c}{1+c}\,\frac{1}{1+(h/c)^2}
  >9s(0.484)\frac{300}{301}>9s(0.48).
$$
Both $c/(1+c)>0.484$ and $c^2>3/4$ follow from $c>0.939$. This exceeds the area of $M(4)$; scaling preserves all ten vertices.

## Related Work

[Zalgaller (2005)](https://www.mathnet.ru/eng/znsl293) had already proved the tetrahedral case. The [2024 AIM workshop background, p. 2](https://aimath.org/~farmer/tmp/Intro_P5Alexandrov.pdf#page=2) discusses the exact fixed-vertex conjecture as a possible route to Alexandrov's problem and notes the diameter identity for doubled convex planar sets. The [workshop report](https://aimath.org/pastworkshops/symmetrybreakingrep.pdf) lists Alexandrov's problem but reports no result on Zalgaller's pyramids. Alexandrov's global inequality $A/D^2\leq\pi/2$ and its double-disk equality case are separate. See [Freitas and Krejčiřík (2015)](https://arxiv.org/abs/1406.0811) for ellipsoids and [Shioya (2015)](https://arxiv.org/abs/1407.8275) for a general upper estimate. The present counterexample does not refute Alexandrov's inequality or identify the ten-vertex maximizer.

## AI Usage

OpenAI Dot constructed the shallow-pyramid counterexample, derived the uniform intrinsic-diameter estimate, and proved the strict area comparison from the source equations. No Lean formalization is claimed.

## AI Reviewers

An independent OpenAI reviewer checked the original conjecture, the lateral-development equations, the exact numerical inequalities, and the surface path and scaling arguments.

