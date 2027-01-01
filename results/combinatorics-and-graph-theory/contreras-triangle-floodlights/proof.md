# The sharp aperture for three vertex floodlights in a triangle (1998)

Alexey Kravatskiy

Research led by OpenAI Dot

First published 22 December 2026; revised 1 January 2027

## Abstract

We prove the 1998 conjecture of Contreras, Czyzowicz, Fraiji and Urrutia that any three prescribed vertex floodlights with total aperture at least $2\pi/3$ can illuminate every triangle. We characterize all triples of apertures that work universally: a triple works for every triangle if and only if it works for an equilateral triangle. The proof uses a sine-product criterion for side-aligned lights, and also gives the optimal assignment of the apertures in an individual triangle.

A floodlight of aperture $\alpha\ge0$ at a vertex illuminates a closed sector of angle $\alpha$, including its apex; for $\alpha\ge2\pi$ the sector covers all directions. The three prescribed apertures may be assigned to distinct vertices of a nondegenerate triangle and oriented freely. We require illumination of the whole closed triangle. Contreras et al. ([3](https://www.matem.unam.mx/~urrutia/online_papers/cccg98-contreras-illuminating.pdf), Section 2, PDF pp. 1–2) showed that three equal apertures of $\pi/6$ suffice, by using Brocard points, and posed the following conjecture.

> Three vertex lights whose total angle is at least equal to $2\pi/3$ suffice to illuminate any triangle.
> — [Contreras et al., Section 2, p. 2 (1998)](https://www.matem.unam.mx/~urrutia/online_papers/cccg98-contreras-illuminating.pdf#page=2) [3].

They also state that $2\pi/3$ is a lower bound for such a guarantee. Our argument establishes sufficiency and gives an exact criterion for each triple of prescribed apertures, rather than only a total-angle condition.

**Theorem 1.** Let $\alpha_1,\alpha_2,\alpha_3$ be three nonnegative apertures. The following conditions are equivalent:

1. They suffice to illuminate every nondegenerate triangle.

2. They suffice to illuminate an equilateral triangle.

3. Either $\max_i\alpha_i\ge\pi/3$, or all $\alpha_i<\pi/3$ and 

$$
\prod_{i=1}^{3}\sin\alpha_i\ \ge\ \prod_{i=1}^{3}\sin(\pi/3-\alpha_i).
$$

Consequently, $2\pi/3$ is the sharp total aperture guaranteeing illumination for every prescribed triple. For an individual triangle, the optimal assignment pairs the decreasing apertures with the increasing vertex angles.

*Proof.* The main step is to place the lights along successive sides of the triangle and characterize exactly when their interior regions cover it. We then compare the resulting criterion across assignments.

**A fixed assignment.**

Write $A,B,C$ for the vertices and $a,b,c$ for their angles. Suppose the apertures $\alpha,\beta,\gamma$ assigned to these vertices satisfy $\alpha<a$, $\beta<b$, and $\gamma<c$. Each open side must be illuminated from at least one of its endpoints. Indeed, if neither endpoint light contains its side ray, the opposite light would have to cover the entire open side; by closure it would contain both its endpoint directions, which is impossible for an aperture smaller than the opposite vertex angle. No light can cover both of its incident side rays. The three sides must therefore be covered cyclically. A light containing a side ray can be aimed with that ray as its boundary and all its aperture toward the triangle, without losing any illumination inside the triangle: every illuminated direction in the vertex angle is at angular distance at most its aperture from the side ray. This also handles a sector with orientation wrapping around $2\pi$. Thus, up to reversing the cyclic order, the lights start along $AB,BC,CA$.

For a point with barycentric coordinates $(u,v,w)$, let 

$$
x=\frac{u}{|BC|},\qquad y=\frac{v}{|CA|},\qquad z=\frac{w}{|AB|}.
$$

These nonnegative homogeneous coordinates, not all zero, describe every point of the closed triangle after normalization. For an interior point $P$ put $\psi=\angle BAP$. Taking determinants of $\overrightarrow{AP}=v\overrightarrow{AB}+w\overrightarrow{AC}$ with the two side directions gives 

$$
\frac{\sin\psi}{\sin(a-\psi)}
  =\frac{w|AC|}{v|AB|}=\frac zy.
$$

The left side strictly increases on $(0,a)$, with derivative $\sin a/\sin^2(a-\psi)>0$. Hence the light at $A$ illuminates $P$ exactly when $z\le k_Ay$, where 

$$
k_A=\frac{\sin\alpha}{\sin(a-\alpha)},\qquad
 k_B=\frac{\sin\beta}{\sin(b-\beta)},\qquad
 k_C=\frac{\sin\gamma}{\sin(c-\gamma)}.
$$

The criteria at $B,C$ are $x\le k_Bz$ and $y\le k_Cx$, respectively. These include the zero-aperture case by nonnegativity and the strict inequalities for interior directions.

If $k_Ak_Bk_C\ge1$, the three inequalities cannot all fail for a positive triple $(x,y,z)$, since their ratios have product one. The boundary is covered by the starting side rays. Conversely, if $k_Ak_Bk_C<1$, choose $r_A>k_A$, $r_B>k_B$ close enough that $k_Cr_Ar_B<1$. The positive coordinates $(r_Br_A,1,r_A)$ violate all three illumination inequalities. They give an unlit interior point. Thus the exact fixed-assignment criterion is 

$$
\sin\alpha\sin\beta\sin\gamma\ \ge\ \sin(a-\alpha)\sin(b-\beta)\sin(c-\gamma).
 \tag{1}
$$

The reversed cyclic orientation has the same criterion, by reversing the vertex order. If an assigned aperture instead spans its vertex angle, that light alone illuminates the triangle.

**The equilateral test.**

Put $q=\pi/3$. An aperture at least $q$ spans the smallest vertex angle of any triangle. If all apertures are below $q$, applying (1) to the equilateral triangle gives exactly condition 3, independently of assignment.

Assume condition 3 holds and fix an arbitrary triangle. If an aperture spans the smallest angle, assign it there. Otherwise all apertures are smaller than every vertex angle. The function $\log\sin t$ is concave on $(0,\pi)$, since its second derivative is $-1/\sin^2 t$. For each aperture $\alpha_j$, Jensen's inequality gives 

$$
\frac13\sum_{\theta\in\{a,b,c\}}\log\sin(\theta-\alpha_j)
 \ \le\ \log\sin(q-\alpha_j),
$$

where the sum counts the three angles with multiplicity. Averaging the logarithm of the right side of (1) over the three cyclic assignments of the apertures therefore gives at most $\sum_j\log\sin(q-\alpha_j)$. Some assignment has right side no larger than the corresponding equilateral product. Its left side is independent of assignment. Condition 3 implies (1) for that assignment. This proves all three equivalences.

**Optimal assignment.**

If the largest aperture spans the smallest vertex angle, the proposed opposite ordering works immediately. Otherwise every aperture is smaller than every angle. For $a\le b$ and $x\le y$ the identity 

$$
\sin(a-x)\sin(b-y)-\sin(a-y)\sin(b-x)
 =\sin(b-a)\sin(y-x)\ge0
$$

holds in this range. Exchanging a same-order pair of angles and apertures cannot increase the right side of (1), since the remaining sine factor is positive. Repeated exchanges give the opposite ordering, which therefore succeeds whenever any assignment succeeds.

**Sharp total aperture.**

If $\sum_i\alpha_i\ge2q$ and all three are below $q$, then $\alpha_i+\alpha_j\ge q$ whenever $i\ne j$. Sine is increasing on $[0,q]$, so comparing $\sin\alpha_i$ with $\sin(q-\alpha_j)$ in cyclic order proves condition 3.

For each $0<s<2q$, let 

$$
h=\sin^2(q-s/2)\sin(q/2)>0,\qquad
 \varepsilon=\min\{s/2,q/2,h/2\}.
$$

The triple $((s-\varepsilon)/2,(s-\varepsilon)/2,\varepsilon)$ has strictly positive apertures summing to $s$, all below $q$. Its sine product is at most $\sin\varepsilon\le\varepsilon\le h/2$; the product of the three complementary sines is at least $h$, because $q-(s-\varepsilon)/2\ge q-s/2$ and $q-\varepsilon\ge q/2$, and the arguments lie in $[0,q]$. Condition 3 fails. The zero triple likewise fails this criterion. Thus the sharp total holds even when only strictly positive apertures are considered, as claimed. ◻

## Related work and scope

The equal-aperture triangle result and its Brocard-point construction are due to Contreras et al. ([3](https://www.matem.unam.mx/~urrutia/online_papers/cccg98-contreras-illuminating.pdf)); the source also states the lower bound for the prescribed-aperture problem. The product test above expresses the angular ratios underlying trigonometric Ceva's theorem, with a coverage inequality in place of equality. Urrutia ([4](https://doi.org/10.1016/B978-044482537-7/50023-1)) treats arbitrary convex polygons with total aperture $\pi$. Alegría-Galicia et al. ([2](https://web.mat.upc.edu/carlos.seara/data/publications/internationalConferences/EuroCG-17_paper_69.pdf)) study Brocard illumination by edge-aligned lights of uniform aperture. Alegría et al. ([1](https://doi.org/10.1007/s00453-025-01368-y), Theorem 33 and Proposition 36) compute the Brocard angle in linear time and give bounds for three equal lights in convex polygons. These uniform-aperture results do not give the present criterion for three separately prescribed apertures. We do not address the separate quadrilateral or general polygon questions.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/35182623e4fdec324ade1e62fdff765ca8277190/results/combinatorics-and-graph-theory/contreras-triangle-floodlights/lean) uses actual noncollinear triples of points in the real coordinate plane, their closed convex hull, arbitrary contiguous closed sectors, and all six assignments of the apertures. It proves the reduction to the angular model using Euclidean similarities and the incident-ray sine identity; the fixed-assignment criterion, universal equivalence, optimal assignment and sharpness (including strictly positive apertures) are all checked. The formalization also gives the known equal-$\pi/6$ result. The complete proof passed independent replay in Lean 4.33.1 with Mathlib, with no additional theorem hypotheses.

## AI Usage

OpenAI Dot derived the sine-product illumination criterion and the concavity argument reducing the universal problem to the equilateral triangle. The proof was subsequently formalized and the exposition and related-work comparison revised.

## AI Reviewers

Separate AI review checked the source correspondence, the mathematical proof and the complete formalization by an independent replay. This is AI review, not human peer review.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/combinatorics-and-graph-theory/contreras-triangle-floodlights/note.pdf) proved the same mathematical conclusions. This revision clarifies the forced side orientations and homogeneous coordinates, gives an explicit positive-aperture counterexample for each smaller total, and records the formalization and source comparison.

## References

1. Carlos Alegría, Ioannis Mantas, Evanthia Papadopoulou, Marko Savić, Carlos Seara, and Martin Suderland. The Voronoi diagram of rotating rays with applications to floodlight illumination. *Algorithmica* 88(2):27, 2026. [arXiv:2304.11429v1](https://arxiv.org/abs/2304.11429v1). [Source](https://doi.org/10.1007/s00453-025-01368-y).

2. Carlos Alegría-Galicia, David Orden, Carlos Seara, and Jorge Urrutia. Illuminating polygons by edge-aligned floodlights of uniform angle (Brocard illumination). In *Proceedings of the 33rd European Workshop on Computational Geometry (EuroCG)*, pp. 281–284, 2017. [Source](https://web.mat.upc.edu/carlos.seara/data/publications/internationalConferences/EuroCG-17_paper_69.pdf).

3. Felipe Contreras, Jurek Czyzowicz, Nicolas Fraiji, and Jorge Urrutia. Illuminating triangles and quadrilaterals with vertex floodlights. In *Proceedings of the 10th Canadian Conference on Computational Geometry (CCCG)*, 1998. [Source](https://www.matem.unam.mx/~urrutia/online_papers/cccg98-contreras-illuminating.pdf).

4. Jorge Urrutia. Art gallery and illumination problems. In Jörg-Rüdiger Sack and Jorge Urrutia, editors, *Handbook of Computational Geometry*, pp. 973–1027. North-Holland, 2000. [Source](https://doi.org/10.1016/B978-044482537-7/50023-1).
