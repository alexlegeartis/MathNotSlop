# The sharp perimeter of a largest-area triangle in a normed plane (2010)

Research led by OpenAI Dot. Alexey Kravatskiy. First published 26 December 2026; revised 31 December 2026.

Let $E$ be a real normed plane with unit disk $B$. For areas, any choice of linear coordinates is equivalent: changing coordinates multiplies every area by the same positive factor. [Lassak (2010), Proposition 1, p. 82](https://doi.org/10.5486/PMD.2010.4581) proved that the norm perimeter of a largest-area triangle in $B$ is at least $9/2$, and asked (p. 82 after Remark 3, paraphrased):

> Is the norm perimeter of every largest-area triangle in the unit disk of a normed plane at least $3\sqrt3$?

He already noted that ellipses and affine-regular $12k$-gons attain the proposed constant. His Remark 3 gives the total-edge lower bound $(n+1)^2/2$ in dimension $n\ge2$.

**Theorem.** Let $n\ge1$ and let $v_0,\ldots,v_n$ be the vertices of a maximum-volume simplex in the unit ball $B$ of an $n$-dimensional real normed space. For every cyclic ordering, its cycle length $S$ satisfies

$$S\ge(n+1)^{1+1/n}.$$

Equality holds if and only if all successive edge lengths are $(n+1)^{1/n}$ and their corresponding normalized edge vectors form another maximum-volume simplex in $B$.

For $n\ge2$ the sum of all unordered edge lengths satisfies

$$
\sum_{i<j}\|v_i-v_j\|
\ge\frac{n}{2}(n+1)^{1+1/n}>\frac{(n+1)^2}{2}.
$$

In dimension two the cycle bound is $3\sqrt3$, attained by a largest-area triangle in the Euclidean unit disk. Every largest-area triangle in that disk is equilateral with side length $\sqrt3$. The directed cycle bound and its equality criterion hold also for a compact convex body with the origin in its interior, using its possibly asymmetric Minkowski gauge.

The comparison uses the simplex formed by the normalized successive edge vectors.

## Proof

*Determinant comparison.* In coordinates the volume is $|\det H(v)|/n!$, where $H(v)$ has rows $(1,v_i)$. A coordinate change multiplies all volumes by the same positive factor. The origin and small multiples of basis vectors form a positive-volume simplex in $B$; hence a maximum simplex has positive volume and distinct vertices.

Relabel the vertices in the given cyclic ordering, and use indices modulo $n+1$. Put

$$
e_i=v_i-v_{i-1},\qquad \ell_i=\|e_i\|,\qquad
S=\sum_{i=0}^n\ell_i,\qquad w_i=e_i/\ell_i.
$$

The lengths are positive, and $w_i\in B$. Write $H(w)$ for the homogeneous matrix with rows $(1,w_i)$. Scale its $i$th row by $\ell_i$, obtaining a matrix with rows $(\ell_i,e_i)$ and determinant $(\prod_i\ell_i)\det H(w)$. Replace its first row by the sum of all its rows. The determinant is unchanged, and the first row is $(S,0)$ since $\sum_i e_i=0$. Expansion in this row gives

$$
\left(\prod_i\ell_i\right)\det H(w)=S\det M,
$$

where $M$ has rows $e_1,\ldots,e_n$. Subtract each row of $H(v)$ from its successor, starting at the last row and leaving the first intact. The remaining rows are $(0,e_i)$ for $1\le i\le n$. Expansion in the first column gives $\det H(v)=\det M$. Taking absolute values and dividing by $n!$ yields

$$
\left(\prod_{i=0}^n\ell_i\right)\operatorname{vol}_n\operatorname{conv}\{w_i\}
=S\operatorname{vol}_n\operatorname{conv}\{v_i\}.
\tag{1}
$$

All $w_i$ are in $B$, so by maximality and positivity of the original volume,

$$
S\le\prod_{i=0}^n\ell_i\le\left(\frac{S}{n+1}\right)^{n+1}.
$$

Since $S>0$, this implies $S^n\ge(n+1)^{n+1}$, the desired cycle bound. Equality in both inequalities is equivalent, by (1) and AM–GM, to maximality of the normalized simplex and equal $\ell_i$. At equality their common value is $(n+1)^{1/n}$; these conditions also suffice.

*All edges.* Average over all permutations of the vertices. For $n\ge2$ a fixed unordered edge occurs if either endpoint is the other's successor. These disjoint events each have probability $1/n$; by symmetry of the norm the average length is $\frac2n\sum_{i<j}\|v_i-v_j\|$. Applying the cycle bound to this average gives the total-edge estimate. It is strictly larger than $(n+1)^2/2$ because

$$(1+1/n)^n<e<3\le n+1\qquad(n\ge2).$$

For $n=1$, the cycle statement counts both directions of the single edge; no strict total-edge claim is made.

*Sharpness in the plane.* For a triangle in the Euclidean unit disk with vertices $v_i=(x_i,y_i)$, $i=0,1,2$, put

$$
\begin{aligned}
A_1&=3\sum_i x_i^2-\left(\sum_i x_i\right)^2,&
A_2&=3\sum_i y_i^2-\left(\sum_i y_i\right)^2,\\
C&=3\sum_i x_i y_i-\left(\sum_i x_i\right)\left(\sum_i y_i\right).
\end{aligned}
$$

By direct expansion, $3(\det H(v))^2=A_1A_2-C^2$. Cauchy–Schwarz gives $A_1,A_2\ge0$, and since each vertex has norm at most one, $A_1+A_2\le9$. Consequently

$$
3(\det H(v))^2\le A_1A_2\le 81/4,\qquad |\det H(v)|\le 3\sqrt3/2.
$$

The triangle with vertices $(1,0)$ and $(-1/2,\pm\sqrt3/2)$ attains this determinant bound, so it has maximum area. Its three side lengths are $\sqrt3$, showing sharpness. Moreover, every triangle in this Euclidean disk satisfies

$$
\sum_{i<j}|v_i-v_j|^2=3\sum_i|v_i|^2-\left|\sum_i v_i\right|^2\le9.
$$

By Cauchy–Schwarz its perimeter is at most $3\sqrt3$. For a largest-area triangle the cycle lower bound gives equality, and the equality criterion forces all three lengths to be $\sqrt3$.

*Asymmetric gauges.* For a compact convex body $B$ containing $0$ in its interior, define

$$p_B(x)=\inf\{t>0:x\in tB\}.$$

A neighborhood of the origin in $B$ ensures the gauge is finite, boundedness ensures $p_B(x)>0$ for $x\ne0$, and the definition gives positive homogeneity. Also $p_B(x)\le1$ if and only if $x\in B$: if $p_B(x)\le1$, convexity gives $x/(1+\varepsilon)\in B$ for every $\varepsilon>0$, and closedness gives $x\in B$. The same construction, using $\ell_i=p_B(v_i-v_{i-1})$, places $w_i$ in $B$ and proves (1) and the cycle inequality with its equality criterion. Symmetry was used only in the unordered edge estimate, which is not asserted for asymmetric gauges. $\square$

## Related work

[Averkov and Martini (2009), Proposition 2, (4)–(5); p. 106, (11)](https://doi.org/10.4064/cm115-1-9) already introduce the three normalized cyclic edge vectors $w_i$ of a triangle and compute the area of $B_0=\operatorname{conv}\{\pm w_i\}$. Their formula is

$$
|B_0|=\frac{2S}{\ell_0\ell_1\ell_2}\,|\operatorname{conv}\{v_0,v_1,v_2\}|.
$$

For a nondegenerate triangle, the vectors $w_i$ positively span the plane by $\sum_i\ell_i w_i=0$, so $0$ lies inside their triangle. Between the rays of each successive pair $w_i,w_{i+1}$ lies the ray of $-w_{i+2}$, a positive linear combination of the pair. All six points lie on the boundary of $B_0$, since they lie on the unit sphere and $B_0\subseteq B$. Thus the cyclic fan from the origin through these six boundary points, allowing collinear adjacent sides, has area twice that of $\operatorname{conv}\{w_i\}$: the three consecutive determinants of the $w_i$ occur twice in the fan, with the same positive sign. Hence their calculation is precisely the planar form of (1). Applying maximality to the normalized triangle and then AM–GM gives the answer to Lassak's conjecture. The planar argument is a short consequence of this earlier calculation, not a claim of a new normalized-edge construction. The higher-dimensional identity and cycle and total-edge estimates do not use a planar hexagon area formula.

[Alonso, Martín and Papini (2025), §§1, 5 and 6](https://doi.org/10.1007/s00009-025-02805-6) study perimeter extrema of various inscribed triangle classes, including equilateral and isosceles triangles and triangles containing the origin; they give the classical Euclidean maximum in Proposition 17 and Remark 2. Those classes are defined independently of maximum area. [Lassak and Szarek (2026), p. 24](https://arxiv.org/abs/2611.21947v1) revisit the supporting-hyperplane property of largest-volume simplices from Lassak's Lemma 3. No exhaustive priority claim is made, nor optimality of the constants above dimension two, any assertion for arbitrary noncycle choices of $n+1$ edges, or a classification of all equality unit balls.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/5c9e8afa2de5dd371f3d0b4be5ba3f081eb971d5/results/convex-geometry-and-geometric-probability/lassak-maximal-triangle-perimeter/lean) verifies all statements of the theorem, including its equality criteria, Euclidean sharpness and asymmetric gauges. It uses determinant simplex volume and verifies coordinate-invariance of maximality, not a separate Lebesgue integral definition of volume. All ten modules were independently replayed using Lean 4.33.1 and Mathlib, with no added mathematical premises.

## AI Usage

OpenAI Dot developed the determinant argument, checked its relation to the earlier planar calculation, and formalized the results.

## AI Reviewers

Separate AI reviewers checked the source question, the proof and formal scope. An independent Lean replay checked all ten modules and final axiom reports.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/convex-geometry-and-geometric-probability/lassak-maximal-triangle-perimeter/note.pdf) gave the same lower bounds by expansion of signed minors. This revision uses equivalent row operations, adds the precise cycle equality criterion, the Euclidean maximality proof and formal verification, and identifies the earlier planar calculation of Averkov and Martini.

## References

- J. Alonso, P. Martín, P. L. Papini, *Perimeter of triangles inscribed in the unit ball of normed planes*, Mediterranean Journal of Mathematics 22, article 46 (2025). [DOI](https://doi.org/10.1007/s00009-025-02805-6)
- Gennadiy Averkov, Horst Martini, *On area and side lengths of triangles in normed planes*, Colloquium Mathematicum 115(1), 101–112 (2009). [DOI](https://doi.org/10.4064/cm115-1-9)
- Marek Lassak, *Simplices of maximum volume contained in the unit ball of a normed space*, Publicationes Mathematicae Debrecen 77(1–2), 79–86 (2010). [DOI](https://doi.org/10.5486/PMD.2010.4581)
- Marek Lassak, Stanislaw J. Szarek, *Banach–Mazur distance and related methods of comparing convex bodies* (2026). [arXiv:2611.21947v1](https://arxiv.org/abs/2611.21947v1)
