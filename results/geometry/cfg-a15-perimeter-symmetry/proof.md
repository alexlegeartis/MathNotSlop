# Original question and answer

After discussing ratios for the largest centrally symmetric body inscribed in a convex body and the smallest centrally symmetric body circumscribed about it, Croft, Falconer, and Guy ask in A15 (Croft, Falconer, and Guy 1991):

> “We can ask similar questions, replacing areas or volumes by perimeter lengths or surface areas.” *Croft, Falconer, and Guy, [*Unsolved Problems in Geometry*](https://doi.org/10.1007/978-1-4612-0963-8), A15, p. 27 (1991)*

We permit the center to vary freely. For compact convex $K\subset\mathbb R^2$, write $P(K)$ for perimeter and set $$I(K)=\max_{x\in K}P(K\cap(2x-K)),\qquad
 C(K)=\min_{x\in\mathbb R^2}P(\operatorname{conv}(K\cup(2x-K))).$$ Here a segment has perimeter twice its length and a point has perimeter zero, the continuous conventions. At each center these are the largest and smallest possible sets under inclusion. If only full-dimensional inscribed bodies are admitted, $I$ is the same supremum: any candidate can be approximated by its convex Minkowski combinations with a small ball inside $K$.



**Theorem 1**. *For every plane convex body $K$, $$\frac23\le\frac{I(K)}{P(K)}\le1,\qquad
 \frac{\sqrt3}{2}\le\frac{P(K)}{C(K)}\le1.$$ Equality at either lower bound holds exactly for equilateral triangles. Equality at either upper bound holds exactly for centrally symmetric bodies.*



The support function $h_K$ gives $P(K)=\int_{S^1}h_K(u)\,du$; perimeter is additive under Minkowski addition, continuous, homogeneous, and strictly increasing under proper containment of compact convex sets. The last assertion follows because strict support inequality holds on an open set of directions. The maximum in $I$ exists: take a Hausdorff limit of a maximizing sequence of symmetric subsets of $K$, and take a limit of their centers in $K$. For $C$, translating the candidate hull by $-x$ gives the support function $$\max\{h_K(u)-x\cdot u,\ h_K(-u)+x\cdot u\}.
 \tag{1}$$ Its integral is continuous in $x$, and the diameter of the hull grows without bound as $\|x\|\to\infty$, so the minimum exists. In particular both upper equalities follow from attainment and strict perimeter monotonicity.

# Inscribed perimeter

The classical Minkowski–Radon bound (Grünbaum 1963, sec. 6) gives a center, moved to the origin, for which $h_K(-u)\le m h_K(u)$ in every direction, with $m\le2$ and $m<2$ unless $K$ is a triangle. Thus $$(K-K)/(1+m)\subset K\cap(-K).$$ Additivity gives $I(K)\ge 2P(K)/(1+m)$, strictly above $2P(K)/3$ for nontriangles.

For a triangle $T$, let $a_i$ be the side length opposite vertex $i$. A center of barycentric coordinates $\lambda_i$ gives the intersection described by $0\le \mu_i\le t_i=2\lambda_i$, $\sum_i\mu_i=1$. If all $t_i\le1$, its edges along $\mu_i=0$ have length $a_i(1-t_i)$, with equal reflected edges. Its perimeter is $2\sum_i a_i(1-t_i)$, at most $2\max_i a_i$. If $t_i>1$, the two original-side lengths are $a_jt_k$ and $a_kt_j$, also giving at most $2\max_i a_i$ since $t_j+t_k<1$. The formulas extend to degenerate cases by continuity, or by counting the two sides of a coincident segment. The midpoint of a longest side attains perimeter $2\max_i a_i$. Hence $I(T)=2\max_i a_i$, giving lower equality precisely in the equilateral case.

# A symmetric cover of a triangle

Write $v_i$ for its vertices and $g$ for its centroid. For $w\in T$, use $x=(3g-w)/2$ as center. Its barycentric coordinates are $(1-\mu_i(w))/2$, at most $1/2$. If all are strictly less than $1/2$, every $v_i$ is exposed in the hull of $T$ and $2x-T$ by the linear part of its barycentric coordinate. The three exposing normals sum to zero and their positive rays have successive angular gaps less than $\pi$. They therefore alternate with their negatives. The cyclic vertex list alternates between original and reflected vertices, and opposite vertices are not adjacent. The edge from $v_j$ to $2x-v_k$, $j\ne k$, has length $|v_j+v_k-2x|=|v_i-w|$, where $i$ is the missing index. Each missing index occurs twice. By continuity this gives on all of $T$ $$P(\operatorname{conv}(T\cup(2x-T)))=2\sum_i|v_i-w|.
 \tag{2}$$

Choose $w$ minimizing the sum of distances to the vertices. A minimizer lies in $T$, by projection. If $w$ is not a vertex, stationarity makes the three unit vectors towards the vertices sum to zero and thus form angles $120^\circ$. For $r_i=|v_i-w|$, each side satisfies $$|v_i-v_j|^2=r_i^2+r_j^2+r_ir_j\ge\tfrac34(r_i+r_j)^2.$$ Consequently $P(T)\ge\sqrt3\sum_i r_i$, with equality only if $r_1=r_2=r_3$. If $w$ is a vertex, the sum of the two remaining unit vectors has length at most one by the subgradient criterion, so its angle is at least $120^\circ$. The opposite side is at least $\sqrt3/2$ times the sum of the two nonzero radii. Including the two adjacent sides gives $P(T)\ge(1+\sqrt3/2)\sum_i r_i>\sqrt3\sum_i r_i$.

Equation (2) proves $C(T)\le2P(T)/\sqrt3$, strictly for a nonequilateral triangle. For an equilateral triangle, (1) is convex in $x$, and averaging the three rotated centers shows that the centroid minimizes the perimeter. The hull there is a regular hexagon of perimeter $2P(T)/\sqrt3$. For segments, $C=P$.

# Minkowski decomposition and equality

The sum of two centrally symmetric covering bodies covers the sum and has additive perimeter. Thus $C$ is subadditive under Minkowski addition. It is also homogeneous and Hausdorff-continuous: the bound on the difference of (1) for two given bodies is uniform in $x$.

Every polygon is a Minkowski sum, up to translation, of triangles and segments. To see this, treat its side lengths as positive masses on their outward unit normals, with zero vector sum. Select a minimal positive balance among the available directions, of size two or three by Carathéodory’s theorem. Subtract the largest multiple of that balance leaving all masses nonnegative, deleting at least one direction; then repeat. A two-direction balance is realized by a segment (equal opposite masses on normals to the segment); a three-direction balance is realized by a triangle obtained by rotating its three weighted normals through a right angle to make its cyclic sides. Adding bodies adds the side lengths along each normal, since it adds their exposed faces; a vertex contributes length zero. Thus the cyclic edge vectors reconstruct the original polygon up to translation. The triangle bound now applies to all polygons by subadditivity, and to all convex bodies by continuity.

For the equality case, normalize $P(K)=1$ and fix Steiner point zero, a continuous, Minkowski-linear translation normalization. Normalized centered triangles and segments form a compact family $E$. Each polygonal decomposition is a finite weighted combination on $E$, with weights summing to one. Passing to a weak limit of the weight measures along polygonal approximation gives a probability measure $\mu$ with $h_K=\int_E h_T\,d\mu(T)$. The support-function integral can also be approximated uniformly by finite sums, by joint continuity on $E\times S^1$. The same applies to any submeasure. Subadditivity therefore gives $C(K)\le\int_E C(T)\,d\mu(T)$, so equality forces support on equilateral triangles.

If centered equilateral triangles $T_1,T_2$ differ in orientation modulo $120^\circ$, there is an open interval of directions where $h_{T_i}(u)-h_{T_i}(-u)$ have opposite signs: each positive set consists of three open sectors of angle $60^\circ$ centered at the vertex rays, and these sets have the same size but are different. In those directions the maximum of the two support sums is strictly less than the sum of the separate maxima. Thus the symmetric hull of $T_1+T_2$ about zero is properly contained in the sum of their optimal symmetric hulls, and $C(T_1+T_2)<C(T_1)+C(T_2)$.

If the support of $\mu$ contains two distinct orientations, take small disjoint neighborhoods of them, each of positive mass. Their normalized Minkowski averages are as close to the two chosen triangles as desired. By continuity their sum retains the strict gap from $4/\sqrt3$ at total perimeter two. Remove equal positive submasses from those neighborhoods; subadditivity bounds the remaining mass by its perimeter times $2/\sqrt3$. This yields a strict gap for $K$. Hence the only equality measure is supported on one centered perimeter-one equilateral triangle, as required.

# Scope and related work

The classical area ratios in A15 are different affine-invariant quantities. Our bounds concern ordinary Euclidean perimeter among unrestricted plane convex bodies, not the separate constant-width class or surface area in higher dimensions. For the inscribed side the universal bound is an immediate Minkowski–Radon consequence; the perimeter computation gives its finer equality case. Brandenberg, von Dichter, and González Merino (Brandenberg, Dichter, and González Merino 2022) study inclusion relations between related symmetrizations at Minkowski centers, rather than minimizing perimeter over all centers. The 1963 survey cited by A15 was bibliographically verified but not inspected in full; we make no claim of historical priority.

# AI Usage

OpenAI Dot developed the triangle covering construction, the Minkowski reduction and rigidity argument, and the use of classical asymmetry to shorten the inscribed proof. No computational verification is used.

# AI Reviewers

A separate OpenAI review checked the exact planar scope, the triangle and Fermat-point calculations, the passage to Minkowski integrals, and the strict equality argument.





Brandenberg, René, Katherina von Dichter, and Bernardo González Merino. 2022. “Relating Symmetrizations of Convex Bodies: Once More the Golden Ratio.” *American Mathematical Monthly* 129 (4): 352–62. <https://doi.org/10.1080/00029890.2022.2043113>.





Croft, Hallard T., Kenneth J. Falconer, and Richard K. Guy. 1991. *Unsolved Problems in Geometry*. New York: Springer. <https://doi.org/10.1007/978-1-4612-0963-8>.





Grünbaum, Branko. 1963. “Measures of Symmetry for Convex Sets.” In *Convexity*, edited by Victor Klee, 7:233–70. Proceedings of Symposia in Pure Mathematics. Providence, RI: American Mathematical Society.




