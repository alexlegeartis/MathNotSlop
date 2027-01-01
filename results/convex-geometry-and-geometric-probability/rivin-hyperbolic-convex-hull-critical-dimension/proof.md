# Critical-dimensional ideal sets with finite hyperbolic hull volume (2007/2009)

Note 1365 · Alexey Kravatskiy · Research led by OpenAI Dot

First published 25 December 2026; revised 1 January 2027.

## Abstract

We prove that for every integer $m\ge1$ there is a compact ideal set of Hausdorff dimension $m$ and zero $m$-dimensional Hausdorff measure in hyperbolic space of dimension $2m+1$, whose convex hull has nonempty interior and finite positive volume. Its ideal boundary is exactly the given set. This answers Rivin's Question 9.2 (2007/2009) in dimension three.

Rivin [3, Question 9.2, p. 1312; arXiv v1, p. 16] asks whether a set on the ideal boundary of hyperbolic three-space can have Hausdorff dimension one and finite hyperbolic hull volume. His introduction emphasizes the nondegenerate regime $0<V(C)<\infty$. Theorem 9.1 constructs examples of every subcritical dimension below one, and Section 10 discusses higher-dimensional subcritical examples.

At the critical dimension, the size of the horizontal neighborhoods alone is not enough: their rate of decay must compensate for the singular hyperbolic volume density. We arrange this by combining internally separated self-similar sets whose dimensions increase to the critical dimension, and making their initial scales decrease sufficiently quickly. Supporting hemispheres give a further quadratic restriction in the transverse directions. Together they make the volume summable.

**Theorem 1.** For every integer $m\ge1$ there is a compact subset $S$ of the ideal boundary of $\mathbb H^{2m+1}$ with Hausdorff dimension $m$ and $\mathcal H^m(S)=0$, whose hyperbolic convex hull has nonempty interior and finite positive volume. Its ideal boundary is exactly $S$.

**Proof.**

Write $d=2m+1$, and use upper half-space coordinates $(x,t)=(u,z,t)\in\mathbb R^m\times\mathbb R^m\times(0,\infty)$. The metric is $t^{-2}(du^2+dz^2+dt^2)$; its volume density is therefore $t^{-d}$ with respect to Lebesgue measure. The ideal boundary is the one-point compactification of the horizontal plane. We shall construct a compact finite-coordinate ideal set $T$ and use also the ideal point at infinity.

Let $C$ be the intersection of vertical halfspaces and exterior hemispheres whose closed ideal halfspaces contain $T$ and infinity. This is precisely the hyperbolic convex hull. To make the model identification explicit, write the Klein coordinates as

$$
 \kappa(x,t)=\frac{(2x,\,|x|^2+t^2-1)}{1+|x|^2+t^2}.
$$

For $t>0$, the image is in the open unit ball, since $1-|\kappa(x,t)|^2=4t^2/(1+|x|^2+t^2)^2$; the inverse at $(v,s)$ is
$$
 x=\frac v{1-s},\qquad t=\frac{\sqrt{1-|v|^2-s^2}}{1-s}.
$$
The ideal point at infinity maps to the north pole. For any supporting inequality $w_h\cdot v+w_s s\le b$ containing that pole, $k=b-w_s\ge0$. Multiplying by $1+|x|^2+t^2$ gives
$$
 2w_h\cdot x\le k(|x|^2+t^2)+b+w_s.
$$
If $k=0$ this is a vertical halfspace. Otherwise it is the exterior of the hemisphere with center $c=w_h/k$ and squared radius $|c|^2-(b+w_s)/k$ (vacuous if that number is nonpositive). Conversely each such vertical or exterior hemispherical halfspace comes from a linear inequality of this form. Since geodesics in the Klein model are chords, Euclidean separation and compactness of the convex hull of a compact set in finite dimensions identify the image of $C$ with the Euclidean convex hull of the corresponding sphere set intersected with the open unit ball. Thus it suffices to estimate volume in the upper half-space model.

### The critical ideal set

For $n\ge0$, put $L=n+2$, $q_n=2^{-L}$, and choose an initial length
$$
 a_n=2^{-[(2m+1)L+n]}.
$$
On the cube $[0,a_n]^m$ use the maps
$$
 \phi_e(x)=q_n x+2a_n q_n e,\qquad
 e\in\{0,1,\ldots,2^{L-1}-1\}^m.
$$
The images of the cube are pairwise disjoint; distinct digits differ in some coordinate by at least one, in which coordinate the images are separated by a gap of length at least $a_nq_n$. The largest coordinate of any image is $(2^L-1)a_nq_n<a_n$. These maps are similarities of common ratio $q_n$. In particular, the image of the open cube under each map is contained in the open cube, and these images are disjoint, verifying the open-set condition. The separated self-similar-set theorem of Hutchinson [1, §§3.1(3), 3.2(1), 5.3(1)] yields a nonempty compact invariant set $K_n$ in the cube with
$$
 \dim_H K_n=\frac{\log(2^{(L-1)m})}{\log(2^L)}
 =m\frac{L-1}{L}<m.
$$
At depth $j$, iteration of invariance covers $K_n$ by $2^{(L-1)mj}$ cubes of side $R=a_nq_n^j$; denote their lower corners by $a$. These precise covers, rather than a bound on dimension alone, will control the volume.

Let $F$ be the union of all $K_n$, the origin, and the $m$ coordinate unit vectors in $\mathbb R^m$. Since $a_n\to0$, any sequence escaping the finitely many larger components tends to the origin. A sequence in the remaining finitely many compact components has a convergent subsequence there. Hence $F$ is compact. Its dimension equals $m$, because the dimensions of the components approach $m$, and $\mathcal H^m(F)=0$ by countable subadditivity. Put
$$
 T=(F\times\{0\})\cup\{p_1,\ldots,p_m\},
 \qquad p_i=(0,e_i).
$$
Here $e_i$ is the $i$-th coordinate unit vector. The added normal points give full dimension without changing the critical dimension or measure. The boundary set $S$ is the stereographic image of $T$, together with the north pole. The boundary map is $\kappa(x,0)$, and its squared chord distance is
$$
 |\kappa(x,0)-\kappa(y,0)|^2
 =\frac{4|x-y|^2}{(1+|x|^2)(1+|y|^2)}.
$$
On the bounded set $T$, this preserves dimension and the vanishing of the critical measure. Consequently $S$ is compact, $\dim_H S=m$, and $\mathcal H^m(S)=0$.

### Restrictions imposed by supporting hemispheres

Every horizontal coordinate of every point in $C$ belongs to $[0,1]$, by the vertical supporting halfspaces. Furthermore, for each $(x,t)\in C$ there is $y\in T$ with $|x-y|<2t$. If not, the hemisphere of radius $2t$ centered at $x$ avoids all of $T$, but $(x,t)$ lies inside it.

Suppose first that the near point is $y=(f,0)$ for $f\in F$, so $|u-f|<2t$, $|z|<2t$. For each normal coordinate $j$, consider the two hemispheres of radius $1/4$ centered at $(u,\pm e_j/4)$. They avoid $F\times\{0\}$; they also avoid all $p_i$, since each differs from the center by at least $3/4$ in a normal coordinate. The hull point lies in the exterior of both hemispheres, so
$$
 t^2+|z|^2\mp z_j/2\ge0,\qquad |z_j|\le10t^2.
$$
Thus tangential displacements are of order $t$, but all normal displacements are of order $t^2$.

If instead $y=p_i$, use the same pairs of tangent hemispheres centered at $p_i\pm e/4$ for each of the $2m$ horizontal coordinate directions $e$. They avoid all other points of $T$, since $p_i$ differs from them in a normal coordinate by one, and the displaced center differs in that coordinate by at least $3/4$. The exterior inequalities with $|x-p_i|<2t$ give
$$
 |(x-p_i)_j|\le 10t^2
$$
for every horizontal coordinate. This is a quadratic restriction in all horizontal directions.

### Summing the volume

For $0<q<1$, in the height interval $Rq\le t\le R$ consider the box given by $|u_i-a_i|\le3R$, $|z_i|\le10R^2$. Its hyperbolic volume is at most
$$
 (6R)^m(20R^2)^mR(Rq)^{-d}
 =120^m R^m q^{-d}.
$$
Similarly the box with all $2m$ horizontal coordinates within $10R^2$ of an isolated point has volume at most $400^m R^{2m}q^{-d}$. These estimates are obtained by bounding the density by its value at the lower end of the height interval and using the product of the interval lengths.

For heights $t\ge1$, the horizontal coordinates are bounded, so the slabs $2^k\le t\le 2^{k+1}$ have total volume bounded by a constant times $\sum_{k\ge0}2^{-2mk}<\infty$.

For heights $0<t\le1$, first cover points near isolated normal points, or near the finitely many tangential anchors. Use dyadic intervals $R/2\le t\le R=2^{-k}$ and the corresponding boxes just estimated. Their total volume is finite as the ratios are $2^{-2m}$ and $2^{-m}$. At a given height, a near point in any $K_n$ with $a_n\le t$ is also covered by the box at the origin: each of its coordinates is at most $a_n\le t$, so $|u_i|\le3t$. This handles the entire tail of small components without counting infinitely many boxes at one height.

It remains to consider near points in a component $K_n$ at heights $t\le a_n$. Choose $j\ge0$ with $Rq_n\le t\le R=a_nq_n^j$, and a depth-$j$ cube containing the near point. Its lower corner $a$ satisfies $|u_i-a_i|\le2t+R\le3R$; the normal coordinates satisfy the earlier quadratic restriction. There are $2^{(L-1)mj}$ such cubes. Hence their total contribution at this height scale is at most
$$
 \begin{aligned}
 120^m 2^{(L-1)mj}(a_nq_n^j)^m q_n^{-d}
 &=120^m 2^{dL}a_n^m 2^{-mj}\\
 &\le120^m\,2^{-n-j}.
 \end{aligned}
$$
The last inequality follows from $a_n=2^{-(dL+n)}$ and $m\ge1$. Summing over $n,j\ge0$ is now a convergent product of two geometric series. The preceding cases cover the entire hull, proving finiteness of its volume.

### Positive volume and the ideal boundary

The origin and every positive horizontal coordinate unit vector belong to $T$. Thus every horizontal point $x$ with nonnegative coordinates and coordinate sum at most one is a convex combination $x=\sum_v\lambda_v v$ of these points. Every vertical constraint valid for $T$ holds for $x$. For an exterior hemisphere of center $c$ and radius $r$ avoiding $T$, averaging the inequalities over these vertices gives
$$
 r^2\le \sum_v\lambda_v |v-c|^2
 = |x-c|^2+\sum_v\lambda_v |v|^2-|x|^2
 \le |x-c|^2+1.
$$
Hence $(x,t)\in C$ whenever $t\ge1$. In particular, with $\varepsilon=1/(8m)$, the box with all horizontal coordinates in $[\varepsilon,2\varepsilon]$ and $1\le t\le2$ is contained in the hull. Its interior is nonempty and its measure is positive. 

Finally, every vertical ray above a point of $T$ lies in the hull: each supporting hemisphere is already avoided at the ideal endpoint and increasing height strengthens the exterior inequality. Conversely, for any sequence of hull points with horizontal coordinates tending to a finite ideal point and heights tending to zero, the near-ideal bound $|x-y|<2t$ and closedness of $T$ force that limiting ideal point to lie in $T$. Infinity is approached on any of the vertical rays. Therefore the ideal boundary is exactly $S$. The case $m=1$ answers Question 9.2 affirmatively.
$\square$

## Related work

The separated digit cubes are rescaled alternating-grid carpets as in Rivin [3, Corollary 10.2, p. 1314; arXiv v1, p. 18]; the countable union and the scales chosen for the summable volume estimate are the additional steps here. MacMahon [2, Corollary 3.6] proves that closed noncircular sets of positive one-dimensional Hausdorff measure have infinite hull volume in dimension three. His Remark 3.8 describes critical-dimensional sets for which his sufficient packing condition fails, and Section 4 shows that the condition is not necessary for infinite volume. His Theorem 1.2 also gives a dichotomy for a single planar self-similar set: its hull volume is zero or infinite, and is zero precisely in the circular case. Our set is constructed from a countable union of subcritical self-similar sets of increasing dimension, with finitely many additional points; it is not one self-similar set at the critical dimension. We obtain finite positive volume itself, not just convergence of a sufficient-test series. There is no assertion about even-dimensional endpoints or a classification of all finite-volume hulls.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/3b58c7f517ee81874c18d3722877f1f12c17333a/results/convex-geometry-and-geometric-probability/rivin-hyperbolic-convex-hull-critical-dimension/lean) verifies the complete theorem in the upper half-space and Klein coordinate models: actual Hausdorff measures, compactness, dimension transfer, exact supporting constraints and ideal boundary, positive finite volume for the actual weighted Lebesgue measure and nonempty interior. The Riemannian metric construction itself is not formalized. The sole explicit established input is Hutchinson's compact invariant-set existence and dimension theorem for internally separated affine similarities [1, §§3.1(3), 3.2(1), 5.3(1)]; all hypotheses are verified for our maps.

The dimension formula under the open-set condition has also been formalized in [PaperLib](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Dynamics/IteratedFunctionSystem/OpenSetCondition/EuclideanMoran.lean#L472), and the digit-restricted special case in [Tau Ceti](https://github.com/TauCetiProject/TauCeti/blob/6d66d00c2e2a2244b6ed6bd155aec6847ecf84cd/TauCeti/Topology/MetricSpace/IteratedFunctionSystem/DigitRestricted.lean#L189). Rescaling by $a_n$ gives our digits $2e$ in base $2^L$, so the latter covers the dimension calculation. These are ingredient results; neither is imported to discharge the explicit input. All eighteen modules were independently replayed and the eighteen reported conclusions use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the original construction, the alternative argument and the formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, established input, formal coverage and prior results. This is not human peer review.

## Revision history

The alternative proof replaces the earlier nonstationary Cantor construction and Klein shell integral by a countable union of subcritical self-similar sets and estimates using supporting hemispheres. It retains the full odd-dimensional theorem and makes the vanishing of the critical measure explicit in every odd dimension. The earlier optional observation about ideal tetrahedra is not needed for this proof. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/a2ec9c653bc624277d88de4ee1576da6fc869dbd/results/convex-geometry-and-geometric-probability/rivin-hyperbolic-convex-hull-critical-dimension/note.pdf).

## References

**[1]** John E. Hutchinson. Fractals and self-similarity. *Indiana University Mathematics Journal*, 30(5):713–747, 1981. [doi:10.1512/iumj.1981.30.30055](https://doi.org/10.1512/iumj.1981.30.30055).

**[2]** Cameron MacMahon. Convex hull volumes in hyperbolic 3-space. [arXiv:2604.27291v2](https://arxiv.org/abs/2604.27291v2), 2026.

**[3]** Igor Rivin. Asymptotics of convex sets in Euclidean and hyperbolic spaces. *Advances in Mathematics*, 220(4):1297–1315, 2009. [doi:10.1016/j.aim.2008.11.014](https://doi.org/10.1016/j.aim.2008.11.014) · [arXiv:0801.0077v1](https://arxiv.org/abs/0801.0077v1).
