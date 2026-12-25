# Divisible points of polytopes and the Hilbert cube (1986)

[Original source](https://electronicsandbooks.com/edt/manual/Magazine/I/Israel%20Journal%20of%20Mathematics%20IS/1986/54_3/fulltext08.pdf#page=14) · [PDF](note.pdf).

## Three questions from 1986

Wood’s paper (Wood 1986) associates a set $D(K)$ of divisible points to a compact convex set $K$. His Proposition 2 identifies these points as barycenters of pairs of mutually singular boundary probability measures. For a finite-dimensional polytope, Proposition 3 identifies them as the points belonging to the convex hulls of two disjoint subsets of the vertex set. Define the single-vertex-deletion core $$C(K)=\bigcap_{p\in\operatorname{vert}K}
 \operatorname{conv}(\operatorname{vert}K\setminus\{p\}).$$ Clearly $D(K)\subset C(K)$. Wood’s concluding remarks (p. 364) pose three questions:

1.  Conjecture 1: $D(K)=C(K)$ for an $n$-dimensional polytope with $m\ge 2n+2$ vertices, $n>1$.

2.  Conjecture 2: an affine $(m-n-1)$-flat that meets every facet of the $(m-1)$-simplex beyond its vertices must meet two disjoint positive-dimensional faces, for the same $n,m$.

3.  Describe $D(H)$ explicitly for the Hilbert cube $H$.

As Wood explains, the second conjecture implies the first via the barycentric fiber. The planar equality for polygons with at least six vertices is credited to Reay (Reay 1979) in Wood’s Example 1. Wood’s Theorem 3 establishes the equality for finite cubes. The two higher-dimensional questions have common negative answers; the third admits a simple exact threshold.

## The common finite-dimensional obstruction

> When do the divisible points equal the single-vertex-deletion core, and what is the divisible set of the Hilbert cube?

<div class="theorem">

**Theorem 1**. *For every $n\ge3$ and every $m\ge2n+2$, there exists an $n$-polytope $K$ with exactly $m$ vertices, even in affine general position, and $x\in\operatorname{int}C(K)\setminus D(K)$. Consequently, for the same parameters, there exists an affine $(m-n-1)$-flat meeting the relative interior of every facet of the $(m-1)$-simplex without meeting any pair of disjoint faces.*

</div>

<div class="proof">

*Proof.* Put $r=n-3$, with coordinates $(u,v,z)\in\mathbb R^2\times\mathbb R^r\times\mathbb R$. Choose five basal vertices $(b_i,0,0)$ where the $b_i$ are the unit regular pentagon vertices. The remaining $m-5$ points $(u_i,v_i,1)$ satisfy $\|(u_i,v_i)\|=1$, are distinct, and have the property that the convex hull of their $v$-coordinates contains $0$ in its interior even after removing any single one. For $r=0$ this is vacuous. For $r\ge1$ take two copies of the vertex set of a regular $r$-simplex of circumradius $1/2$ centered at zero in the $v$-space, choosing distinct planar completions to unit vectors. Extra points can be chosen arbitrarily, still distinct. There are enough slots, since $m-5\ge 2r+3$. The full list consists of vertices of its convex hull $K$, since the two layers are exposed faces and every point on either unit sphere is strictly exposed within that face. The basal plane, projected top simplex, and vertical separation show that $K$ has dimension $n$.

Set $t=1/10$ and $x=(0,0,t)$. Every hull of the five basal points after deletion of at most one contains the planar disk of radius $\delta=\cos(2\pi/5)>1/9$ centered at zero. Indeed, the angular gaps between consecutive retained points are at most $4\pi/5$, hence their supporting chords have distance at least $\delta$ from zero. The same lower bound holds for the distance from zero to any hull of at most two basal vertices, since each pair has shorter angular separation at most $4\pi/5$.

After deleting any one vertex from $K$, the remaining top vertices admit a combination $(\bar u,0,1)$ with all coefficients positive, by the interior property of their $v$-coordinates. (An interior point of a finite hull can be represented with every coefficient positive: assign tiny positive weights to every point, and correct the remaining target within the hull.) Also $\|\bar u\|\le1$. Then $$x=t(\bar u,0,1)+(1-t)(-t\bar u/(1-t),0,0).$$ Since $t/(1-t)=1/9<\delta$, the basal point is strictly interior to the retained planar hull and admits all positive coefficients there. Thus $x$ admits a strictly positive combination of every remaining vertex and belongs to the interior of the deleted-vertex hull; the retained list still spans $\mathbb R^n$. This proves $x\in\operatorname{int}C(K)$.

On the other hand, in any vertex representation of $x$ the total top weight is exactly $t$. Its normalized basal mean must have norm at most $t/(1-t)=1/9$. It therefore uses at least three of the five basal vertices. Two vertex-disjoint representations are impossible, proving $x\notin D(K)$. Interior membership in each deletion hull and exclusion from the finite union of hulls using at most two basal vertices are strict, so both persist under sufficiently small perturbations of the points, as does vertexhood. Perturbing to avoid the finitely many affine-dependence determinant zero sets gives general position.

Finally, write the resulting vertices as $p_1,\ldots,p_m$ and set $$\Delta=\{s\in\mathbb R^m:s_i\ge0,\ \sum_i s_i=1\},\qquad
 M=\{s:\sum_i s_i=1,\ \sum_i s_i p_i=x\}.$$ Affine spanning gives $\dim M=m-n-1$. The positive representation after deleting $p_i$ gives a point in the relative interior of the $i$th facet of $\Delta$. Every point of $M\cap\Delta$ has a support using at least three of the same five basal indices. Any two such supports intersect, whereas points in disjoint simplex faces have disjoint supports. Thus no pair of disjoint faces both meet $M$. ◻

</div>

The older planar obstruction of a pentagon is familiar; the two-layer construction ensures that the obstruction persists despite arbitrarily many vertices and full-dimensional interior-core membership.

## The exact Hilbert-cube threshold

<div class="theorem">

**Theorem 2**. *For $H=\{x=(x_i)\in\ell^2:|x_i|\le1/i\}$, $$D(H)=\left\{x\in H:\sum_{i\ge1}(1-i|x_i|)\ge2\right\},$$ with a divergent sum interpreted as $+\infty$.*

</div>

<div class="proof">

*Proof.* The extreme points of $H$ are the product of coordinate endpoint pairs. Fix $x\in H$, choose $\sigma_i\in\{\pm1\}$ with $\sigma_i x_i=|x_i|$, and put $q_i=(1-i|x_i|)/2$. The favored extreme point is $(\sigma_i/i)_i$. Boundary probability measures representing $x$ correspond precisely to laws of random subsets $J\subset\mathbb N$ with $\Pr(i\in J)=q_i$, through the map that reverses each favored sign in $J$. The map from the compact Cantor product to the extreme boundary is continuous in $\ell^2$, and the coordinate expectations characterize the barycenter. These laws are Radon probabilities.

If $\sum_iq_i<1$, the union bound gives $\Pr(J=\varnothing)\ge1-\sum_iq_i>0$ for every representing law. Thus no two are mutually singular, so $x\notin D(H)$ by Wood’s Proposition 2.

If $\sum_iq_i>1$, some finite prefix already has sum at least one. Wood’s Theorem 3 for a finite cube gives two mutually singular laws with those prescribed prefix marginals; attach the same independent tail Bernoulli product with the remaining marginals. The two full laws stay mutually singular.

For the remaining case $\sum_iq_i=1$, let $\mu$ put mass $q_i$ on the singleton $J=\{i\}$. Partition $[0,1)$ into consecutive half-open intervals $I_i$ of lengths $q_i$ (ignore zero-length intervals). Choose $U$ uniformly in $[0,1/2)$ and let $J'$ be the pair of indices of the intervals containing $U$ and $U+1/2$. These indices are distinct since every $q_i\le1/2$; the probability that a given $i$ belongs to the pair is $2q_i$. Let $\nu$ put probability $1/2$ on the empty set and $1/2$ on $J'$. Both $\mu$ and $\nu$ have marginals $q_i$, but $\mu$ is supported on singleton sets and $\nu$ on empty sets or pairs. They are mutually singular. Proposition 2 completes the proof. ◻

</div>

The formula also holds for compact countable boxes $\prod_i[-a_i,a_i]$ in $\ell^2$ with $a_i>0$ and $\sum a_i^2<\infty$, replacing $i|x_i|$ with $|x_i|/a_i$. Wood’s finite-prefix result already covers the strict sufficient case. The new argument supplies the infinite-support necessity and the critical equality case.

## Scope and related results

Reay’s earlier weaker convex-hull conjecture, mentioned by Wood, asks for $\operatorname{conv}D(K)=C(K)$; we do not assert that it is refuted by our construction. Avis (Avis 1993) studied a related higher-part core/divisibility gap ($3$ parts), and the later Tverberg-depth literature discusses such distinctions (Har-Peled and Zhou 2020). Our first two answers use two parts, all points extreme, every allowed vertex count, and a point in the interior of the core. The Hilbert-cube classification is a separate argument. The proofs make no claim of absolute historical priority.

## AI Usage

OpenAI Dot generated the mathematical constructions, proofs, literature checks and manuscript draft autonomously.

## AI Reviewers

A separate coordinating OpenAI Dot independently checked the original source, the finite geometric and simplex-fiber arguments, and the singular-coupling argument on 25 December 2026. No formal proof-assistant verification or independent human review is claimed.

<div id="refs" class="references csl-bib-body hanging-indent" entry-spacing="0">

<div id="ref-avis" class="csl-entry">

Avis, David. 1993. “The m-Core Properly Contains the m-Divisible Points in Space.” *Pattern Recognition Letters*. <https://doi.org/10.1016/0167-8655(93)90138-4>.

</div>

<div id="ref-hpz" class="csl-entry">

Har-Peled, Sariel, and Timothy Zhou. 2020. “Improved Approximation Algorithms for Tverberg Partitions.” <https://sarielhp.org/research/papers/20/tverberg/triangle_cover.pdf>.

</div>

<div id="ref-reay" class="csl-entry">

Reay, John R. 1979. “Several Generalizations of Tverberg’s Theorem.” *Israel Journal of Mathematics* 34: 238–44. <https://doi.org/10.1007/BF02760885>.

</div>

<div id="ref-wood" class="csl-entry">

Wood, G. R. 1986. “Divisible Points of Compact Convex Sets.” *Israel Journal of Mathematics* 54 (3): 351–65. <https://electronicsandbooks.com/edt/manual/Magazine/I/Israel%20Journal%20of%20Mathematics%20IS/1986/54_3/fulltext08.pdf#page=14>.

</div>

</div>
