# A uniform improvement for inside-out polygon dissections (2024)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

Every simple polygon with $n\ge5$ vertices admits an inside-out dissection into at most $2n+1-\max\{\lceil(n-4)/4\rceil,\lceil(n-5)/3\rceil\}$ pieces. The previous general bound $2n+1$ is never sharp, and its leading coefficient can be reduced from $2$ to $5/3$. The construction uses half-turn parallelograms along selected edges and pairs of thin triangles on remaining edges.

## Original question
An inside-out dissection of a simple polygon partitions it into polygons with disjoint interiors that can be reassembled by rotations and translations into a congruent polygon, with no positive-length segment of the original boundary remaining on the new boundary. Isolated point coincidences are allowed. Akpanya, Rivkin and Stock [Akpanya–Rivkin–Stock 2024, Section 4, p. 4](https://arxiv.org/pdf/2411.06584v1#page=4) proved a general $2n+1$ bound and asked:

> Can general $n$-gons be done with less than $2n+1$ pieces?

Their expanded paper [Akpanya–Rivkin–Stock 2025, Section 5(1), p. 76](https://cccg.ca/proceedings/2025/CCCG2025-Proceedings.pdf#page=87) reposes the sharpness question. Write $I(n)$ for the maximum, over simple $n$-gons, of the minimum number of pieces in such a dissection.

**Theorem 1.** For every $n\ge5$,

$$
I(n)\le 2n+1-\max\left\{\left\lceil\frac{n-4}{4}\right\rceil,
\left\lceil\frac{n-5}{3}\right\rceil\right\}
\le\frac{5n+8}{3}.
$$

Also $I(n)<2n+1$ for $n=3,4$.

The statement concerns general simple polygons; it does not assert an exact minimum or a constant bound for all polygons.

## Local construction
Orient the boundary counterclockwise, with vertices $v_i$, edges $e_i=[v_i,v_{i+1}]$, and cyclic indices. First omit redundant straight-angle vertices. Let $\alpha_i\in(0,2\pi)$ be the interior angle and $\delta_i=\pi-\alpha_i$ the signed exterior angle, so $\sum_i\delta_i=2\pi$.

Select some edges to receive a single parallelogram rather than a pair of triangles. For each selected edge choose an angle $\phi_i$ satisfying

$$
0<\phi_i<\pi,\qquad \phi_i<\alpha_i,\qquad \pi-\phi_i<\alpha_{i+1}.\tag{1}
$$

At a vertex $v_i$ where both incident edges are selected require also

$$
(\pi-\phi_{i-1})+\phi_i<\alpha_i,
\quad\text{equivalently}\quad \phi_i-\phi_{i-1}<-\delta_i.\tag{2}
$$

In the local sector measured counterclockwise from the outgoing ray to the backward incoming ray, the outgoing strip occupies angular width $\phi_i$ adjacent to the outgoing ray, and the incoming strip has width $\pi-\phi_{i-1}$ adjacent to the backward ray. Conditions (1) and (2) ensure that these sectors are strictly inside the polygon and have a positive gap. This also applies at a reflex vertex, where the sector width exceeds $\pi$.

For a selected edge $AB$, let $u$ be a unit vector at angle $\phi_i$ to the forward direction. For sufficiently small $h>0$ cut off the parallelogram $A,B,B+hu,A+hu$. A half-turn about its center leaves its support unchanged and exchanges the base $AB$ with the translated inner edge. The former boundary segment is thus moved to an internal cut.

For an unselected edge choose coordinates $A=(0,0)$, $B=(\ell,0)$, with the polygon locally above the edge. Write $M=(\ell/2,0)$ and choose a sufficiently small $\theta>0$. Put

$$
C=\tfrac\ell2(\cos\theta,\sin\theta),\quad
D=(\ell,0)+\tfrac\ell2(-\cos\theta,\sin\theta).
$$

The triangles $AMC$ and $BMD$ have disjoint interiors and meet at $M$. Indeed the first has horizontal coordinates at most $\ell/2$ and the second at least $\ell/2$. Rotation by $\pi-\theta$ sending $A$ to $B$ sends $M$ to $D$ and $C$ to $M$; its inverse sends the second triangle to the first. These motions exchange the supports and send the bases $AM,BM$ to the internal cuts $BD,AC$. This is the thin-triangle construction in [Akpanya–Rivkin–Stock 2025, Theorem 1](https://cccg.ca/proceedings/2025/CCCG2025-Proceedings.pdf#page=87).

**Lemma 1**. *For every selection satisfying (1)--(2), the pieces can be made sufficiently thin that they have disjoint interiors and the remaining part is one nondegenerate simple polygon. If $m$ edges are selected, the dissection has $2n+1-m$ pieces.*

*Proof.* Choose small disjoint closed disks around the vertices, so that the polygon in each disk is exactly the local angular sector and no nonincident edge meets the disk. In each sector the selected strips have the strictly separated directions above. Choose the triangle angles at unselected edges sufficiently small that they occupy arbitrarily small angular sectors and leave a positive gap from the other incident piece. The parallelogram near an endpoint is contained in the sector between the edge ray and its lateral direction, and a triangle near its endpoint is contained between its edge ray and its tilted equal side. Away from the vertex disks the truncated edges are compact, separated from one another and from nonincident edges, and each has a uniform inward collar. Taking all strip widths and triangle angles sufficiently small puts the pieces inside the polygon with disjoint interiors and leaves a fixed interior point outside all pieces.

Replace each oriented edge $AB$ in the boundary cycle by $A,A+hu,B+hu,B$ for selected edges and by $A,C,M,D,B$ for unselected edges. The replacement paths are simple and lie inside the polygon except for their endpoints and the unselected midpoints. By the disjoint collars and strict gaps, their concatenation is a simple closed polygonal curve $\Gamma$. As oriented polygonal chains the original boundary is the sum of $\Gamma$ and the counterclockwise boundaries of the removed convex pieces: the internal cut edges cancel. At the interior point outside the pieces the winding number of $\Gamma$ is therefore $1$. Additivity of winding numbers away from the boundaries shows that the original interior is the union, up to its cut boundaries, of the interior of $\Gamma$ and the interiors of the pieces. Its remaining part is the closed Jordan polygon bounded by $\Gamma$. It meets the old boundary only at finitely many vertices and midpoints.

The parallelograms remain in place after their half-turns, the two triangles on each other edge exchange supports, and the remaining polygon remains fixed. Every old positive-length boundary segment moves to an interior cut. The piece count is $m+2(n-m)+1=2n+1-m$. ◻

## Selecting edges
Let $s$ be the number of reflex vertices and $D_+=\sum_i\max(\delta_i,0)$. As each negative turn has magnitude less than $\pi$,

$$
D_+=2\pi+\sum_{\delta_i<0}(-\delta_i)\le(s+2)\pi.\tag{3}
$$

First select every edge whose starting vertex is reflex. In each maximal reflex run, all its internal and final outgoing edges are selected. If the convex angle at the end of the run is $\beta$, choose the same relative angle $\phi\in(\pi-\beta,\pi)$ for all the selected edges there. Conditions (1) hold at all endpoints, and the joint occupied width $\pi$ is less than every reflex angle. Distinct runs share no vertices of their selected edge sets. Thus $s$ edges may be selected.

A single edge $e_i$ admits (1) precisely when $\alpha_i+\alpha_{i+1}>\pi$. Call these edges favorable. An unfavorable edge joins two convex vertices whose positive turns sum to at least $\pi$. If there are $b$ unfavorable edges, then $b\pi\le2D_+$, since each vertex occurs in at most two such edges. Thus there are at least $n-2s-4$ favorable edges. When $b>0$, their components are paths in the boundary cycle, so an endpoint-disjoint matching selects at least half the favorable edges, with (2) vacuous. Combining this construction and the reflex construction by choosing the larger, we obtain at least

$$
\max\{s,(n-2s-4)/2\}\ge(n-4)/4
$$

selected edges. If $b=0$, a matching of the cycle has $\lfloor n/2\rfloor$ edges and suffices. In either case the integral count is at least $\lceil(n-4)/4\rceil$.

## A stronger selection by signed turns
Choose an arbitrary starting vertex and consider the list $v_1,\ldots,v_n$, leaving the closing edge unselected. A consecutive block $v_a,\ldots,v_b$ is admissible if

$$
\sum_{j=u}^{v}\delta_j<\pi\qquad(a\le u\le v\le b).\tag{4}
$$

Every singleton is admissible.

**Lemma 2**. *All internal edges of an admissible block can be selected simultaneously.*

*Proof.* Choose $\varepsilon>0$ small enough that every consecutive sum of $\delta'_j=\delta_j+\varepsilon$ is at most $\pi-\gamma$ for some $\gamma>\varepsilon/2$. This is possible by the finitely many strict inequalities in (4). Define $p_{a-1}=0$ and

$$
p_i=\max(0,p_{i-1}+\delta'_i)\qquad(a\le i\le b).
$$

Expanding the recurrence shows that $p_i$ is the maximum of zero and the consecutive sums ending at $i$, and hence $0\le p_i\le\pi-\gamma$. For each internal edge $e_i$ set $\phi_i=\pi-p_i-\varepsilon/2$. Then $0<\phi_i<\pi$, and $p_i\ge\delta_i+\varepsilon$ gives $\phi_i<\alpha_i$. Also $p_{i+1}\ge p_i+\delta_{i+1}+\varepsilon$ and $p_{i+1}<\pi$ give $\phi_i>\delta_{i+1}$, the remaining part of (1). Finally $p_i-p_{i-1}\ge\delta_i+\varepsilon$ implies $\phi_i-\phi_{i-1}<-\delta_i$, as required by (2). ◻

Greedily partition the linear list into maximal admissible consecutive blocks. If $K$ blocks result, select the $n-K$ internal edges of the blocks. No selected edges in distinct blocks share a vertex, since the crossing edges are unselected. Each of the $K-1$ greedy cuts was forced by some consecutive interval in the preceding block and the first vertex of the next block with signed-turn sum at least $\pi$. That interval ends at the newly considered vertex, since the preceding block was admissible. Intervals for distinct cuts overlap at most at the first vertex of a block; any vertex occurs in at most two. Therefore

$$
(K-1)\pi\le\sum_{J}\sum_{j\in J}\delta_j
\le 2D_+\le 2(s+2)\pi,
$$

where the outer sum is over the forced intervals. Thus $K\le2s+5$, so the number selected is at least $n-2s-5$. Comparing with the separate reflex construction yields at least

$$
\max\{s,n-2s-5\}\ge(n-5)/3
$$

selected edges. Taking ceilings, and using the first construction and Lemma 1, proves the displayed bound in Theorem 1.

For $n=3$ we use the known four-piece triangle dissection [O'Rourke 2014](https://mathoverflow.net/questions/186332/inside-out-polygonal-dissections); for $n=4$ triangulate into two triangles and use that dissection on each, with at most eight pieces. Each triangle reassembles in place, moving the original boundary segments to its interior cuts. Both counts are strictly below $2n+1$. If consecutive collinear vertices are allowed, delete redundant vertices first. The bound for $n\ge5$ is nondecreasing (the maximum of the two ceiling functions increases by at most one at each step), and its initial value is $10$, exceeding the small-$n$ bounds. This proves Theorem 1 also with that convention.

## Related Work
O'Rourke's 2014 MathOverflow discussion [O'Rourke 2014](https://mathoverflow.net/questions/186332/inside-out-polygonal-dissections) initiated the triangle problem in this form. The comments by Masked Avenger give the general thin-triangle construction, and the answers and comments by Aaron Meyerowitz and Masked Avenger give four pieces for a triangle. Nandakumar [Nandakumar 2020](https://nandacumar.blogspot.com/2020/03/on-inside-out-dissections-of-polygons.html) uses half-turn parallelograms and triangle swaps along the boundary of a convex polygon in an investigation of total cut length. The individual motions used here thus have precedents; the signed-turn selection and the uniform count bound are the contributions of this note.

Akpanya, Rivkin and Stock [Akpanya–Rivkin–Stock 2024](https://arxiv.org/pdf/2411.06584v1#page=4); [Akpanya–Rivkin–Stock 2025](https://cccg.ca/proceedings/2025/CCCG2025-Proceedings.pdf#page=87) obtain the general bound $2n+1$ and stronger results for regular polygons. A recent public construction [4454aa 2026](https://github.com/4454aa/inside-out-dissections/tree/45c212dc568b9168e98ac99e407c7a351b4fedd9), Section 2.2, gives at most seven pieces for convex polygons and at most $7(s+1)$ for a simple polygon with $s$ reflex vertices. These estimates are stronger in their intended range but do not alone give a uniform improvement over $2n+1$ when $s$ can be large. Our bound concerns all simple polygons, not the optimum for convex or regular ones. Hinged dissections [Eppstein 2001](https://arxiv.org/abs/cs/0106032); [Abbott et al. 2012](https://doi.org/10.1007/s00454-010-9305-9) concern different constraints and do not impose the inside-out condition used here.

## AI Usage

OpenAI Dot developed the construction, proved the angular selection criterion, and prepared the exposition after checking the relevant sources.

## AI Reviewers

A separate OpenAI Dot researcher checked the original question, the geometric construction and the signed-turn arguments, and examined the relevant prior work.

## References

- [Akpanya–Rivkin–Stock 2024](https://arxiv.org/pdf/2411.06584v1#page=4)
- [Akpanya–Rivkin–Stock 2025](https://cccg.ca/proceedings/2025/CCCG2025-Proceedings.pdf#page=87)
- [O'Rourke 2014](https://mathoverflow.net/questions/186332/inside-out-polygonal-dissections)
- [Nandakumar 2020](https://nandacumar.blogspot.com/2020/03/on-inside-out-dissections-of-polygons.html)
- [4454aa 2026](https://github.com/4454aa/inside-out-dissections/tree/45c212dc568b9168e98ac99e407c7a351b4fedd9)
- [Eppstein 2001](https://arxiv.org/abs/cs/0106032)
- [Abbott et al. 2012](https://doi.org/10.1007/s00454-010-9305-9)
