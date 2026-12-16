# Near-perfect congruent packings by connected pieces in dimension three and higher (2010)

Alexey Kravatskiy  
Assisted by OpenAI Dot.

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

## Original question

A packing is **near-perfect** if the uncovered volume can be made arbitrarily small for a fixed input region and a fixed number of pieces. For three-dimensional regions, [Nandakumar, §2(6)](https://arxiv.org/pdf/1002.0122v3#page=3) asks about

> mutually congruent connected regions for any $N$ with no leftover or the leftover tending to $0$

The [January 2010 version, §2(3)](https://arxiv.org/pdf/1002.0122v1#page=2) discussed exact filling; the July version explicitly adds the approximation alternative. We prove that alternative. The suggested dense interweaving is made precise by a distance bound, not a requirement of topological linking. Exact tiling and the subsequent exact convex-versus-nonconvex question are distinct.

## Theorem

Let $d\ge3$, let $\Omega\subset\mathbb R^d$ be bounded, nonempty, connected and open, and let $N\ge1$. For all $\epsilon,\delta>0$, there are a compact finite union of closed boxes $P$ with connected interior and a nonzero vector $v$ such that the translates $P+jv$, $0\le j<N$, are pairwise disjoint subsets of $\Omega$, with
$
 \left|\bigcup_{j=0}^{N-1}(P+jv)\right|>|\Omega|-\epsilon,
 \qquad
 \sup_{x\in\Omega}\operatorname{dist}(x,P+jv)<\delta
 \quad(0\le j<N).
$

## Proof

Choose a bounded connected open $\Omega'$ with closure compact in $\Omega$, volume greater than $|\Omega|-\epsilon/3$, and containing a finite $\delta/3$-net of $\Omega$. First select finitely many closed boxes within $\Omega$ whose union has sufficient volume; then join their centers and the net points by finitely many polygonal paths inside $\Omega$ and take a thin open neighborhood of the resulting compact connected set. A finite net exists because $\Omega$ is bounded.

### Translated cores

Use cubes of side $\eta$ on a regular grid and set $v=\eta e_1$. Group the cubes into blocks of $N$ consecutive cubes in the first coordinate, with the same residue pattern throughout. Retain the closed blocks wholly inside $\Omega'$. For sufficiently small $\eta$ these omit less than $\epsilon/3$ of its volume, since every point of the open set eventually lies in a retained block. Each net point then belongs to a retained block of diameter $<\delta/3$. Also take $\eta$ small enough that every closed grid cube meeting $\Omega'$, together with its shifts by $kv$, $|k|\le N-1$, lies in $\Omega$, by the positive distance from $\overline{\Omega'}$ to $\mathbb R^d\setminus\Omega$.

Take concentric closed cores of side $(1-\alpha)\eta$ in the retained cubes, choosing $\alpha>0$ sufficiently small that the lost volume is less than $\epsilon/3$. Let $B$ be the union of the cores in the first position of each block. The $N$ translates $B+jv$ are disjoint and contain all the retained cores together. Their combined volume exceeds $|\Omega|-\epsilon$. Each translate has a core center in the same block as each net point, so $\sup_{x\in\Omega}\operatorname{dist}(x,B+jv)\le2\delta/3$.

### Connecting the cores

The one-dimensional grid skeleton of the closed cubes meeting $\Omega'$ is connected. The cubes' finite intersection graph is connected because otherwise disjoint closed unions would separate $\Omega'$; intersecting grid cubes share a vertex. Join the centers of the boxes of $B$ in any order by a polygonal path along this skeleton, with short access segments from the center to a vertex in its own grid cube. This path is compact in $S=\bigcap_{0\le j<N}(\Omega-jv)$ and misses $B+kv$ for $0<|k|\le N-1$. Indeed those boxes are strictly inside the other positional classes of grid cubes. Both conditions persist after small perturbations, fixing the marked centers. If there is only one core, no connection is needed.

Select a perturbation $\Gamma$ also disjoint from $\Gamma+kv$ for all those $k$. Put at least two free vertices between consecutive marked centers; repeated grid-vertex visits give distinct vertex variables. For nonadjacent segments, intersection after shifting one of them requires the endpoints to be affinely dependent. Each segment has at most one marked endpoint, and two marked endpoints after a shift are distinct because their first coordinates differ by multiples of $N\eta$. The four endpoints can be made affinely independent in dimension at least three. For adjacent segments with shared vertex $\xi$ and other endpoints $a,b$, the necessary dependence is of $a-\xi,v,b-\xi$. If $\xi$ is marked, both other endpoints are free; otherwise at least one other endpoint is free. The vectors can be made independent in either case. A segment and its own shift can only meet if the segment is parallel to $v$. These are finitely many proper algebraic conditions and can all be avoided by arbitrarily small perturbation.

### Thickening

The compact set $B\cup\Gamma$ lies in $S$ and is disjoint from its shifts $kv$, $0<|k|\le N-1$: core pairs are disjoint, the path misses shifted cores, and the path avoids its shifts. All these separations are positive. Cover the path by interiors of finitely many small closed boxes with centers on the path. Their union $T$ gives $P=B\cup T\subset S$ and preserves separation if the boxes are sufficiently small. The interiors of the boxes in $T$ cover the connected path, each meets it, and their union meets the interior of every core around its center. This gives a connected open set dense in $P$, so $P$ has connected interior. The core volume and distance bounds give the result.

## Related Work

Nandakumar cites [Gamow's interwoven worm channels](https://vinaire.me/wp-content/uploads/2023/06/gamow-infinity.pdf#page=70), *One Two Three… Infinity*, revised ed., pp. 53–54, Fig. 18. They illustrate intertwining but do not give a congruent finite packing for arbitrary regions. [Nandakumar's 2025 cube question](https://mathoverflow.net/questions/492841/) concerns exact partitions of a surface, with congruence after flattening. [Correia (2026)](https://doi.org/10.5281/zenodo.24804624) gives a solid with an exact nonconvex congruent bisection but no convex congruent bisection; the exhibited pieces have disconnected interiors. The [planar companion](https://mathnotslop.github.io/notes/nandakumar-near-perfect-connected-partitions/) proves a positive leftover for every scalene triangle when $N=2$ and both interiors must be connected.

## AI Usage

OpenAI Dot (Astra 6.3, Max reasoning) developed the argument, checked the sources, and drafted this note.

## AI Reviewers

An independent OpenAI Dot pass checked the connected grid skeleton, the algebraic path perturbation, and the thickening argument. The proof has not been formalized in Lean.
