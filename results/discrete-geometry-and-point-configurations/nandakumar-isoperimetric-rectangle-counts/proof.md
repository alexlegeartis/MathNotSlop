# The questions

*Priority correction (27 December 2026):* the exact count classification had been established by [Köksal Berkay Denktaş on 19 December 2026](https://doi.org/10.5281/zenodo.25424159). This note gives an alternative proof.

[Nandakumar (2013), §3, p. 4](https://arxiv.org/pdf/1307.3472v1#page=4) asked whether a rectangle could be dissected into fewer than seven equal-perimeter rectangles with different areas, and whether such dissections could have arbitrarily many tiles. The two clauses say that “no such rectangular layouts can be made with less than 7 isoperimetric tiles” and question layouts with the “number of isoperimetric tiles arbitrarily large.” The former concerns arbitrary rectangular layouts, not only spirals. Equal perimeter makes different areas equivalent to noncongruence.

<div class="theorem">

The attainable nontrivial tile counts are exactly the integers $n\ge7$. For every such integer there is a dissection with integer tile and outer side lengths.

</div>

# The lower bound

Normalize the common half-perimeter to one. The tiles have parallel axes: adjacency along a nonzero boundary segment forces common axes, and the adjacency graph is connected by joining interior points with paths avoiding the finitely many vertices. Some tile shares an edge segment with the outer rectangle.

Make a directed graph of the maximal connected horizontal segments formed by tile edges. A tile is an edge from the segment containing its bottom to the segment containing its top. Vertices are indexed by nondecreasing heights $y_0=0,y_1,\ldots,y_{k+1}$, with ties in arbitrary order; the source and sink are precisely the full bottom and top edges. There are $k$ internal vertices. Every edge $ij$ strictly increases height and represents a rectangle of height $y_j-y_i$ and width $1-y_j+y_i$. Parallel edges would give congruent tiles, so this graph is simple. At an internal vertex, widths of the incoming tiles sum to those of the outgoing tiles since both shores cover the same horizontal segment. Both degrees are positive; an internal vertex of total degree two would force congruent incoming and outgoing rectangles. Hence $3k+2\le2n$.

Suppose $2\le n\le6$. Then $k\le3$. If $k=0$, simplicity allows only one tile, and if $k=1$ the internal vertex has degree at most two. If $k=2$, each internal vertex has degree at least three, so the five edges $01,02,12,13,23$ are forced. If $k=3$, write $e_i$ for the number of edges between interior vertices and $e_b$ for the edges connecting them to the boundary. Their degree sum is $2e_i+e_b\le3+n\le9$, so equality forces $n=6$, all three interior-to-interior edges, and exactly one boundary edge incident to each interior vertex. The lowest and highest interior vertices must receive $01$ and $34$. After reflecting top and bottom if necessary, the middle one receives $02$, giving precisely $01,02,12,13,23,34$.

In both remaining cases conservation at vertices one and two yields $$\begin{aligned}
 1-y_1&=(1-y_2+y_1)+(1-y_3+y_1),\\
 (1-y_2)+(1-y_2+y_1)&=1-y_3+y_2.
\end{aligned}$$ Adding gives $y_3=y_1+y_2$, so tiles $01$ and $23$ have equal heights and widths. This contradiction proves the lower bound. No rationality or general-position hypothesis was used.

# A Fibonacci construction for all counts

Let $F_1=F_2=1$, $F_{r+2}=F_{r+1}+F_r$. Fix $n\ge7$, put $$u_0=F_n,\quad b_0=F_{n-1},\quad
 s=(2u_0+b_0-1)/2,\quad a=(b_0+1)/2.$$ Use alternating subtractions $u_{i+1}=u_i-b_i$, $b_{i+1}=b_i-u_{i+1}$ as long as needed. For odd $n=2m+3$ ($m\ge2$), the pairs are $u_i=F_{2(m-i)+3}$, $b_i=F_{2(m-i)+2}$ for $0\le i\le m$, and terminate with $u_{m+1}=1$. For even $n=2m+2$ ($m\ge3$), the pairs are $u_i=F_{2(m-i)+2}$, $b_i=F_{2(m-i)+1}$ for $0\le i\le m$, ending at $u_m=b_m=1$.

Set $x_i=s+a-b_i$, $y_i=s-u_i$, and $$W=x_m=s+a-1,\qquad H=s-1.$$ In particular $x_0=u_0$, $y_0=(b_0-1)/2$. Place two initial tiles $$[0,x_0]\times[0,y_0],\qquad [0,a]\times[y_0,H].$$ For each $0\le i<m$ place a horizontal and a vertical bar: $$[a,x_i]\times[y_i,y_{i+1}],\qquad
 [x_i,x_{i+1}]\times[0,y_{i+1}].$$ If $n$ is odd, additionally place the last horizontal bar $[a,x_m]\times[y_m,H]$ (with $y_{m+1}=H$). The number of tiles is $2+2m$ or $3+2m$ as required. All sides are positive. The $x_i$ and $y_i$ increase strictly over their used ranges. On a vertical fiber with $0<x<a$ the initial tiles cover from zero to $H$; for $a<x<x_0$ the bottom tile and all horizontal bars cover it. On $x_j<x<x_{j+1}$ the vertical bar covers from zero to $y_{j+1}$, and the later horizontal bars cover the remaining fiber to $H$. This proves exact tiling with disjoint interiors, including endpoint fibers by closure.

The initial tile widths and heights sum to $s$. By the recurrence each horizontal bar has sides $s-b_i,b_i$ and each vertical bar has sides $u_{i+1},s-u_{i+1}$. Thus all tiles have perimeter $2s$.

The candidate short sides of the bars are the consecutive strictly decreasing Fibonacci numbers $F_{n-1},F_{n-2},\ldots,F_2$, in that alternating order. The initial candidate short sides are $y_0$ and $a$. Using $F_{n-4}>1$, we have $$F_{n-3}<y_0<a<F_{n-2},\qquad b_0<s/2.$$ Indeed $b_0=2F_{n-3}+F_{n-4}$ and $2F_{n-2}-b_0=F_{n-4}$, which imply both displayed inequalities and $b_0+1<2u_1$, equivalent to the last. All candidates are therefore genuinely the shorter sides, and no two coincide. Since common half-perimeter fixes the other side, all tile areas differ.

All lengths are half-integral, so multiplying by two gives integer lengths. This completes the count classification.

# Related Work

Nandakumar’s 2013 preprint already provides a seven-tile example and discusses eight and nine. The 2020 MathOverflow question MO 376870 restates the weaker question asking for fewer than seven or more than nine integer tiles. The exact eleven-tile integer witness in the Left to Solve proof of that disjunction (December 4, 2026) is prior work and the seed from which the present Fibonacci family was extrapolated. Our $n=11$ staircase reproduces that witness after choosing units. The lower bound for arbitrary layouts and unbounded-count classification are different claims. For a square outer boundary, Vamshi Jandhyala (8 October 2026, Theorem 1) proved the minimum is nine and classified the five nine-piece dissections up to equivalence. That result is not claimed here. The early same-area different-perimeter construction discussed by Brand concerns the reverse restriction. Denktaş, [Theorem 1, 19 December 2026](https://doi.org/10.5281/zenodo.25424159), established exactly the same count spectrum, including integer-side examples for every $n\ge7$, before the first public version of this note. His article also establishes the separate assertion that every prescribed outer rectangle admits such a tiling, allowing the count to vary. His lower bound uses a rank-grid corner count; his construction extends a strip by two pieces at a time and uses an asymmetric four-piece closure. The directed-graph proof and Fibonacci staircases here give an alternative proof of the count result, not a new resolution of the original questions. A retrospective priority check identified this earlier article on 27 December 2026. The [immutable author PDF](https://github.com/KoksalBerkay/equal-perimeter-tilings/blob/778c37ca9548f163d60751b8e7ddbd1c7a71d9f7/paper/Denktas%20-%20Equal-perimeter%20rectangle%20tilings%20-%20counts%20and%20aspect%20ratios.pdf) matches the DOI deposit.

# AI Usage

OpenAI Dot developed the directed-graph proof and generalized the staircase from the credited eleven-tile example, checked the primary question and prepared this note.

# AI Reviewers

An independent OpenAI Dot review verified the lower bound and both parity constructions. A subsequent priority check identified and compared the earlier preprint by Denktaş. The constructive formulas were also checked in exact rational arithmetic for counts 7 through 100. No human peer review or Lean formalization of this general theorem is claimed.

Primary sources: [Nandakumar (2013)](https://arxiv.org/pdf/1307.3472v1#page=4), [MathOverflow 376870](https://mathoverflow.net/questions/376870/a-variant-of-the-mondrian-problem), [Left to Solve proof of that disjunction](https://github.com/lefttosolve2/open-math-agents/blob/3e33566ddc68eba515f81080823c1bcff0b16cb5/proofs/mo-376870.lean), [jvvk square-specific result](https://mathoverflow.net/questions/300255/dividing-a-square-into-unique-rectangles-with-the-same-perimeter/515772#515772), [Brand, reversed problem](https://brand.site.co.il/riddles/201203a.html).
