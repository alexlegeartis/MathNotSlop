# Original question

In the *Computation* section of his ORDAL ’96 manuscript (Schmid 1996) and on page 275 of the journal article (Schmid 1999), Schmid defines $g(n)$ as the minimum number of two-element sets generating $L_n$. He gives $g(2k)\le3k-2$ and $g(2k+1)\le3k$, then writes:

> We think that these bounds are sharp but have not proved it.

This is the pair-only conjecture. Schmid separately asks about arbitrary generating sets and about replacement by pure-layer sets. The broader question appears again in the 2006 Formal Concept Analysis problem list (“Some Open Problems in Formal Concept Analysis” 2006, Problem 1). Neither broader question is needed here.

# Result



**Theorem 1**. *For every $n\ge3$, the least number of pair-generators of $$L_n=\{\varnothing\}\cup\binom{[n]}2\cup\binom{[n]}3\cup\{[n]\}$$ under join and meet in the inclusion order is $\lceil(3n-4)/2\rceil$.*





*Proof.* For $n=3$ there are three atoms, all necessary and sufficient. Assume $n\ge4$. Regard each pair as an edge. A new triple is produced by joining two distinct incident edges; a new edge is produced by meeting two distinct triples. Top and bottom do not help produce other elements. If a previously missing edge $uv$ is obtained as the meet of $uvx$ and $uvy$, the two triples were produced without $uv$. Their input edges must therefore include $ux,xv,vy,yu$. Conversely, if those four edges are present, joining the two edges through $x$ and the two through $y$ produces both triples, whose meet gives $uv$. This is Schmid’s quadrangle observation. Thus the set of generated pairs is precisely the closure under adding the diagonals of four-cycles. A complete edge closure also produces every triple, top and bottom.

Represent edges of the closure by a collection of cliques, initially the individual seed edges. Give the collection potential $$W=\sum_C\left(\frac32|C|-2\right),$$ where $C$ ranges over the vertex sets of the cliques. The initial potential is the seed count. We use two operations.

First, two cliques with at least two common vertices can be merged into the clique on their union: any missing cross-edge is a diagonal of a square whose other opposite pair is in the intersection. This merge lowers $W$ by $\frac32|C\cap D|-2\ge1$.

Second, suppose the four edges of a square can be assigned to $r\ge2$ different cliques covering them. Its diagonals make the square a clique, then each of the $r$ assigned pieces can be absorbed by the first rule, since it shares an assigned edge with the square. Replace the $r$ pieces by their union. In the cyclic list of four assignments there are at least $r$ transitions, each at a distinct vertex belonging to two pieces. Hence $$\sum_{i=1}^r |C_i|-\left|\bigcup_{i=1}^r C_i\right|\ge r.$$ The potential drops by at least $3r/2-2r+2=2-r/2\ge0$. Both operations realize cliques in the closure and preserve all already represented edges.

The operations reduce the number of pieces and must stop. The terminal union of edges is closed: a square has either a mixed assignment, which would permit another merge, or all its edges are covered by one piece and its diagonals are already present. The terminal union also contains the seed edges, so it equals their closure. If it is complete, every edge belongs to a unique piece, since two pieces cannot share two vertices. Any two edges of $K_n$ lie together on a four-cycle. Thus two edges cannot belong to distinct pieces, or that cycle would allow another merge. The terminal collection consists of the single clique on $[n]$. Therefore the initial potential was at least $3n/2-2$.

For the matching upper, start with a triangle for odd $n$ and a square for even $n$. Attach each subsequent square along an existing edge, introducing two new vertices and paying for three new seed edges. The square closes to a $K_4$ and merges along its shared edge with the previous complete closure. This gives respectively $3+3(n-3)/2$ and $4+3(n-4)/2$ seeds, proving Schmid’s claimed sharp values. ◻



# Related work

The four-cycle rule and the upper bounds come from Schmid (Schmid 1996, 1999). The new part here is the matching potential lower bound. Ordinary weak saturation with respect to the diamond $K_4$ minus an edge uses a different rule: the added edge need not be a diagonal of a pre-existing four-cycle.

# AI Usage

OpenAI Dot developed the clique-merger potential and wrote the closure equivalence and lower-bound proof.

# AI Reviewers

A separate OpenAI Dot reasoning pass checked the exact original scope, both clique merges, the repeated-vertex bound, and the complete-closure terminal argument.





Schmid, Jürg. 1996. “Boolean Layer Cakes.” ORDAL ’96 author manuscript. <https://www.site.uottawa.ca/ordal/papers/realfile/node16.html>.





———. 1999. “Boolean Layer Cakes.” *Theoretical Computer Science* 217 (2): 255–78. <https://doi.org/10.1016/S0304-3975(98)00274-6>.





“Some Open Problems in Formal Concept Analysis.” 2006. Problems presented at ICFCA 2006, Dresden. <https://upriss.github.io/fca/problems06.pdf>.




