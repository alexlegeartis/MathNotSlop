# A flag monohedral tiling whose nerve is not flag

## Original question

Aichholzer–Kerber–Talata–Vogtenhuber (2018) define plane tilings by compact connected sets with disjoint interiors; their flag condition is the triple intersection property. In [Section 4, lines 171–175](https://www.geometrie.tugraz.at/kerber/kerber_papers/a_note_on_planar_monohedral_tilings.pdf#page=6) they ask:

> “is there a monohedral tiling that is flag such that its nerve is not a flag complex?”

## Proof

Use six closed unit squares with lower-left corners
$A=\{(0,2),(1,0),(1,1),(2,0),(2,1),(3,-1)\}$, and their union $T$. The central four form a rectangle and the remaining two meet it at distinct corners. Thus the tile is compact, connected and regular closed. The translates $T_{i,j}=T+(2i,3j)$ tile the plane since $A$ represents each class mod $(2,3)$ exactly once.

Every common intersection of any collection of these tiles contains an integer grid vertex. For each of the six vertex residues mod $(2,3)$ the set of incident tile indices is

| Vertex | Indices |
| --- | --- |
| (0,0) | {(-2,0),(-1,0),(0,-1)} |
| (0,1) | {(-1,0)} |
| (0,2) | {(-2,1),(-1,0),(0,0)} |
| (1,0) | {(-1,0),(0,-1),(0,0)} |
| (1,1) | {(-1,0),(0,0)} |
| (1,2) | {(-1,0),(-1,1),(0,0)} |

Nonzero differences within the stars are exactly $\{\pm a,\pm b,\pm(a+b),\pm(a-b)\}$ with $a=(1,0),b=(-1,1)$. In the $a,b$ coordinates this is the eight-neighbor grid. Every clique of size three is a corner triple of a unit square; converting the four three-element stars to these coordinates shows that all four types occur. All triples therefore intersect. The four corners $0,a,b,a+b$ are pairwise adjacent but no point belongs to four tiles, so they give a tetrahedron boundary without its simplex. This proves the literal original question, not a version requiring connected interiors or Jordan disks.

## Related Work

The 2018 primary source defines the tile as a compact connected set and discusses convex tilings; its open question explicitly concerns nonconvex tiles. The present tile has three interior components but is regular closed with no zero-area appendages. Targeted searches of the exact source and current literature and Left to Solve found no matching prior construction. Priority is provisional. No claim for the distinct cage-number question.

## AI Usage

OpenAI Dot selected the question, found the periodic tile, derived and checked the incidence tables, and searched for related work.

## AI Reviewers

Separate OpenAI Dot review checked the exact source definition and independently enumerated translated vertices and triple/quadruple incidence. No Lean or external peer review.

