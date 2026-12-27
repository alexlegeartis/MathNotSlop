# The questions

A finite tiling consists of closed equilateral triangles with disjoint interiors. It is *translate-perfect* if no two tiles are translates. In [Section 1.2 of his 2019 preprint](https://arxiv.org/pdf/1903.10431v1#page=3), Richter (Richter 2020) conjectured that no convex hexagon has a translate-perfect tiling with $12$ or $13$ tiles. He also proved that a convex hexagon tiled by $n\ge9$ equilateral triangles uses at most $n-4$ different sizes, exhibited nineteen tilings attaining that bound, and asked whether the list is complete.



**Theorem 1**. *There are no translate-perfect $12$- or $13$-tile equilateral dissections of convex hexagons. The list of tilings attaining $n-4$ distinct sizes is not complete. Up to similarities, including reflection, there are exactly two such tilings with $12$ tiles and four with $13$.*



Determining the maximum number of sizes at every order is a different problem.

# An explicit new optimum

Use coordinates $(x,y)$ along unit vectors meeting at $60^\circ$. The region $$H=\{0\le x\le31,\quad 0\le y\le32,\quad 16\le x+y\le49\}$$ is a convex hexagon. Denote by $(a,b,c)$ the equilateral triangle bounded by $x=a,\ y=b,\ x+y=c$. Take the thirteen triples below, in order: $$\begin{aligned}
 &(0,16,32),\ (17,18,49),\ (16,0,31),\ (20,15,31),\ (17,15,35),\\
 &(17,32,32),\ (16,15,32),\ (16,16,16),\ (24,18,35),\ (31,18,42),\\
 &(31,11,31),\ (20,11,35),\ (24,11,42).
\end{aligned}$$ At fixed $x$ a tile occupies the interval between $b$ and $c-x$ when $x$ lies between $a$ and $c-b$, and is absent otherwise. The bottom-to-top tile order and consecutive boundary heights are:

- $0<x<16$: tiles $8,1,6$; heights $16-x,16,32-x,32$.

- $16<x<17$: tiles $3,4,7,6$; heights $0,31-x,15,32-x,32$.

- $17<x<20$: tiles $3,4,5,9,2$; heights $0,31-x,15,35-x,18,49-x$.

- $20<x<24$: tiles $3,11,12,9,2$; heights $0,31-x,11,35-x,18,49-x$.

- $24<x<31$: tiles $3,11,13,10,2$; heights $0,31-x,11,42-x,18,49-x$.

The extremes are $\max(0,16-x)$ and $\min(32,49-x)$; closure covers exceptional vertical lines. The size multiset is $$1,3,4,4,7,7,7,11,14,15,16,16,17.$$ It realizes nine distinct values, attaining $13-4$. The multiset is not proportional to the sole $13$-tile entry (g) in Richter’s [Table 2](https://arxiv.org/pdf/1903.10431v1#page=20), whose primitive multiset is $$2,2,2,4,5,9,9,11,13,14,14,15,19.$$ This refutes completeness independently of the census.

# Completing the hexagon

All tiles use the same three undirected edge directions: connect points in any two tile interiors by a path that avoids the finitely many vertices and crosses shared boundary edges in their relative interiors. At each crossing the common direction determines the other two. Hence the genuine corners of a convex hexagon are all $120^\circ$, since the only possibilities are $60^\circ,120^\circ$ and their sum must be $720^\circ$.

The intersection of alternating side halfplanes is a larger equilateral triangle. Its inequalities in oblique coordinates can be written as $x,y\ge0,\ x+y\le D$. The three remaining halfplanes cut off its corners with $x\le A,\ y\le B,\ x+y\ge C$. The six positive-length sides give $0<A,B,C<D$, $C<\min(A,B)$, and $A+B>D$. The removed equilateral caps of sizes $C,D-A,D-B$ are separated on the outer sides. Appending them gives a triangular dissection with three more tiles. Conversely, removing the three corner tiles leaves a genuine hexagon exactly when each pair of their sizes sums to less than $D$. Each $60^\circ$ outer angle belongs to one corner tile, which has the enclosing triangle’s orientation.

A tile $(a,b,c)$ has signed size $h=c-a-b$ and side length $|h|$. Two tiles are translates exactly when their signed sizes agree. We impose that test on the surviving tiles, not on the appended caps.

# Exact enumeration

Drápal and Hämäläinen (Drápal and Hämäläinen 2010, Theorem 2.6 and the paragraph following it) show that every triangular dissection of size $N$, including nonseparated ones, arises from a pointed spherical Latin bitrade of size $N$. Their enumeration uses the planar Eulerian triangulation representation. We use their [pinned public bitrade data](https://github.com/carlohamalainen/triangle_dissections/tree/66c6871d2f0a7b8380c39c26a597a23f42232beb) (Hämäläinen 2026) at orders $15,16$.

For every data pair, take either half as the first and each first-half entry as the root. Fix the root variables to $0,0,1$ and solve $r_i+c_j=s_k$ for all other entries in the first half. The second half gives the tile triples. Discard any solution with a degenerate tile. The exact enumeration uses fraction-free integer elimination with checked back substitution; it retains the individual tiles, not just the set of all vertices.

The three coordinate minima in $x,y,D-x-y$ are $(a,b,D-c)$ for $h>0$ and $(a+h,b+h,D-c+h)$ for $h<0$. Together with $h$ they identify the tile. Remove common integer scale and take a canonical key under the six outer-triangle coordinate permutations. The enumeration identifies the three caps by positive signed size and the three possible pairs of zero minima, tests strict cap separation, and checks signed sizes of all survivors.



| $N$ | Bitrades | Solves | Tilings | Crops | t-perfect crops |
|----:|---------:|-------:|--------:|------:|----------------:|
|  15 |      466 | 13,980 |   5,953 |   887 |               0 |
|  16 |    1,543 | 49,376 |  19,665 | 3,044 |               0 |



Valid crops here are counted per enclosing triangular tiling up to its outer symmetries. The triangular counts match the primary enumeration as corrected by Hämäläinen and Park (Hämäläinen 2026; Park and Hämäläinen 2026); at order $16$ the corrected count is $19{,}665$, not $19{,}664$. The zero counts and completion exclude every convex hexagon of the two sought orders.

For the optional exact classification, normalize each crop by translation and common integer scale. Its similarity symmetries are the six coordinate permutations and their compositions with simultaneous negation. The latter takes tile minima $m_i$ to $-m_i-|h|$ and changes $h$ to $-h$. There are two crop classes with eight sizes at order $15$, Richter’s (e) and (f), and four with nine sizes at order $16$. In addition to (g) and the direct witness, the other two primitive size multisets are $$\begin{array}{l}
1,4,5,5,5,6,10,11,11,14,14,17,18,\\
2,2,3,5,7,7,7,12,14,15,15,16,18 .
\end{array}$$ The method relies on the published bitrade coverage theorem and input data. It does not supply a new generator of spherical bitrades.

# AI Usage

OpenAI Dot derived the three-corner completion, wrote and ran the exact integer crop verifier on pinned public data, and supplied a direct sweep proof of the new extremal tiling.

# AI Reviewers

A separate OpenAI review checked the original questions, completion and enumeration coverage, verified the two pinned data blob identifiers, and replayed the integer verifier and its counts (about four seconds).





Drápal, Aleš, and Carlo Hämäläinen. 2010. “An Enumeration of Equilateral Triangle Dissections.” *Discrete Applied Mathematics* 158 (14): 1479–95. <https://doi.org/10.1016/j.dam.2010.04.012>.





Hämäläinen, Carlo. 2026. “Triangle Dissection Enumeration: Programs and Data.” <https://github.com/carlohamalainen/triangle_dissections/tree/66c6871d2f0a7b8380c39c26a597a23f42232beb>.





Park, Jinwoo, and Carlo Hämäläinen. 2026. “Correction to the Counts of Nonseparated Equilateral Triangle Dissections.” <https://github.com/carlohamalainen/triangle_dissections/issues/1>.





Richter, Christian. 2020. “Tilings of Convex Polygons by Equilateral Triangles of Many Different Sizes.” *Discrete Mathematics* 343 (3): 111745. <https://doi.org/10.1016/j.disc.2019.111745>.




