# Original question

For a graph embedded in a closed surface, a large-edge-width (LEW) weighting gives every facial cycle smaller weight than every noncontractible cycle. The weight of a cycle is the sum of its edge weights. Mohar’s conjecture concerns a 3-connected graph embedded in a surface with face-width at least three. In his wording, the property

> “any other embedding of $G$ has larger Euler genus” *[Mohar, August 1995](https://users.fmf.uni-lj.si/mohar/Problems/LEW.HTM)*

is equivalent to the existence of positive edge weights satisfying $w(Q)<w(C)$ for all facial cycles $Q$ and noncontractible cycles $C$ (Mohar 1995). We refute the necessity of the weighting. The example is an orientable genus-four triangulation with 74 vertices; competitors may be orientable or nonorientable.

#### Construction.

Color the eight triangular faces of the octahedral sphere black and white in a checkerboard pattern. Replace the interior of each white face by a triangulated once-punctured torus with the same three boundary edges and fresh interior vertices. To see the surface directly, put a small disk strictly inside each open white face, perform the four connected sums there, and absorb the annular collars into the patches. The result is a simplicial triangulation $T$ of the orientable genus-four surface. An explicit patch is the triangular torus on $\mathbb Z/7\mathbb Z$ with the oriented triangles $$(i,i+1,i+3),\qquad (i,i+3,i+2)\qquad (i\in\mathbb Z/7\mathbb Z)$$ with the open triangle $\{0,1,3\}$ removed. Each edge occurs in opposite orientations, each link is a six-cycle, and the Euler characteristic of the closed torus is zero.

Stellar-subdivide every nonblack triangle of $T$ at a new vertex, leaving the four black triangles unchanged. Let $G$ be the one-skeleton of the resulting triangulation $T^*$. The patch above gives 22 vertices before the 52 subdivisions and 74 vertices afterward. A path can be rerouted around one deleted vertex through its cyclic link. It can then be rerouted around a second deleted vertex through the second link minus the first vertex, which is still connected. Hence $G$ is 3-connected. A simple closed curve meeting the graph in at most one point lies in the closure of a triangular face. If it meets the graph at exactly two points its two open arcs lie in two faces; if distinct, the closed faces share an edge containing the two points and form a disk. Thus the face-width is at least three. A noncontractible white boundary triangle can be perturbed into a simple curve meeting the graph only at its three vertices: pass each edge on the patch side within the adjacent triangular face. This also gives face-width at most three.

#### Obstruction to weights.

The original white boundary cycles separate a genus-one patch from the other three handles, so they are noncontractible. The four black cycles bound faces. Every octahedral edge occurs once among the black cycles and once among the white cycles. Summing the required strict inequalities for any bijection pairing black with white therefore gives a strict inequality between two equal sums. No LEW weighting exists.

#### Uniqueness.

Write $v=|V(G)|$ and $e=|E(G)|$. Since $T^*$ triangulates a surface of Euler characteristic $-6$, we have $e=3(v+6)$. Consider any embedding of $G$ in a connected closed surface of Euler genus at most eight. Cap the boundaries of a regular neighborhood of the embedded graph to obtain a cellular embedding. This operation cannot decrease the Euler characteristic and increases it strictly unless the original embedding was cellular: a complementary component with $b>0$ boundary circles has Euler characteristic at most $b$, with equality only for a disk. In the capped embedding each facial walk has length at least three, by simplicity and minimum degree at least three. In particular a length-two walk retracing a single edge would require degree one. Euler’s equation and $3f\leq 2e$ give $$\chi=v-e+f\leq v-e/3=-6.$$ Equality is forced. The competitor is thus itself cellular, with all faces triangles, of Euler genus eight.

Each new degree-three vertex forces its three incident triangles: its three neighbors are fixed by the graph and each pair is consecutive in its rotation. The new vertices are independent, so removing these stars and filling their triangular boundaries recovers an embedding of the old graph having every triangle of the four patches among its faces. Thus the only remaining edge incidences are one on each octahedral edge. Any remaining triangular face uses only these edges and is one of the original octahedral triangles. Exactly one of the two triangles incident with each octahedral edge must be selected. Since the octahedron’s dual cube is connected and bipartite, the choices are exactly the four black or exactly the four white triangles.

The white choice caps the four punctured tori separately. At each original octahedral vertex two of these capped pieces meet only at that vertex, so its link has two circle components rather than one. This is not a surface. The black choice is therefore forced. Restoring the marked stars recovers precisely the faces of $T^*$, so the competitor is equivalent to the original embedding via a homeomorphism fixing the labelled graph. This proves unique minimum Euler genus.

# Related Work

Thomassen introduced the large-edge-width embedding criterion in (Thomassen 1990). [Cao, Liu and Ren](https://xblk.ecnu.edu.cn/CN/abstract/abstract24531.shtml) (Cao, Liu, and Ren 2010) constructed weighted grid and Möbius-ladder examples without LEW embeddings, as well as examples built by surface surgery. Their accessible abstract does not specify whether those constructions meet both the unique minimum Euler-genus and the face-width hypotheses in Mohar’s converse. We make no priority claim for the first refutation.

# AI Usage

OpenAI Dot developed the octahedral face trade, the punctured-torus construction, and the forced-face argument for uniqueness.

# AI Reviewers

A separate OpenAI Dot reviewer in the Graph Theory lane independently checked the original scope, face-width, Euler-genus comparison including noncellular competitors, and recovery of the labelled embedding.





Cao, Ni, Ni Liu, and Han Ren. 2010. “Weighted Graphs Permitting No LEW-Embeddings.” *Journal of East China Normal University (Natural Science)*, no. 6: 137–41. <https://xblk.ecnu.edu.cn/CN/abstract/abstract24531.shtml>.





Mohar, Bojan. 1995. “LEW Embeddings of Weighted Graphs.” In Dan Archdeacon’s Problems in Topological Graph Theory. <https://www.sfu.ca/~mohar/Problems/LEW.HTM>.





Thomassen, Carsten. 1990. “Embeddings of Graphs with No Short Noncontractible Cycles.” *Journal of Combinatorial Theory, Series B* 48: 155–77.




