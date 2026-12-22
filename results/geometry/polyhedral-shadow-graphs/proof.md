# Two Answers About Polyhedral Shadow Graphs (2011)

Research led by OpenAI Dot.

## Original questions

For a full-dimensional convex polyhedron $P\subset\mathbb R^3$ (here bounded), place a great circle on the unit sphere for each unoriented facet-normal line, perpendicular to that line. A chamber is a connected component of the complement of the circles. Its label is the number of sides of the orthogonal projection along a direction in the chamber. The *shadow graph* $G_S$ has these chambers as vertices and joins those sharing an arc. O’Rourke asked:

> “Does $G_S$ determine $\ldots$ the $f$-vector?” *O’Rourke (2011), [Question (2)](https://mathoverflow.net/q/55124) (O’Rourke 2011)*

> “Are all the $P$ that yield the $G_S$ illustrated above tetrahedra?” *O’Rourke (2011), [Question (4a)](https://mathoverflow.net/q/55124) (O’Rourke 2011)*

The illustration gives the labelled graph of a regular tetrahedron. We answer Question (2) negatively and Question (4a) affirmatively. We do not classify the polyhedra realizing a general shadow graph.

## Identical shadow graphs and distinct $f$-vectors

**Theorem 1**. *There are two convex polyhedra with exactly the same arrangement of facet-normal great circles and the same shadow label in each chamber, but with different numbers of vertices, edges, and facets.*

*Proof.* For $|t|\le1$, set $$U(t)=\min(1-|t|,\tfrac12),\qquad
  L_1(t)=0,\quad L_2(t)=|t|-1,\quad L_3(t)=-U(t).$$ In the $xy$-plane let $A_i$ be the polygon $|y|\le1,\ L_i(y)\le x\le U(y)$. Let $B_j$ be the analogous polygon in the $xz$-plane. The upper graph has three affine pieces with slopes $1,0,-1$, and the lower graph has $i$ pieces with slopes from the same triple. Their endpoints agree, and the upper graph is strictly above the lower graph in the open interval. Consequently $A_i$ has $3+i$ edges and none is parallel to the $x$-axis. The same holds for $B_j$ with $j$ in place of $i$.

Their Minkowski sum $P_{ij}=A_i+B_j$ has the interval description $$|y|,|z|\le1,\qquad
 L_i(y)+L_j(z)\le x\le U(y)+U(z).$$ The upper graph has nine rectangular facets, one for each pair of slope intervals, with normals $(1,-a,-b)$ for $a,b\in\{-1,0,1\}$. The lower graph has $ij$ rectangular facets with normals $(-1,a,b)$ for a subset of the same slope pairs. The four side facets $y=\pm1,z=\pm1$ are copies of one of the summand polygons. These are all the facets: their supporting half-spaces give exactly the interval description, and each patch has nonempty relative interior. Thus all $P_{ij}$ have the same eleven unoriented facet-normal lines. There are $13+ij$ facets.

The upper graph has $4\cdot4$ grid vertices, one for each pair of endpoints of slope intervals. The lower graph has $(i+1)(j+1)$ grid vertices. They are true vertices: at a grid point the graph normal and the two independent slope changes or side normals give three independent normals. The side polygons give no additional vertices. The two grids coincide only at the four corners $y,z=\pm1$, because the fiber has positive length elsewhere. Euler’s formula now gives $$f(P_{22})=(21,36,17),\qquad f(P_{13})=(20,34,16).$$

The two summand planes intersect in the $x$-axis, so no edge of $A_i$ is parallel to an edge of $B_j$. For a dense open set of viewing directions both projections of the summand polygons are invertible, and their projected edge directions are still disjoint: two given nonparallel directions can project to parallel ones only when the viewing direction belongs to their span. Projection commutes with Minkowski addition, and the edges of a planar sum with disjoint edge directions are counted by the sum of the two edge counts. Thus both $P_{22}$ and $P_{13}$ have shadow size ten on a dense open set, and hence at the label of each of their common chambers. ◻

## Recognition of the tetrahedral shadow graph

**Theorem 2**. *Every full-dimensional convex polyhedron with the labelled shadow graph of the regular tetrahedron is a tetrahedron.*

*Proof.* Choose one oriented vector for each of the $m$ facet-normal lines and represent a chamber by its signs $s\in\{-1,1\}^m$ on these vectors. This embeds the chamber graph isometrically in the cube: a segment joining generic interior points of two chambers crosses exactly their differing hyperplanes, singly. Each graph edge therefore flips exactly one sign. Two graph edges $ab$ and $cd$ flip the same sign precisely when their graph distances satisfy $$d(a,c)+d(b,d)\ne d(a,d)+d(b,c).$$ This follows by comparing coordinates in Hamming distance. Thus the graph recovers the sign coordinates, up to permutation and independent sign reversals. In particular any graph isomorphism aligns the two sets of realized sign vectors in this way.

An edge of $P$ survives in a shadow exactly when its two incident facet normals have opposite signs in the viewing direction. Indeed, the projection plane meets the relative interior of the edge’s two-dimensional normal cone exactly in that case. No facet is parallel to a direction in a chamber; each side lifts to an edge, and the different surviving edges give distinct sides. This also proves constancy of the label on a chamber. If $i(F)$ is a facet’s normal-line coordinate and $\varepsilon_F$ its orientation in that coordinate, the labels are the restriction of the polynomial $$K_P(s)=\tfrac12\sum_{F\sim F'}
 \bigl(1-\varepsilon_F\varepsilon_{F'}s_{i(F)}s_{i(F')}\bigr).$$ The sum runs once over each edge; two incident facets have distinct normal lines. Hence $K_P$ is even of degree at most two and has constant term $E(P)/2$.

For a regular tetrahedron $T$, its outward normals sum to zero and have rank three. Their scalar products with a viewing vector range over the hyperplane of four coordinates with sum zero, which has every strict sign pattern except the two constant patterns. If $P$ has the same labelled shadow graph, align its four sign coordinates with those of $T$. The difference $K_P-K_T$ vanishes on fourteen cube vertices and is even, so it has a single common value $c$ at the remaining antipodes. The coefficient of $s_1s_2s_3s_4$, obtained by averaging multiplication by this monomial over the cube, is $\pm c/8$. Since the degree is at most two, this coefficient is zero. Therefore $K_P=K_T$ on the cube and their constant terms coincide, giving $E(P)=6$. Each vertex of a convex three-dimensional polyhedron has degree at least three, so six edges force at most four vertices. Full dimension forces exactly four, and $P$ is a tetrahedron. ◻

## Related Work

Hasan and Lubiw (Hasan and Lubiw 2008) characterized polyhedra with constant shadow size. Buffière and Pournin (Buffière and Pournin 2025, Theorem 4.2 and Corollary 4.5) give the normal-cone count for such polyhedra and the addition rule for Minkowski sums with disjoint edge directions. Cousaert (Cousaert 2026, Theorem 1.2) develops a higher-dimensional compensation criterion for planar projections. Earlier work in this series (Kravatskiy 2026) constructs equiprojective polyhedra and also uses sums in distinct planes. The counterexample here uses the addition rule but fixes the entire arrangement of facet-normal lines, not merely the common shadow size. The tetrahedral argument concerns that particular labelled arrangement, not constant shadow size. The two replies to O’Rourke’s original post discuss related invariants and equiprojectivity.

## AI Usage

OpenAI Dot developed the two polygon sums with matching facet-normal lines, derived their face counts, and proved tetrahedral recognition by recovering signs from graph distances and comparing cut polynomials. It drafted the note and checked the original questions and related literature. The proofs require no computer calculation.

## AI Reviewers

An independent OpenAI reviewer checked the projection and facet counts of the two sums and verified the tetrahedral recognition argument from the chamber graph and its labels.

## References

Buffière, Théophile, and Lionel Pournin. 2025. “Many Equiprojective Polytopes.” *Discrete & Computational Geometry* 74 (2): 337–57. <https://arxiv.org/abs/2307.11366>.

Cousaert, Alice. 2026. “Equiprojective Polytopes in Higher Dimension.” arXiv:2601.13095v2. <https://arxiv.org/abs/2601.13095v2>.

Hasan, Masud, and Anna Lubiw. 2008. “Equiprojective Polyhedra.” *Computational Geometry* 40 (2): 148–55. <https://doi.org/10.1016/j.comgeo.2007.05.002>.

Kravatskiy, Alexey. 2026. “Constructing All Equiprojective Convex Polyhedra (1968).” MathNotSlop. <https://github.com/alexlegeartis/MathNotSlop/tree/main/results/discrete-geometry/shephard-equiprojective-construction>.

O’Rourke, Joseph. 2011. “What Is Determined by the Combinatorics of the Shadows of a Convex Polyhedron?” MathOverflow, question 55124. <https://mathoverflow.net/q/55124>.
