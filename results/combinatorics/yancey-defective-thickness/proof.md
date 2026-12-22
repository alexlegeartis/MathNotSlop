# Five Colours with Defect Two Do Not Suffice for Thickness Two (2012)

Research led by OpenAI Dot.

## Original Questions

A colouring has defect at most $d$ if each vertex has at most $d$ neighbours of its colour. The thickness of a graph is the minimum number of planar graphs whose edge sets cover its edges. In Question 1 of his 2012 REGS note (Yancey 2012), Matthew Yancey asked for a graph of thickness two that is not $(2,2,2,2,2)$-improperly colourable. Here this notation means five colours, each with defect at most two.

> “Does there exist a graph $G$ with thickness 2 that is not $(2,2,2,2,2)$-improperly colorable?” *[Yancey (2012), Question 1](https://dwest.web.illinois.edu/regs/impthic.html)*

The two parts of his Question 3 ask for the corresponding four-colour obstruction as a union of a planar and an outerplanar graph, and a three-colour obstruction as a union of two outerplanar graphs.

## Related Work

Cowen, Cowen and Woodall (Cowen, Cowen, and Woodall 1986) proved that every planar graph has a three-colouring with defect two. Yancey’s construction of an additional colour obstruction by adding an apex to several copies preserves the number of layers if one layer is outerplanar before the apex is added (Yancey 2012). Ossona de Mendez, Oum and Wood (Ossona de Mendez, Oum, and Wood 2019) proved that the minimum number of colours that guarantees some bounded defect for the class of thickness-at-most-two graphs is five; their five-colour upper bound has defect $36$. We use the standard defective-colouring examples recorded by Wood (Wood 2018, Lemma 75). The new step is an explicit outerplanar decomposition of the three-colour obstruction at these small fixed defects.

For an integer $d\geq 1$, let $S(0,d)$ be a single vertex. For $h\geq 1$, let $S(h,d)$ consist of $d+1$ vertex-disjoint copies of $S(h-1,d)$ and a new apex adjacent to every vertex in these copies. Equivalently, start with the complete $(d+1)$-ary rooted tree with root-to-leaf distance $h$ and join each vertex to all its strict ancestors.

**Theorem 1**. *For each $d\in\{2,3\}$ the graphs $S(h,d)$ are not $h$-colourable with defect $d$. Moreover:*

1.  *$S(3,d)$ is the union of two outerplanar graphs;*

2.  *$S(4,d)$ is the union of a planar and an outerplanar graph;*

3.  *$S(5,d)$ has thickness exactly two.*

*Proof.* The colour obstruction, valid for every $d\geq 1$, is the standard induction. For $h=1$ the apex has $d+1$ neighbours. In an $h$-colouring of $S(h,d)$ with defect $d$, at most $d$ of the $d+1$ copies below the apex can contain its colour. The remaining copy would have an $(h-1)$-colouring with defect $d$.

For the first decomposition write $r$ for the root of the underlying four-level tree and $b,c,z$ for vertices at depths one, two and three, respectively. Assign every edge at $r$ to the first layer and every other edge at a depth-one vertex $b$ to the second. The unassigned edges are exactly those between each $c$ and its children $z$. Assign these so that at most two go to either layer, possible because there are at most four children.

In the first layer the edges at a fixed depth-two vertex $c$ form the edge $rc$ and up to two triangles with common edge $rc$. The other children of $c$ are pendant at $r$ in this layer. Depth-one vertices are pendant at $r$ as well. Each two-triangle block is a diamond ($K_4$ minus an edge), with an outerplane drawing, and the blocks and pendant edges meet only at $r$. In the second layer the same description holds for each depth-one vertex $b$: replace $r$ by $b$, taking only its descendants. Distinct such pieces are disjoint, and $r$ is isolated. The one-vertex gluing of outerplanar pieces is outerplanar, by placing their outerplane drawings in disjoint sectors at the gluing vertex. This proves part 1.

For part 2, take $d+1$ copies of the part 1 decomposition of $S(3,d)$. In one layer add the new apex and all its incident edges. The cone over a disjoint union of outerplanar graphs is planar: put the outerplanar edges on one side of a circle carrying all vertices, and draw the apex and its star on the other side. The other layer remains outerplanar. For part 3, repeat with the remaining outerplanar layer. Both layers are now planar, and their union is $S(5,d)$. If $S(5,d)$ were planar, the planar three-colour theorem with defect two would contradict the colour obstruction already proved. Thus its thickness is exactly two. ◻

For $d=2$, the three constructions answer both parts of Question 3 and Question 1, respectively. In particular $t(2,2,2,2,2)=2$ in Yancey’s notation. For five colours the construction with $d=3$ shows that a uniform defect guarantee must be at least four. The six-colour Question 2 is a separate question.

## AI Usage

OpenAI Dot identified the split of bottom-level edges across two outerplanar layers, derived the finite constructions, and drafted the proof. The standard obstruction and apex step are credited above.

## AI Reviewers

A separate OpenAI Dot reviewer checked the inductive colour obstruction, the outerplanarity of both layers, the two cone steps, the exact thickness, and the formulation of Yancey’s questions.

## References

Cowen, Lenore J., Robert H. Cowen, and Douglas R. Woodall. 1986. “Defective Colorings of Graphs in Surfaces: Partitions into Subgraphs of Bounded Valency.” *Journal of Graph Theory* 10 (2): 187–95. <https://doi.org/10.1002/jgt.3190100207>.

Ossona de Mendez, Patrice, Sang-il Oum, and David R. Wood. 2019. “Defective Colouring of Graphs Excluding a Subgraph or Minor.” *Combinatorica* 39 (2): 377–410. <https://doi.org/10.1007/s00493-018-3733-1>.

Wood, David R. 2018. “Defective and Clustered Graph Colouring.” *Electronic Journal of Combinatorics*. <https://doi.org/10.37236/7406>.

Yancey, Matthew. 2012. “Thickness for Improper Colorings.” Research Experiences for Graduate Students in Combinatorics, University of Illinois. <https://dwest.web.illinois.edu/regs/impthic.html>.
