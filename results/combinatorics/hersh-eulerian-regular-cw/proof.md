# Original question

After Example 2.2 of the 2007 preprint (Hersh 2007, 5), Hersh asks whether the connectedness part of her regular CW recognition criterion can be omitted if the closure poset is Eulerian. The published version asks:

> “condition 3 could be replaced by the requirement that the closure poset be Eulerian” *[Hersh, p. 75](https://doi.org/10.1007/s00222-013-0480-1) (Hersh 2014)*

The other conditions concern the characteristic maps: (1) closures are unions of open cells; (2) preimages of open codimension-one cells are dense in each attaching sphere; (4) the characteristic map is injective on those preimages; and (5) for any incident lower cell, its characteristic map factors through an embedding into the characteristic ball of the upper cell.



**Theorem 1**. *There is a finite four-dimensional CW complex satisfying conditions 1, 2, 4 and 5 of Hersh’s Theorem 1.3 and having an Eulerian closure poset, which is not regular under any choice of characteristic maps for its given cells.*





*Proof.* Let $D=\operatorname{conv}\{\pm e_1,\ldots,\pm e_4\}$ be the four-dimensional crosspolytope and $T=\partial D$ its simplicial boundary. Let $C_+$ and $C_-$ be the boundary circles of the triangles with vertices $e_1,e_2,e_3$ and $-e_1,-e_2,-e_3$, respectively. Identify the circles by the antipodal map, but do not identify their filled triangles. Put $Y=T/{\sim}$ and $X=D/{\sim}$, so $X$ is obtained from $Y$ by attaching the open four-cell $F=\operatorname{int}D$.

The two circles are disjoint subcomplexes and the identification is simplicial along them. The relation is closed, hence the quotient is Hausdorff. No simplex contains antipodal vertices, so the quotient is injective on each simplex. Thus $Y$, with its quotient cells, is a finite regular CW complex: the simplex closures map homeomorphically to their images and the weak topology follows from the finite simplex cover. Fix characteristic maps for these cells using their simplex closures. For $F$, take the quotient map of $D$ after identifying $D$ with the standard closed ball.

All closures are unions of open cells. For $F$, the preimages of the open three-cells are precisely the open tetrahedral facets of $T$; their union is dense in $T$ and no two of their points are identified. The analogous properties for all lower cells hold because their characteristic maps are homeomorphisms. For a lower cell incident to $F$, choose one representative simplex in $T$. The lower characteristic map lifts to an embedding into $D$ along this representative. For an incidence below $F$, include the appropriate simplex face in the upper simplex. This proves conditions 1, 2, 4 and 5 with the same characteristic maps throughout.

Give each cell rank one more than its dimension and adjoin a bottom element of rank zero. All closed intervals with proper upper cell are Boolean. All intervals ending at $F$ and starting at a cell off the identified circle are unchanged from the crosspolytope: the starting cell has one preimage and no coface can be identified. The remaining intervals have the following numbers of elements, ordered by relative rank: $$\begin{array}{c|rrrrrr}
\text{lower element (upper element }F\text{)}&0&1&2&3&4&5\\\hline
\text{artificial bottom}&1&5&21&32&16&1\\
\text{vertex of the identified circle}&1&10&24&16&1&\\
\text{edge of the identified circle}&1&8&8&1&&
\end{array}$$ The first row follows from the original face counts $8,24,32,16$, as precisely three pairs of vertices and three pairs of edges merge. Each preimage of an identified vertex has octahedral link, giving six edge, twelve triangle and eight tetrahedron cofaces; only two pairs of these edge cofaces merge. The two preimages of an identified edge each have a square link, giving four triangles and four tetrahedra through each, with no merging. In these counts a proper coface cannot contain both preimages because no simplex contains antipodal vertices. Every displayed row has alternating sum zero, as do the unchanged and Boolean intervals of positive length. This is the Eulerian rank condition; it gives the usual Möbius sign by induction on interval length. In particular the interval from an identified edge to $F$, with endpoints omitted, is disconnected, consisting of the two square incidence posets.

Finally, at an interior point of an identified edge, $Y$ is locally two three-balls glued along a straight interval in each. The corresponding link consists of two two-spheres glued at two points, so by Mayer–Vietoris its reduced second integral homology is $\mathbb Z^2$. Thus the local third homology is $\mathbb Z^2$, which is impossible on a three-sphere. Any embedded characteristic ball for $F$ would map its boundary homeomorphically onto $Y$. Hence no change of characteristic maps can make this decomposition regular. ◻



# Related Work

Hersh’s Example 3.4 identifies antipodal vertices of a three-dimensional cube. Its closure poset is thin but is not Eulerian: identifying one pair of vertices changes the alternating sum for the full interval. In the example above the identified circles have equal numbers of vertices and edges, so their two effects cancel. Hersh credits Hugh Thomas for Eulerian CW closure posets with disconnected intervals. The example here also satisfies all four remaining characteristic-map hypotheses of her criterion. The criterion with its stated connectedness hypothesis is unchanged.

# AI Usage

An OpenAI research agent found the crosspolytope quotient and derived the rank counts, the factorizations of characteristic maps, and the local homology obstruction.

# AI Reviewers

A separate OpenAI coordinating agent checked conditions 1, 2, 4 and 5 against the published criterion, the cell embeddings, all three rank counts, and the local homology obstruction. It also checked the exact question in both versions and the scope of the earlier examples.





Hersh, Patricia. 2007. “Which CW Complexes Are Regular?” <https://arxiv.org/abs/0711.1348v1>.





———. 2014. “Regular Cell Complexes in Total Positivity.” *Inventiones Mathematicae* 197: 57–114. <https://doi.org/10.1007/s00222-013-0480-1>.




