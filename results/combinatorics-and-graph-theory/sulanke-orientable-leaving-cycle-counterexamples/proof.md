::: slopquestion
Sulanke (2006), §6, Conjecture 2, asks for three types of nonseparating cycles in every triangulation of a nonorientable surface, including an orientable-leaving cycle of the parity-appropriate sidedness.
:::

# Construction and proof

For each $g\ge6$ put $v=\lceil(g+4)/2\rceil<g$. A simplicial sphere triangulation with $v$ vertices exists by repeated stellar subdivision from the tetrahedron. It has $2v-4\ge g$ faces. Select $g$ distinct faces, which need not have disjoint closures. In each, replace its open triangle by a fresh copy of the punctured projective plane with triangular boundary. This patch is a Möbius band. Concretely, the six-vertex projective-plane triangulation has faces $123,124,135,146,156,236,245,256,345,346$. Each pair occurs in exactly two faces, vertex links are cycles, and Euler characteristic is $1$. Delete the open face $123$ and use those three vertices as boundary.

Each substitution is a connected sum with $\mathbb{RP}^2$; the steps can be performed successively even for adjacent faces, since each remaining selected face remains a triangle. At old vertices, link edges are replaced by internally disjoint paths. Thus the resulting simplicial triangulation is of $N_g$ and has $v+3g$ vertices.

Let $U$ be the old sphere vertices. Deleting $U$ leaves disjoint subgraphs of the patches. A simple cycle avoiding $U$ visits at most one patch. If it meets $U$ in $k\ge1$ vertices, its $k$ cyclic segments between consecutive such vertices each enter at most one patch interior, so it visits at most $k\le v$ patch interiors. A boundary edge lies on the boundary, and any nonboundary edge inside a patch has an interior endpoint. Therefore the cycle misses the topological interiors of at least $g-v>0$ patches. Each such patch contains a one-sided core circle with an open Möbius collar in the complement. This makes the complement nonorientable, even if disconnected. In particular no simple cycle is orientable-leaving.

For $g=6$, take the triangular bipyramid and replace all six faces, producing 23 vertices and 54 triangles. For $g=7$, replace seven faces of the octahedron, producing 27 vertices. Both parity assertions of Conjecture 2 therefore fail.

# Relation to earlier work

Sulanke [@sulanke2006 §7] already uses facial connected sums for irreducible triangulations, with different base sizes. The all-face patch construction and compression into core segments also occur in Clinch et al. [@clinch2024 §4] for a spanning-disk obstruction. The conclusion here instead uses the number of patch interiors accessible to a simple cycle and the untouched one-sided collars. The orientation-enabling topological curves of Matoušek et al. [@mstw] allow refinement; weakly simple curves discussed by Bulavka et al. [@bcf] may repeat vertices. These do not assert the graph-cycle property. No claim is made for genus five, other cycle types or minimal order. Targeted current literature and archive searches located no exact prior refutation; absolute priority is not asserted.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the construction and checked primary sources and priority searches. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent mathematical and primary-source review by OpenAI Dot passed on 27 December 2026. No human or Lean verification.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
