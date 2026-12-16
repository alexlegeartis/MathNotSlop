# Bondy’s Small Cycle Double Cover Conjecture (1990) for Graphs of Maximum Degree Four

**Theorem.** A finite simple bridgeless graph $G$ on $n\ge1$ vertices with $\Delta(G)\le4$ has a list of at most $n-1$ simple cycles in which each edge occurs exactly twice.

The proof reduces a smallest counterexample to a triangle-free graph, then counts lengths in an ordinary cycle double cover. The finite component of the proof checks how a cover passes through seven small replacements; it imposes no bound on the order of $G$. See the [typeset proof](note.pdf), [LaTeX source](note.tex), and [exact verifier](verify.js).

## 1. Cuts and allowable replacements

Suppose $G$ is a counterexample of minimum order. Components or pieces meeting at a cut vertex can be covered separately. If a vertex of degree two has nonadjacent neighbours, suppress it; otherwise delete it, lift one occurrence of the edge joining its neighbours through the deleted vertex, and add its triangle once. The last operation costs one more cycle for one more vertex. Thus $G$ is 2-connected and has minimum degree at least three.

Across a separator $\{a,b\}$, give both banks the cap edge $ab$. The banks are 2-connected and have maximum degree at most four. If $ab$ was not present, join the two pairs of cycles through the artificial edges, omitting those edges. If $ab$ was present, join one pair and keep the other two occurrences. Since the bank orders sum to $n+2$, the respective bounds are $n-2$ and $n-1$. Thus $G$ is 3-vertex-connected and hence 3-edge-connected in this setting. Across a nontrivial cut of size three, the three ports on each bank have distinct endpoints. Contract the opposite bank to a single vertex and cover the smaller graphs. Each pair of cap edges occurs together exactly once. Join the three pairs of paths after removing the cap vertices. This gives at most $n-3$ cycles. Hence there is no nontrivial cut of size three.

For the local replacements below, remove an induced subgraph on $X$ and keep its exterior edges as ports. Assign the ports to two new vertices joined by an edge, with at most three ports at each vertex and no duplicate exterior endpoint within a group. In each use there are at most five ports, or there are six and no exterior vertex receives three of them. Then $G-X$ is connected: every component has at least three outgoing edges, and in the six-port case a component with exactly three would have to be an exterior singleton incident with three ports. The replacement is simple and has maximum degree at most four. Its new edge lies on a cycle through the connected exterior. Deleting any other edge leaves it connected, by replacing excursions through $X$ in walks of the original graph by the corresponding walk through the new vertices. The replacement only needs to be bridgeless, not 3-connected. A lift with at most $|X|-2$ extra cycles suffices.

## 2. Triangles with cubic vertices

A triangle with three cubic vertices gives a forbidden cut of size three, except for $K_4$, which has a three-cycle double cover using its Hamilton cycles.

If only $a$ has degree four on a triangle $abc$, assign the two $a$ ports to one replacement vertex and the $b,c$ ports to the other. The latter have different exterior endpoints, since a common endpoint $x$ would make $\{a,x\}$ a vertex separator. The two paths through the new edge lift along $ab,ac$, and the local $b$-to-$c$ path uses $bc$. The other local path uses just $a$. Add the triangle to bring its edge loads from one to two.

If $a,b$ have degree four and $c$ degree three, use groups consisting of the two $a$ ports and the three $b,c$ ports, interchanging $a,b$ if needed. If both choices have a duplicate exterior endpoint, the triangle and the exterior neighbour of $c$ induce a $K_4$. Its cut has size two or three; the only admissible graph is $K_5$ minus an edge, with an explicit cover in the verifier. Otherwise let $k$ be the number of two through paths that use the $c$ port. If $k=1$, use each triangle edge once and add the triangle. If $k=2$, use $ac$ and $abc$ for the two through paths and add the triangle. If $k=0$, reroute one $a$-to-$b$ path via $c$ and one $b$-to-$c$ path via $a$. The latter can be chosen from a cycle not containing the unique local path joining the two $a$ ports. No extra cycle is needed in that case. Thus every triangle in $G$ has three vertices of degree four.

## 3. The local checks and triangles sharing an edge

Here are the cases in [the exact verifier](verify.js). A repeated label denotes a second port at that vertex. The wheel has hub $0$ and rim $12341$. The diamond has common edge $01$ and tips $2,3$. The $3$-sun has central triangle $0120$ and tips $3,4,5$, attached respectively to the pairs $01,02,12$. Add vertex $6$ adjacent to all three tips to obtain $S^+$.

| Subgraph | Port groups | Patterns | Extra cycles allowed |
|---|---|---:|---:|
| $K_4$ | $(0,1)$ / $(2,3)$ | 6 | 2 |
| Wheel | $(1,2)$ / $(3,4)$ | 6 | 3 |
| Wheel | $(1,3)$ / $(2,4)$ | 6 | 3 |
| Diamond | $(0,2,2)$ / $(1,3,3)$ | 765 | 2 |
| $3$-sun | $(3,3,4)$ / $(4,5,5)$ | 765 | 4 |
| $S^+$, degree-three added vertex | $(3,4)$ / $(5)$ | 1 | 5 |
| $S^+$, degree-four added vertex | $(3,4)$ / $(5,6)$ | 6 | 5 |

The two cycles through the new edge give two cross-group pairs of ports. Other local paths join two ports in the same group. Every port appears twice. An original cycle with two local paths matches one within-group pair on each side. For each such pair of paths the verifier tries both possible pairings of the endpoints by the exterior arcs. A lift can keep the pair of exterior arcs on a single cycle using disjoint internal paths, or put each exterior arc on its own cycle at cost one. The verifier enumerates all simple internal paths, including zero-length paths at one vertex. It covers their remaining edge loads with simple internal cycles, testing the total cost of those cycles and of all splits against the table. Exterior arcs from different original cycles are never joined, so outside intersections among those cycles do not affect the lift.

We first exclude $K_4$ and an induced wheel with four rim vertices. All vertices in either subgraph have degree four, so there are four ports. Adding an exterior vertex incident with at least three of them would produce a cut of size at most two. The only possibilities in that case are the full graphs $K_5$ and the octahedron, with explicit covers. Otherwise split duplicate endpoints between the two groups and use the table.

Two triangles sharing edge $ab$ form a diamond once $K_4$ is excluded. Let $x,y$ be the respective exterior neighbours of $a,b$ and let $C,D$ be the two-element exterior neighbour sets at the tips. Try grouping $x$ with $C$ and $y$ with $D$, or reversing their roles. If both fail, either one of $x,y$ belongs to both $C,D$ (giving a wheel unless there is a $K_4$), or one tip is adjacent to both $x,y$. In the second case $x=y$ would give a $K_4$. If they are distinct, the central triangle and the three tips form a $3$-sun. Any edge between its tips would give an induced wheel, which was excluded.

If no exterior vertex of the $3$-sun sees all three tips, the two ports at a tip can be split so that the other two tip-pairs are kept together. Choose a split tip whose neighbour pair differs from each other pair. Its ports can each be assigned opposite to the unsplit tip using the same exterior endpoint, if any. They cannot be forced into the same group. Apply the $3$-sun row. If exactly one exterior vertex $w$ sees all three tips, use $S^+$. There are three or four remaining ports, and no exterior vertex has three: adding one would leave a cut of size at most two and would give a second common neighbour. Separate duplicates and apply an $S^+$ row. Finally, if two vertices see all three tips, adding both leaves at most two outgoing edges, so the resulting eight-vertex bank is all of $G$. The verifier gives explicit covers for both possibilities for the edge between them. No triangles can therefore share an edge.

## 4. Removing the remaining triangles

Form the intersection graph on the triangles of $G$. If a triangle has at most one neighbouring triangle, choose two of its vertices belonging to no other triangle. Delete its three edges. This cannot disconnect $G$: the triangle contributes at most two edges to any cut. A new bridge would give a cut of size three in $G$, containing two triangle edges. Such a cut is nontrivial since the triangle vertices have degree four. Suppress the two chosen vertices, which now have degree two. Their exterior neighbour pairs are nonedges and cannot coincide: even sharing an exterior neighbour would have created an edge-overlapping triangle. Lift a cover of the smaller graph and add two copies of the deleted triangle.

If instead the intersection graph has minimum degree at least two, take a shortest cycle $T_1,\ldots,T_\ell$. Let $v_i=T_i\cap T_{i+1}$, and write $w_i$ for the third vertex of $T_i$. The cycle has length at least four, since three distinct intersection vertices would themselves form an edge-overlapping triangle. It is chordless; with the absence of edge overlaps, this makes all $v_i,w_i$ distinct. Delete the edges $v_{i-1}v_i$ of the central cycle $Q$. The perimeter through the $v_i,w_i$ remains, and its edges cannot be bridges. For any other edge, connectivity after its deletion follows by replacing each central edge in walks with its two-edge perimeter detour. Suppress the now bivalent $v_i$, obtaining distinct new edges $w_iw_{i+1}$ which were not present before (they would have given edge-overlapping triangles). Lift a cover of the resulting $n-\ell$ vertex graph and add two copies of $Q$. This covers all and only the deleted edges twice, on top of the lifted cover of the retained edges, using at most $n-\ell-1+2\le n-1$ cycles. Hence the original minimum counterexample is triangle-free.

If $G$ is not 4-regular, the [ordinary CDC theorem](https://arxiv.org/abs/2607.16356v3) gives a cover of total length $2|E(G)|\le 4n-2$. Every member has length at least four, so there are at most $n-1$. If $G$ is 4-regular, a longest path has an endpoint with four neighbours on the path, giving a cycle of length at least five. Delete that cycle, decompose the even remainder into cycles, and double the resulting decomposition including the chosen cycle. Its total length is $4n$, all lengths are at least four, and one is greater than four. Again the cover has at most $n-1$ cycles.

## Related Work

- [J. A. Bondy, *Small cycle double covers of graphs* (1990)](https://doi.org/10.1007/978-94-009-0517-7_4): original question.
- [H.-J. Lai, X. Yu, and C.-Q. Zhang, *Small circuit double covers of cubic multigraphs* (1994)](https://doi.org/10.1006/jctb.1994.1012): smaller bound for cubic graphs known to have a CDC.
- [A. Granville and A. Moisiadis, *On Hajós’ conjecture* (1987)](https://dms.umontreal.ca/~andrew/1987.php): the stronger decomposition result for Eulerian graphs of maximum degree four.
- [OpenAI, *A proof of the cycle double cover conjecture* (2026)](https://cdn.openai.com/pdf/04d1d1e4-bc75-476a-97cf-49055cd98d31/cdc_proof.pdf) and [Oum’s exposition](https://arxiv.org/abs/2607.16356v3): existence of an ordinary cycle double cover, without the smallness bound.

Oum’s [§9.1 (v3)](https://arxiv.org/html/2607.16356v3#S9.SS1) applies Lai–Yu–Zhang to obtain the stronger $n/2$ bound for simple 2-connected cubic graphs other than $K_4$, whose three Hamilton cycles form a double cover. His eight-cover result (§9.2) counts Eulerian subgraphs, not individual cycles. [Counting Small Cycle Double Covers (2025), v1](https://arxiv.org/abs/2506.10604v1), Theorems 1 and 4, treats planar classes and gives a separate proof for planar cubic graphs. The new case here is mixed degree three and four without a planarity assumption, handled by local replacements.

This proves Bondy’s bound for all simple bridgeless graphs of maximum degree four, not for arbitrary maximum degree. Run the exact finite verification with the command shown in [README.md](README.md). The argument is not formalized in Lean.

Posted by Alexey Kravatskiy. Part of [SLOP](https://mathnotslop.github.io/).

**AI usage.** OpenAI Dot with GPT-6.3 Astra (Max) developed the proof and exact verifier. OpenAI Dot separately replayed all finite checks.
