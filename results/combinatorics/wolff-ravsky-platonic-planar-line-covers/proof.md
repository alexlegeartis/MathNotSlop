# Proof of the exact planar line-cover numbers

## Icosahedron

The strong planar affine line cover number of the icosahedral graph is exactly 15.

Upper from primary published Fig6(a). The lower is certified by an independent small finite exhaustive proof. No floating-point coordinates/solver are used in certificate. Details:

Label vertices 0 and 11 opposite poles; u_i=1+i, v_i=6+i for 0≤i<5 modulo5. Edges 0u_i, 11v_i, u_i u_{i+1}, v_i v_{i+1}, u_i v_i, u_i v_{i-1}. This is the icosahedral graph. Its 20 triangular faces are exactly all three-cliques. It is 3-connected and has unique planar embedding up to reflection (Whitney), and automorphisms act transitively on its triangular faces (regular polyhedron). Thus wlog outer face {0,1,2}. Every crossing-free drawing of this maximal planar graph partitions the nondegenerate outer triangle into the other 19 triangles, all vertices except 0,1,2 strictly interior. A nondegenerate drawing forbids vertex lying in unrelated edge interior and forbids edge crossing/overlap. The three boundary edges occupy three fixed distinct lines, no interior edge can lie on one of them.

For any other line covering at least one edge, record signs t_i∈{-1,0,+1} of its oriented affine equation at each vertex. Since the line meets triangle interior and is not one of its sides, among outer signs either all nonzero with at least one each sign, or exactly one zero and the remaining two opposite. Up to reversing orientation, these give exactly six triples (1,-1,-1),(-1,1,-1),(-1,-1,1),(0,1,-1),(1,0,-1),(1,-1,0). All 9 internal signs free; enumerate 6×3^9 assignments. Include every possible isolated vertex on the line, not just those incident with an edge it covers.

For each sign assignment, form a trace graph with one node per zero vertex and one node per crossed edge (edge endpoints opposite signs), using distinct labels 12+edge index for crossed-edge interior points. Every edge with zero endpoints lies wholly on line and induces a trace edge. For each of 19 triangles: if two zeros, its trace is precisely their edge, already included; if one zero and remaining signs opposite, connect zero vertex to opposite-edge crossing; if no zero and mixed signs, connect its two crossed-edge points; if one zero and remaining signs equal, no further edge; else empty. Three zeros in one face impossible by nondegeneracy. This is exactly the affine line intersection with the triangulation, represented without coordinates. Since actual intersection with convex outer triangle is a single nontrivial segment, the trace graph must be a connected path with exactly two degree-one nodes on outer boundary; all zero vertices appear. The algorithm retains only such assignments, reads ordered zero vertices along that path, and defines line support S as vertices incident to an edge with both endpoints zero. All actual lines are retained. The trace condition is merely necessary, not claimed sufficient. Every graph edge in induced subgraph G[S] lies on the line, and is covered. Conversely all covered edges are in G[S]. Extra isolated zeros may exist and are retained in the variant. There are exactly 318 distinct nonempty support sets and 5,616 retained variants by the verifier.

Two distinct actual supporting lines can share at most one graph vertex including isolated zero vertices. Moreover restricting one affine equation to a parametrization of the other line gives an affine function, so its ordered signs along the other line's consecutive zero vertices are weakly monotone (allow either direction). This applies to BOTH directions. Define supports incompatible if they share ≥2 support vertices OR none of their pairs of retained variants obeys both monotonicity checks and has ≥0 and ≤1 common zero vertex. This precisely necessary, not claimed global sufficient. There are 25,878 unordered incompatible support pairs, including common vertices. Supports with shared graph edge necessarily incompatible. No actual line set contains a selected incompatible pair. Thus any drawing with ≤14 total lines produces ≤11 distinct non-boundary supports, pairwise compatible, covering each of 27 non-boundary edges exactly once. (No duplicates possible between two distinct lines covering same edge.) The nine nonboundary edges incident with outer vertices must require nine different nonboundary supports: a line through one outer vertex has only one inward ray, cannot cover two different incident edges, and cannot pass through another outer vertex except along a boundary side.

The recursion below starts with all 27 edges uncovered and all 318 supports available, depth limit11. At a node each available support is compatible with every already selected support and shares no edge with them. If none of remaining edges, succeeds. Prune if depth exhausted; if number of uncovered outer-incident edges exceeds remaining depth; if uncovered edge count exceeds 5×depth (all retained supports have ≤5 edges, explicitly checked); if sum of the largest possible remaining support sizes is below uncovered count; if any uncovered edge lacks an available support. Otherwise choose an uncovered edge with smallest number of available supports; branch on each such support i; remove its covered edges and all incompatible supports (including itself); decrement depth. By induction this recursion explores at least one branch for every possible compatible exact cover of at most11 lines: in any such completion there is one chosen support containing the selected uncovered edge, its branch preserves all other completion supports, and each prune is a valid necessary inequality. All arithmetic integer/bitwise operations. Replays produce no cover after 112,463 calls, hence lower15. Numeric ILP initially suggested15 but is not part of proof.

 

## Dodecahedron: exact rational nine-line drawing

Six nonparallel lines indexed 0,...,5 with (slope, intercept):
```
(-10,-15), (3,-10), (6,-28), (7,12), (10,-12), (17,-2).
```
For the 15 unordered pairs of indices in lexicographic order, label the corresponding intersection points 0,...,14. They are all strictly inside the triangle with vertices A=(1000,5972), B=(1000,9988), C=(-1000,-6988) (counterclockwise). Each line's ordered five intersection labels in increasing x order:
```
0: 2,4,0,3,1
1: 6,8,0,7,5
2: 9,10,11,1,5
3: 9,6,2,13,12
4: 10,14,3,7,12
5: 11,14,8,4,13
```
Connect every pair of consecutive vertices in these six lists, except omit four segments (2,4),(0,8),(3,7),(11,14). All 24 candidate consecutive segments are distinct; 20 remain. Add outer pentagon boundary with five vertex labels:
```
15=A=(1000,5972)
16=B=(1000,9988)
17=intersection of line 0 and segment BC = (-189375/2311,1859085/2311)
18=C=(-1000,-6988)
19=intersection of line 5 and segment CA = (-12650/263,-215576/263).
```
Connect cycle (15,16,17,18,19,15), and five inward edges (5,15),(12,16),(2,17),(9,18),(11,19). Each inward edge lies on one of the six initial lines: respectively lines 2,4,0,3,5. The cycle lies on the three triangle sides. All vertices distinct. Since six line intersections are all internal, included inner edges are between consecutive crossings. Boundary inward edges are between the appropriate extreme intersection and triangle crossing on that line. Therefore all intersections of support lines where segments could cross are labeled vertices, not in an edge interior. Two collinear edges are disjoint except allowed shared endpoint. Boundary cycle only meets inward tails at specified endpoints; all remaining inner edges inside. Thus crossing-free. Exact arithmetic verifies all claims, including coordinates and order.

To establish that this graph is truly the dodecahedral graph (not just some cubic planar graph), use standard generalized Petersen graph G(10,2) with outer vertices 0,...,9, inner 10,...,19. Edges (i,i+1 mod10), (i,10+i), (10+i,10+(i+2 mod10)) for i=0,...,9. The bijection sending those labels in order to our drawing labels is
```
[0,3,1,11,19,18,17,2,13,4,7,14,5,10,15,9,16,6,12,8]
```
and maps its edge set exactly to specified 30 drawing edges. The standard G(10,2) vertex-edge graph is the dodecahedron; alternatively this may be seen by the two inner pentagonal faces and zigzag belt of ten pentagons. Hence D≤9. Published Prop7(d) lower gives D=9. We require no claim about optimal contiguous segment number or 3-dimensional cover.


## Reproduction and provenance

The two missing inequalities are established by [verify_icosahedron.py](verify_icosahedron.py) and [verify_dodecahedron.py](verify_dodecahedron.py), Python 3.10+ standard library only. Run both with assertions enabled; the exact outputs are:

```
PASS: support sets 318 variants 5616 incompatible pairs 25878 recursive calls 112463
PASS: 20 distinct vertices, 30 edges, dodecahedron, crossing-free, 9 lines
```

The published other halves, I≤15 and D≥9, are Fig. 6(a) and Proposition 7(d) of [Kryven–Ravsky–Wolff, revised arXiv version (2019)](https://arxiv.org/abs/1709.06965v3). The original joint 2017 prize offered one bottle of Franconian wine; no current eligibility or payment claim. The immutable [Lean statement](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/77dcfa88ea18dd1bb1318abed10b344fc08772b2/statements/mo-302928.lean) and [proof](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/77dcfa88ea18dd1bb1318abed10b344fc08772b2/proofs/mo-302928.lean) establish the prior ranges only (the submission is pending review in Left to Solve). No human or new Lean verification claimed; independent OpenAI Dot reviewer passed both mathematics and exact replay.