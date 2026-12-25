# Bárány–Lovász (1982), first open problem: positive-neighbor spans are unbounded in dimension three

## Original question

> “φ(vert K) lies in an n-dimensional subspace of R^m.” (1982, first open problem, p.325; under the strictly positive neighbor hypothesis.)

**Freeze 2026-12-25 20:45 UTC.** Independent coordinating OpenAI Dot mathematical and source review PASS on 25 December 2026. One exact historical question, not several for the strengthened conclusions. Key `barany-lovasz-1982-first-open-problem-positive-neighbor-span`, attempt `geom25-497`, geometry-I, prospective shard21.

## Primary and scope

I. Bárány and L. Lovász, *Borsuk's theorem and the number of facets of centrally symmetric polytopes*, Acta Math. Acad. Sci. Hungar. 40 (1982), 323–329, DOI 10.1007/BF01903592. Author PDF https://www.renyi.hu/~barany/cikkek/10.pdf#page=3 printed p325. The screenshot on PDF page3 directly confirms the first of two explicitly announced open problems: K ⊂ R^n is a symmetric convex polytope, φ: vert K → R^m \ {0}; at every vertex v, for ALL its graph neighbors v_i, there exist λ_i>0 with φ(v)=∑_i λ_i φ(v_i). Authors conjecture the image is contained in an n-dimensional linear subspace. The exact conclusion snippet is “φ(vert K) lies in an n-dimensional subspace of R^m.” No imposed oddness, unit norms, injectivity, convex coefficients, common weights or spectral signature. Our first witness satisfies oddness, common edge-type symmetric coefficients and equal norm, and our stronger witnesses oddness and reversible coefficients. The other p325–326 conjecture about f-vectors of simple centrally symmetric polytopes is separate and known by Stanley's 1987 theorem; not asserted new or refuted here.

## Theorem

For n=1,2 the dimension bound is true. For every fixed n≥3 and every target rank r, there is an n-dimensional centrally symmetric polytope K and an antipodal unit-vector-valued map φ on its vertices with span dimension ≥r satisfying the strictly positive neighbor relation. Moreover the relation can be chosen reversible: there exist positive diagonal masses D_v such that D_v λ_{vw}=D_w λ_{wv} on each edge. Equivalently a symmetric matrix M with strictly positive diagonal, negative entries exactly on edges, zero other off-diagonals has a kernel containing all coordinate vectors of φ. (No assertion that these span the whole kernel or that M has one negative eigenvalue.)

## 1. Short direct witness

Let K be the prism over a regular dodecagon, with vertices indexed by j∈Z/12 and height sign s∈{−1,+1}. Its three neighbors are (j±1,s), (j,−s). Set
φ(j,s)=(s cos(πj/3), s sin(πj/3), cos(πj/2), sin(πj/2)).
Every value has norm √2. On the first two coordinates the previous-plus-next sum is 2 cos(π/3) times the current value (equal to the current value), and vertical reflection negates it. On the last two coordinates this sum is zero, and vertical reflection preserves the value. Consequently
φ(j,s)=2φ(j−1,s)+2φ(j+1,s)+φ(j,−s).
This is an exact strictly positive relation including every neighbor. Central inversion sends (j,s) to (j+6,−s), hence reverses φ. Differences between top and bottom values span the first copy of R²; sums span the second (take j=0,1). Thus span dimension is 4>3. Dividing by √2 gives unit vectors. In n=1 the relation on a single edge forces rank at most one; in n=2 the polygon graph is cyclic, and solving the recurrence for the next vertex with nonzero coefficient shows rank at most two.

## 2. A centrally symmetric polyhedron with arbitrarily many independent local modes

Take a prism over a regular even N-gon (N≥4 even), choosing prism height equal to the polygon side length so its N side facets are squares. In every square F replace its exposed face by a shallow cap built from two nested square rings: original square vertices v_0,...,v_3 in cyclic order with v_0,v_1 at the top and v_2,v_3 at the bottom, rotated inner square a_i, then smaller parallel inner square b_i. The cap has precisely eight triangular side faces
v_i v_{i+1} a_i and a_i a_{i+1} v_{i+1},
four quadrilateral faces a_i a_{i+1} b_{i+1} b_i, and the top square b_0 b_1 b_2 b_3. Indices mod4. Thus a_i has exactly five neighbors v_i,v_{i+1},a_{i−1},a_{i+1},b_i, and b_i exactly three neighbors a_i,b_{i−1},b_{i+1}. Original vertices retain their three old prism neighbors and have additionally two a-neighbors from each of their two incident square caps.

**Explicit geometric realization, not simply a combinatorial assertion.** In local orthonormal coordinates in F with outward normal coordinate z, and units chosen so the outer square has circumradius1, set
v_i=(u_i,0), a_i=(r w_i,t), b_i=(r' w_i,(1+ε)t),
where u_i=(cos iπ/2,sin iπ/2), w_i=(cos(iπ/2+π/4),sin(iπ/2+π/4)), r=1/2, r'=1/4, ε=1/10 and t>0 small. Write h_v,h_a,h_b for horizontal support of the three squares. For a horizontal unit normal η to an outer-square edge, the exposed v-edge and unique a-vertex are tied by the plane
η·x + (h_v(η)−h_a(η)) z/t = h_v(η).
For η normal to an a-square edge, exactly one v-vertex and the a-edge are instead tied by this same formula. In both cases h_v>h_a>h_b and
ε(h_v−h_a)<h_a−h_b.
For the first class (h_v,h_a,h_b)=(1/√2,1/2,1/4), for the second (1,1/(2√2),1/(4√2)). Thus every b-vertex lies strictly below each triangular facet plane. Four further supporting planes normal horizontally to a-square edges join matching a- and b-edges:
η·x + (h_a−h_b)(z−t)/(εt)=h_a .
All v-vertices are strictly below by the same inequality. The b-square is exposed by z=(1+ε)t. These triangles/quadrilaterals, together with the original v-square base, are genuine two-dimensional faces of the cap hull; each edge is incident to exactly two listed faces. Since the facet adjacency graph of a convex 3-polytope is connected, this complete ridge adjacency exhausts the facets. In particular this gives precisely the asserted edges.

Implant all caps in the original prism by taking the convex hull of its vertices and all ring vertices. Every non-base cap supporting plane tends to its square's original supporting plane as t→0 (the positive coefficient on z grows like 1/t, or the plane is horizontal in its local chart). Every original vertex outside F is strictly below that limiting support. Every ring vertex of another square converges to a point in the relative interior of that other square, and is likewise strictly below it. By finiteness choose one sufficiently small common t so all listed support tests are strict against these other vertices, simultaneously. The old top/bottom facets remain supporting and unchanged because ring projections are strictly within side squares and the normal offsets are horizontal (in physical prism coordinates). Hence all listed cap faces and old top/bottom faces are genuine facets of the new hull, with all specified vertices extreme. They cover each edge exactly twice (old prism side-edge incidence between two caps, old top/bottom edges between a cap and retained face, and all internal edges as above); connected facet adjacency again shows there are no other faces. Opposite side caps are taken as negatives of one another, indexing vertices on the opposite facet so central inversion carries i to i+2 (top and bottom interchanged). Thus the new full-dimensional convex polyhedron is centrally symmetric.

## 3. Explicit positive neighbor equations of arbitrary rank, even antipodal

Use one scalar baseline coordinate f and one coordinate indexed by each opposite pair of square caps. For the old vertices, f=+1 on top and −1 on bottom. On a given cap oriented with v_0,v_1 top, define
(f(a_0),f(a_1),f(a_2),f(a_3))=(-20/7,0,20/7,0),
(f(b_0),f(b_1),f(b_2),f(b_3))=(-30/7,0,30/7,0).
For each opposite pair C,C', define its coordinate g_C to be (−1)^i at a_i,b_i of C, minus (−1)^i at corresponding vertices of C', and zero elsewhere. (The shift by two in the opposite indexing preserves parity.) Set φ=(f,g_C for all N/2 opposite pairs).

All vertices have nonzero φ: old vertices have f≠0, each new vertex has its local coordinate ±1. The map is odd by construction. Span dimension exactly N/2+1: any old vertex furnishes the first basis vector up to sign; subtracting the first-coordinate component of a ring vertex furnishes its corresponding local basis vector up to sign. This is arbitrarily large as N increases.

The positive row coefficients λ at each vertex are:
- a_i → a_{i−1}, a_{i+1}: 1 each; → b_i: 3; → v_i,v_{i+1}: 5 each.
- b_i → b_{i−1}, b_{i+1}: 1/4 each; → a_i: 3/2.
- any old vertex → the two original same-layer neighboring vertices: 27/7 each; → its vertical original neighbor: 1; → each of its four new a-neighbors (two from each incident cap): 1.

Check every coordinate:
For a local mode at a_i, its neighbor sum equals (−2+3) times its value; at b_i equals (−1/2+3/2) times its value. Old vertices see zero in base neighbors and in each incident cap precisely the opposite alternating values at two consecutive a-indices, so their local-mode contributions cancel. Other caps' coordinates are zero in all relevant places. For f, each of the two ring sequences has f at previous-plus-next summing to zero, and f(b_i)=3f(a_i)/2. At b_i the relation is immediate; at a_i the sum is 3f(b_i)+5(f(v_i)+f(v_{i+1})), which equals f(a_i) by the displayed values (when i=0, −90/7+10=−20/7; when i=2 signs reverse; mixed sides i=1,3 give zero). For an old top vertex, each incident square contributes one a-value −20/7 and one zero; the same-layer neighbors and vertical neighbor yield 2*(27/7)−1. Total 54/7−1−40/7=1. The old bottom case is its negative.

All row coefficients are strictly positive. Reversibility: assign initial masses 5 to old vertices, 1 to all a_i, 2 to all b_i. For each of the six edge types the products mass × directed coefficient are the same in either direction: old-old horizontal or vertical obvious, old-a 5·1=1·5, a-a and b-b same masses, a-b 1·3=2·(3/2). Thus M=D(I−Λ) is symmetric with positive diagonal, strict negative entries on graph edges and zero on other off-diagonals. To normalize φ individually, define ψ_v=φ_v/||φ_v||, new weights λ'_{vw}=λ_{vw}||φ_w||/||φ_v||, and masses D'_v=D_v||φ_v||²; all properties continue, including oddness. No stochastic averaging condition is asserted, and indeed the coefficient sums need not be one.

## 4. Every larger source dimension

For k=n−3>0 take the Cartesian product with a k-cube centered at zero. Label its vertices by the map on the 3-polytope alone. Product graph neighbors are old polytope-neighbors with fixed cube coordinate and k cube neighbors with fixed polytope coordinate. Give the first set half their previous coefficients and each cube neighbor coefficient 1/(2k); their sums produce half φ and half φ respectively. All coefficients are strictly positive and the image span unchanged, odd under central inversion; reversible masses remain those of the old polyhedron repeated on cube vertices. Thus arbitrary rank in every n≥3, while §1 gives exact n≤2 distinction.

## Related Work and scope

Current repository actual entire README read at 2026-12-25 20:42 UTC SHA e5c4806a04dc5c9cbdd8ed227d82583490dac869, no exact title or Bárány–Lovász hit. Complete public LTS solved export count 89144 at this check, no exact paper title, author conjunction, author-PDF URL match. Targeted searches of first open problem's precise wording, DOI, positive-neighbor embeddings and counterexamples found no direct match; papers citing this article predominantly resolve its *second* f-vector conjecture or discuss the Borsuk theorem. Distinct relevant later result: Lovász–Schrijver, *Nullspace Embeddings for Outerplanar Graphs* (2017), https://ir.cwi.nl/pub/27485/27485.pdf#page=2 DOI 10.1007/978-3-319-44479-6_23, pp572–574. They require a symmetric well-signed graph matrix with exactly ONE negative eigenvalue (“good”), and show the planar corank bound. The 1982 printed question has no inertia requirement; our symmetric stress matrices necessarily lie outside that good class at rank>3. Do not conflate the 1987 Stanley lower-bound result https://klein.mit.edu/~rstan/pubs/pubfiles/74.pdf with the first question. The original paper's actual theorem is unaffected; only its proposed alternative conjecture is refuted. No absolute novelty claim; independent mathematical and source review passed on 25 December 2026. No computation is needed for either construction.
