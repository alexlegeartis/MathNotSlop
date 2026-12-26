# Global graph distance law counterexamples

For a list of positive integers a=(a₁,…,a_g), define a connected metric graph G_a with root o, g distal vertices v_i, and a_i distinct arcs joining o to v_i, each of common length ℓ>0. Interiors disjoint. No other identifications. It can be represented as a simple bipartite graph by inserting one distinct midpoint vertex in every arc and assigning both new edges length ℓ/2. This changes neither metric nor probability law nor homotopy type. Put M=∑a_i, P=∑a_i(a_i−1). All graphs below have total length Mℓ=1 by choosing ℓ=1/M.

**Distance distribution formula.** Sample independently two points under normalized arclength. Equivalently choose independent arcs uniformly among the M arcs, then choose positions ℓU, ℓV from the root, U,V iid uniform [0,1]. Endpoints have zero mass.
- Same arc, probability M/M²=1/M: distance ℓ|U−V|. The direct subarc is shortest: routes via root/end have at least its length, and a route using a different parallel arc has additional length ℓ, so also no shorter.
- Distinct arcs of same group (same distal vertex), probability P/M²: distance ℓ min(U+V, 2−U−V). One can connect via common root or common distal endpoint; crossing another full arc cannot shorten these paths. More explicitly when taking root of first arc and distal endpoint of second, path length ≥ℓ(U+1+1−V)≥ℓ(U+V), and symmetric cross choice ≥ℓ(2−U−V) or ≥ℓ(U+V). Thus min as stated. 
- Distinct groups, probability (M²−M−P)/M²: root o separates groups, and distance of each point from o along its arc is its coordinate (route via distal endpoint plus another arc has length ≥ its coordinate). Hence distance ℓ(U+V).
This is an exact mixture, depending only on ℓ, M, P. Therefore any two partitions with the same sum and same sum of squares give exactly equal global distance CDFs, hence LH=0.

**Homotopy formula.** Connected graph G_a has M edges and g+1 vertices in the arc description, so β₁=M−g. Midpoint subdivision preserves β₁. If g differs, homotopy types differ because H₁ ranks differ.

**Six-arc explicit counterexample.** Take a=(4,1,1) and b=(3,3), M=6, both sum of squares 18, P=12. Thus exact globally equal distributions; however g_a=3, g_b=2, so β₁=3 versus 4. They both admit finite connected simple subdivisions, no self-loops even in original arc description, and all arcs are of length 1/6. In dimensionless variable T=6d(X,Y) their common probability density is
f(t)=1/3+5t/6 for 0<t<1,
f(t)=(2−t)/2 for 1<t<2,
and zero otherwise. Indeed the three weights are respectively 1/6,1/3,1/2, and the respective densities on (0,1) are 2(1−t),2t,t, with only last continuing as 2−t on (1,2). Integral 1. This optional formula verifies exact equality beyond finite moments.

**Arbitrarily large rank discrepancy, even bridgeless.** Replace lists by (12,3,3) and (9,9), sum M=18, squares 162, P=144. All groups have ≥3 arcs, so every arc belongs to a cycle; no bridges, no degree-one vertices, no self-loops, and with midpoints simple graph realization. Repeat each entire list t times with common root and use ℓ=1/(18t). Then M=18t and P=144t both, but group counts 3t versus 2t, and first Betti ranks 15t versus 16t. Thus homotopy discrepancy t can be arbitrarily large under identical full global distance law (law may vary with t). Both examples also have same diameter 2ℓ, total length1, and all edges same length, not an artifact of edge lengths or disconnected graphs.

The original question and references are in `note.tex`.

