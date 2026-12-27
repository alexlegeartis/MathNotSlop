# Klazar (2000): exact weighted enumeration of 21-free hypergraphs by their span chains, and a 7^W bound

**Candidate / scope:** independent mathematical proof, not published by this lane. Full quantitative counterpart of Theorem 4.4 (indeed stronger than its threshold 10) and exact all-coefficient finite formulas for the three enumerations in Theorems 4.5–4.7. The source's broad request does not explicitly demand algebraicity, but those theorems do supply algebraic equations and evaluated sharp exponential constants. We have **not** proved that the new generating functions are algebraic or evaluated their sharp rates. Therefore conservative qualified advance, not a claim of full closure of all four analogous theorem statements. No cash prize.

## Exact source and prior
Martin Klazar, Counting pattern-free set partitions II: noncrossing and other hypergraphs, Electronic Journal of Combinatorics 7 (2000), R34, p23 §6: “It would be nice to have counterparts of Theorems 4.4–4.7 for 21-free hypergraphs.” Primary author/journal text https://emis.de/ft/5674#page=23 ; definition p17, Theorems 4.4–4.7 pp13–17, Theorem 5.1 pp19–20. Definition hypergraph finite multiset of nonempty subsets of positive integers, isomorphism by increasing relabelling; support has no isolated vertices. Weight i(H)=sum of edge cardinalities with multiplicity; order v(H)=support size; size e(H)=number of edges including multiplicity. Avoidance 21 means there are no distinct edge instances X,Y and a<b<c<d with a,d∈X and b,c∈Y. No restriction on edges both possibly parallel.

Thm4.4 gives eventual a_W<10^W for all 12-free hypergraphs of weight W. Thm4.5 non-simple 12-free weight GF algebraic and sharp growth 6.06688…; Thm4.6 simple weight GF cubic and sharp growth 5.79950…; Thm4.7 simple order GF cubic and sharp growth 63.97055…. Source Theorem5.1 proves simple 21-free graphs counted by size m (no isolated vertices) have GF (8): (1+11x−sqrt(1−10x−7x²))/(16x); radius rho=1/(5+4sqrt2). This graph result is essential prior, explicitly credited; it is not our enumeration claim. The separate §6 bijective explanation request for Thm5.1 is known by de Mier arXiv:math/0602195 (2006), JCT A 2007, graph crossings/nestings via Ferrers fillings; their graph scope is distinct from arbitrary hyperedges. General forbidden-pattern linear/exponential hypergraph bounds and source Theorem5.2 maximal simple 21-free hypergraphs credited. We have not proved firstness.

Priority: live main README blob c935a9e66278466e435960e93d7c8237fc82b8c5 no Klazar/nonnesting hypergraph/21-free hypergraph hit; full direct LTS 94,417 rows returned only unrelated Keith-number record, Vibe 1,546 zero. Direct prior searches exact phrase 21-free hypergraphs, nonnested/nonnesting hypergraphs, author title, coefficient 123577, and targeted Hexagon/Zenodo/ProbXiv/aiXiv/EulerSolve/TrueTuring/Qunxing/MathDiscoveries no exact span-factorization result in indexed returns. Initial span idea arose during reading before full LTS gate finished; proof and bound completed after. Final recheck forthcoming. No absolute novelty guarantee.

## Exact finite weighted enumeration

Use variables w for number of edge instances and z for weight. For auxiliary universe [N], allow unused vertices; let U_N^s(w,z) and U_N^m(w,z) be generating polynomials or formal series of simple and arbitrary 21-free hypergraphs with all vertices in [N].

A non-singleton edge E has span (l,r)=(min E,max E), l<r. Let T be the set of distinct spans (ignore multiplicities). Condition 21 can equivalently be tested by asking whether the OPEN interval (l,r) of one edge contains at least two vertices of another edge. Therefore any two distinct spans cannot be strictly nested (a<c<d<b). Conversely span pairs alone have no such nesting iff the elements of T form a chain in the coordinatewise partial order on pairs (l,r); sort increasing first coordinate then second, and the second coordinates must be nondecreasing. All spans are nonnesting graph edges; endpoints may share.

Fix one span F=(l,r)∈T. Define
p=max({l} ∪ {b:(a,b)∈T,a<l}),
q=min({r} ∪ {a:(a,b)∈T,b>r}),
J={t∈[N]:l<t<r,p≤t≤q}.
Define upper prefix A={t∈J:t<max({l}∪{b:(l,b)∈T,b<r})} and lower suffix B={t∈J:t>min({r}∪{a:(a,r)∈T,a>l})}. All other edge instances with distinct spans are avoided iff interior I⊂J obeys |I∩A|≤1 and |I∩B|≤1.

Proof of iff. For another span (a,b), chain comparability excludes either a<l<r<b or l<a<b<r. If a<l and b>l, then b≤r, and F's left endpoint is strictly inside (a,b); hence no F interior vertex strictly below b. If b≤l this imposes nothing. This is precisely p-trimming. If b>r and a<r, then a≥l, and F's right endpoint lies inside (a,b); hence no F interior vertex above a. If a≥r this imposes nothing. This is q-trimming. If a=l,b<r, neither endpoint of F is strictly inside (a,b), so at most one F interior vertex less than b, exactly A cap. If b=r,a>l, similarly B cap. If a>l,b<r the endpoints of E would violate chain, already excluded; if a<l,b>r also excluded. The remaining noninteracting positions impose nothing. Thus conditions depend ONLY on spans, not other interiors. Each edge in turn must satisfy them, so independent across spans.

Let m=|J|, a=|A\B|, b=|B\A|, d=|A∩B|, c=|J\(A∪B)|. The interior-choice polynomial
P(z)=(1+z)^c[(1+a z)(1+b z)+d z]
follows because one may either select at most one each from A-only and B-only, or select exactly one common position and no other capped position. In particular P(0)=1 and [z]P=m.

If span F occurs at least twice, avoidance between its instances holds iff each instance has ≤1 interior point, because their open interval is identical. Thus a pair edge and the m possible triples can occur with arbitrary multiplicities in the multiset case, or at most once in the simple case. Larger (≥4 vertices) edges can only occur as a SINGLE instance at this span, and cannot coexist with any other same-span instance. The nonempty local span factors are exactly
L_F^s=(1+w z²)(1+w z³)^m−1 + w z²[P(z)−1−m z],
L_F^m=(1−w z²)^−1(1−w z³)^−m−1 + w z²[P(z)−1−m z].
Here superscripts s,m denote simple and multiset, and subtraction of 1 in L^m is OUTSIDE the inverse product. Because singleton edges create no forbidden pair, they are independent at every vertex.

Therefore
U_N^s=(1+wz)^N Σ_{T chain in {(l,r):1≤l<r≤N}} ∏_{F∈T} L_F^s,
U_N^m=(1−wz)^−N Σ_{T chain} ∏_{F∈T} L_F^m.
Empty chain included. This is finite sum over ordered-graph skeletons, not over arbitrary hypergraphs or a tautological inclusion-exclusion over all forbidden configurations. Interior/edge multiplicity choices eliminated analytically.

Set P_N^j(w,z)=Σ_{k=0}^N (−1)^{N−k} binom(N,k) U_k^j(w,z) for j=s,m. Every H on [N] with k used vertices is the unique increasing embedding of a compressed H on [k] onto its support, giving U_N=Σ binom(N,k)P_k. Thus P_N exact support enumeration, all variables retained.

The ordinary weight GF is Σ_{N≥0}P_N^j(1,z), coefficientwise finite, since each used vertex contributes at least one incidence. The simple order GF is Σ_{N≥0}P_N^s(1,1)x^N. More generally the full trivariate series Σ_N P_N^j(w,z)x^N is explicit. For fixed N, all chain skeletons can be enumerated as ordered vertex pairs in product order (nondecreasing coordinates, distinct pairs), avoiding double-exponential enumeration of 2^(2^N−1) simple hyperedge families. No claim algebraic generating function or polynomial time.

Diagnostic (exact integer arithmetic, sanity only): exhaustive simple hypergraphs for N=0,1,2,3,4 in universe [N] yield total U_N^s(1,1)=1,2,8,128,4096; every coefficient in (edge count,weight) matched formula. For multisets truncated incidence weight ≤8 in [N], N=0..4, counts 1,9,95,895,5774, every such coefficient matched independent direct recursion over all nonempty subsets with explicit pair test and multiplicity eligibility. First simple strict-support order counts N=0..5: 1,1,5,109,3625,123577.

## Strong universal exponential bound

A crucial sharper fact: the permitted J sets for DISTINCT spans are DISJOINT. If (l,r),(l',r') distinct with l≤l',r≤r' and t lies in both, when l<l' the earlier end r trims J_{l',r'} to t≥r, contradiction t<r. When l=l', necessarily r<r', so the later end trims J_{l,r} to t≤l, contradiction t>l. This establishes disjointness even with shared span endpoints and without using caps.

Fix a REAL z∈(0,1) and set edge-count variable w=1. Use idempotent formal marker u_t per vertex (u_t^2=u_t), with nonnegative numeric coefficients; coefficient of product of distinct markers sums weights of configurations with exactly that used interior support. Put A0=z²/(1−z²), q0=z³/(1−z³), r0=q0/z²=z/(1−z³).

For a span F, small-edge (pair/triples) multiset weighted factor with markers is (1−z²)^−1 ∏_{t∈J}(1+q0 u_t)−1. Constant coefficient A0. For a nonempty marked subset of size k, coefficient divided by A0 is q0^k/z²=z^{2k−2}r0^k. Larger admissible single edges with k≥2 interiors each add at most z^{k+2}, divided by A0 equals (1−z²)z^k=(1−z²)(1−z³)^k r0^k. For k=1 only the small term contributes, exactly r0. For k≥2,
z^{2k−2}+(1−z²)(1−z³)^k ≤ z²+1−z²=1.
Hence the exact factor, coefficientwise in idempotent markers, is bounded above by A0∏_{t∈J}(1+r0 u_t). This majorizes all possible large-edge caps, so exact permissible subsets not needed for this estimate.

Independent singleton multiset factor at vertex t is 1+z/(1−z)u_t. Because distinct J disjoint, provide every vertex the larger factor (1+r0u_t)(1+z/(1−z)u_t)=1+d0 u_t in the idempotent algebra, where C0=(1+r0)/(1−z) and d0=C0−1. For a skeleton with k used endpoint vertices, all endpoints are already covered by its obligatory nonempty span factors. Sum markers at such endpoints by evaluating u=1, factor C0^k. Require every extra, nonendpoint vertex to be used, hence extract the corresponding marker from its factor, giving d0 per extra. The numeric bound is A0^M C0^k d0^j for a fixed placement of j extra vertices, where M=|T|. It remains valid if a candidate interior position coincides with another span's endpoint; those markers were evaluated at 1. It also covers empty skeleton (only singletons) with k=M=0.

Compress T to ordered graph on its k endpoints. Extra, nonendpoint vertices occur in k+1 gaps, including before first and after last. The number of ways to insert j labelled-in-order extra vertices is binom(k+j,k). Sum over j≥0 assuming d0<1:
Σ binom(k+j,k)d0^j=(1−d0)^−k−1.
Thus contribution from compressed skeleton bounded by A0^M C0^k (1−d0)^−k−1. Since k≤2M and C0/(1−d0)>1,
F_m(z):=Σ_N P_N^m(1,z) ≤ (1−d0)^−1 Σ_{M≥0} a_M [ A0(C0/(1−d0))²]^M,
where a_M counts simple 21-free graphs of M edges with no isolated vertices, EXACTLY source Theorem5.1. All sums nonnegative and justified by monotone summation; no analytic continuation needed.

At z=1/7,
r0=49/342, C0=2737/2052, A0=1/48, d0=685/2052<1.
The argument of the graph GF is
A0(C0/(2−C0))²=7491169/89697072 < 3/32 < 1/(5+4sqrt2).
For last comparison, 5+4sqrt2<32/3 follows from sqrt2<17/12. So graph series converges and F_m(1/7)<∞. If h_W=[z^W]F_m, then h_W 7^{-W}→0 because its nonnegative series converges. Consequently h_W=o(7^W), in particular h_W<7^W for all sufficiently large W. Source requested counterpart of 10^W Thm4.4 is fully answered, and bound applies also to simple hypergraphs. It is not asserted sharp.

Optional elementary observation: both weight count sequences and simple order counts are supermultiplicative by ordered disjoint union. For fixed W1,W2, boundary recovered uniquely by cumulative incidence degrees until W1 (strictly increasing at each used vertex). For order N1,N2 boundary is predetermined. Their exponential rates therefore exist by Fekete; weight rate ≤7, order rate finite by source maximal enumeration or graph skeleton/disjointness bound. Exact coefficients give lower approximants to the rates, not numerical/closed sharp constants claimed.

## Boundaries/limitations
This is an exact all-parameter finite coefficient formula and substantial improved exponential bound, but not the algebraic GF equations or sharp evaluated growth analogues in source Thm4.5–4.7. Distinguish original §6 broad research programme from exact Thm4.4 counterpart already achieved at <7. No independent new question count assigned pending root review. This candidate uses primary source graph GF and standard chain/monotone skeleton enumeration; not novelty of nonnesting graph counts. No external communications, prize, Git mutation or publication.

AI usage: OpenAI Dot subagent independently conceived endpoint-span skeleton, interior polynomial, support inversion and marked generating-function bound; an exact finite check was performed, not proof substitute. Independent reviewers: independent root mathematical and primary-source audit PASS. Accepted full scope: counterpart to Theorem 4.4 only.

Final priority recheck at 23:46–48 UTC: freshly fetched main README blob c935a9e66278466e435960e93d7c8237fc82b8c5 zero; direct full LTS 94,417 again one unrelated Keith-number title, Vibe 1,546 again zero. Additional exact phrase and count searches no same-scope record surfaced. No firstness guarantee.
