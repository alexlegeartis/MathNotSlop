# The missing exponent in Propp–Blum Problem 30 (1999)
Status: complete new remaining assertion, independent root audit PASS; no prize claim, no Git. Discrete lane, 2026-12-26. Slug propp-triangle-exact-two-adic. Suggested importance ★4: a named 27-year-old whole question with explicit September 2026 remaining obstruction; not a Wikipedia flagship. 
## Primary and scope
James Propp, “Enumeration of Matchings: Problems and Progress”, MSRI Publications 38 (1999), pp.255–291, https://arxiv.org/pdf/math/9904150v2#page=33, printed p.285, Figure14 and Problem30. Problem is attributed to Matt Blum by Propp. The exact source asks for divisibility by 3 of the perfect matching count of his isosceles right triangle graph with extra edges; the remaining claim is stated in the source as “show that the exact power of 2 dividing the number of matchings is 2^{n/4} when n is 0 modulo 4”, and the other congruence asks that n≡3 mod4 give odd count. Other n have odd vertex count and hence no perfect matching; positive n only. See original page for complete wording. The current author-hosted update https://faculty.uml.edu/jpropp/eom.pdf has the same Problem30, Fig14, PDF p42. No prize offered there.

Aidan Dunkelberg, “One and Seven-Eighths Divisibility Problems of Propp”, arXiv:2609.38493v1, submitted 29 Sep 2026, https://arxiv.org/pdf/2609.38493v1; Fig3 p3 matches Fig14 of Propp (rotation only). Theorem2.1 gives v2≥n/4 for n≡0 mod4 and v2=0 for n≡3 mod4; Theorem2.4 gives 3 | M(T_n) for all n. Remark1 p4 explicitly leaves v2≤n/4 for n≡0 mod4 as the missing assertion (tested up to n=100), and says it suffices to find a reduced subgraph with odd count. Section2 Eq(1) proves M(T_n)=2^{n/4}M(R) for ANY reduced subgraph R. This note proves exactly the missing assertion using that identity, not an independent reinvention of all prior results. Combining with Dunkelberg Theorems2.1 and2.4 gives the full original Problem30. Problem31 is already solved by Hwang–Sheikh–Hartke (2009), not our contribution.

## Theorem
For all k≥1, the graph T_{4k} of Propp Problem30 has exactly 2^k times an odd number of perfect matchings. Consequently the entire divisibility profile of the original question holds, by combining with Dunkelberg's cited theorems.

## Graph identification and reduction
Put m=2k, n=2m=4k. In the triangular graph use Cartesian coordinates (x,y) integers with x,y≥0, x+y≤n−1. Include all edges between vertices at lattice distance one horizontally or vertically. Include all additional edges with coordinate differences (±1,±1) when both endpoints have x+y odd. This is the diagonally rotated triangular array of Propp Fig14: vertices at odd x+y are corners, linked into square-grid horizontal/vertical rows in the rotated plane, and even x+y vertices are the centers joining the adjacent corners. The top row x+y=n−1 contains n corners, the next row contains n−1 centers, alternating down to the last single center. Its reflection axis exchanges x and y. To compare with OEIS A071105's coordinates (X,Y) with 0≤Y≤X<n use X=n−1−x,Y=y, so the extra edges join even X+Y for this even n; this agrees with the OEIS coordinate rule.

Explicitly reparametrize corners as C_{u,v} with u=(x+y−1)/2 in 0..m−1 and v=(x−y−1)/2 in I_u=[−u−1,u]∩Z. Centers D_{u,v} have u=(x+y)/2 in 0..m−1 and v=(x−y)/2 in J_u=[−u,u]∩Z. Corner edges are nearest-neighbor grid edges in (u,v): same row v±1 or adjacent row u±1 at fixed v, whenever both endpoints exist. A center D_{u,v} neighbors exactly the existing corners C_{u,v−1}, C_{u,v}, C_{u−1,v−1}, C_{u−1,v}. There are no center-center edges. Reflection sends C_{u,v} to C_{u,−v−1}, D_{u,v} to D_{u,−v}. Thus the axis consists of D_{u,0}. From top to bottom u=m−1,...,0, so Dunkelberg's a_i vertices (alternating first, third,... on the axis) are precisely odd u. 

Define R by deleting, at EACH D_{u,0} with odd u, the edges to its right-side neighboring corners C_{u,0}, C_{u−1,0}; retain its left-side neighbors and all remaining edges. This is a reduced subgraph in the exact sense of Dunkelberg Lemma2.2 (Ciucu 1997 matching symmetry). Each axis a_i has to match one of the two sides, and all 2^k reduced subgraphs have the same matching count by that lemma. Their matching sets partition the full set, since there are no axis edges. Hence M(T_n)=2^k M(R). It only remains to show M(R) odd.

## Parity as a matrix problem
Over F2 write adjacency A_R=[[C,B],[B^T,0]] with the corner vertices first, C their ordinary symmetric zero-diagonal nearest-neighbor adjacency, B the corner-center incidence. Counts are |corners|=sum_{u=0}^{m−1}(2u+2)=m(m+1), |centers|=sum(2u+1)=m². For every finite simple graph, det adjacency mod2 equals parity of its perfect matchings: the permutation expansion pairs each permutation with its inverse unless it consists entirely of fixed points and 2-cycles. Fixed points contribute zero by zero diagonal; a fixed-point-free involution corresponds precisely to a perfect matching, with edge factors 1. This avoids any Pfaffian signing or rational division.

Let W=ker B^T be the corner subspace. We will prove dim W=m, so B has independent columns, and the restriction of the bilinear form C to W is nondegenerate. Indeed if (q,z)∈ker A_R then q∈W and Cq+Bz=0. Multiplying by w^T for every w∈W gives w^TCq=0, hence q=0 by nondegeneracy. Then Bz=0 implies z=0. Thus det A_R≠0 and M(R) odd.

## Solve W exactly
For corner values q_{u,v}, extend each row by zero outside I_u and set q_{−1,v}=0. Define h_{u,v}=q_{u,v}+q_{u−1,v}. At each center except the cut D_{u,0} (odd u) the constraint is h_{u,v−1}+h_{u,v}=0. For even u all v∈J_u are present, connecting every consecutive pair in I_u: h_{u,v} is a constant c_u on the entire I_u. For odd u the cut constraint is h_{u,−1}=0; all other consecutive pair equations remain. Therefore h=0 on the negative half [−u−1,−1] and h=c_u on the right half [0,u]. This holds even at u=0 (one unconstrained row constant). In every row c_u is arbitrary and independent of all earlier values: set q_{u}=q_{u−1}+h_u with zero extension, recovering each corner value. Conversely the center equations force exactly this recurrence. Hence W has dimension m.

For each i∈[0,m−1] define e_i∈W by c_i=1 and other c_j=0. Its support is the fixed rectangle of corner vertices
   {(u,v): i≤u≤m−1, v∈S_i},
where S_i=[−i−1,i] if i even, and S_i=[0,i] if i odd. This follows by propagation with zero extensions, since I_u expand with u. The e_i form a basis, and B has full column rank m².

## Bilinear restriction: an invertible triangular block
For any two distinct basis indices i,j, e_i^T C e_j is, mod2, the sum over corner edges with both ordered possible assignments of endpoints to supports e_i,e_j. Compute relative to the row direction u and column direction v.

For horizontal edges (fixed u), no contribution before u=max(i,j); thereafter both row supports are exactly the fixed intervals S_i,S_j. If i,j both even and i<j, S_i is strictly contained in S_j, with at least one extra point on both sides. If one index is even and the other odd, write a even,b odd. If a<b, the symmetric S_a straddles the left endpoint 0 of S_b and ends strictly before its right endpoint b. If a>b, S_b is strictly inside S_a. In either case the total number of horizontal ordered assignments on that row is even: internal edges in the intersection count twice, and precisely two single assignments occur at the boundary of the intersection (one at each end, as each has its exterior neighbor in the other support). Thus the horizontal form vanishes mod2 whenever at least one index is even. For i=j it vanishes by symmetry and zero diagonal (every edge counts twice).

For vertical edges (fixed v), suppose i<j. In the overlap rows u≥j, every edge connecting two such rows contributes twice if v∈S_i∩S_j and zero otherwise. The only other contribution is from the interface between rows j−1 and j, where only e_i is present in row j−1. Its count is |S_i∩S_j|. This includes the case j=m−1 (no overlap interfaces above) and is valid because S_i lies in I_{j−1}. Thus for even-even i<j the contribution is |S_i|=2(i+1), even. For a even<b odd, overlap S_a∩S_b=[0,a] has size a+1, odd; for a even>b odd the overlap is [0,b] of size b+1, even. 

Consequently in the ordering e_0,e_2,...,e_{m−2}, e_1,e_3,...,e_{m−1}, the restricted form is
  H = [[0,U],[U^T,V]],  U_{r,s}=1_{2r<2s+1}=1_{r≤s}, 0≤r,s<k,
where V is some symmetric matrix (its exact entries unnecessary). U is upper triangular with unit diagonal over F2. If H(a,b)=0 its first block gives U b=0 so b=0, and second gives U^T a=0 so a=0. Hence H nondegenerate. This proves M(R) odd for every k≥1. Combining with M(T_n)=2^k M(R) completes the proof.

## Finite exact replay (sanity only)
Independent graph construction and F2 rank elimination in JS, not proof:
```javascript
for(let k=1;k<=10;k++){
 let m=2*k,V=[];
 for(let u=0;u<m;u++){
  for(let v=-u-1;v<=u;v++)V.push([1,u,v]);
  for(let v=-u;v<=u;v++)V.push([0,u,v]);
 }
 let N=V.length,A=Array(N).fill(0n),map=new Map(V.map((z,i)=>[z.join(),i]));
 let add=(i,z)=>{let j=map.get(z.join());if(j!==undefined){A[i]|=1n<<BigInt(j);A[j]|=1n<<BigInt(i)}};
 V.forEach(([t,u,v],i)=>{
  if(t){add(i,[1,u,v+1]);add(i,[1,u+1,v])}
  else for(let w of [u-1,u])for(let x of [v-1,v])
   if(!(v===0&&u%2===1&&x===0)) add(i,[1,w,x]);
 });
 let rank=0;
 for(let c=0;c<N;c++){
  let j=rank;while(j<N&&!(A[j]>>BigInt(c)&1n))j++;
  if(j===N)continue;
  [A[rank],A[j]]=[A[j],A[rank]];
  for(let i=rank+1;i<N;i++)if(A[i]>>BigInt(c)&1n)A[i]^=A[rank];
  rank++;
 }
 console.log(4*k,N,rank)
}
```
Actual output (n, dimension, rank): (4,10,10), (8,36,36), (12,78,78), (16,136,136), (20,210,210), (24,300,300), (28,406,406), (32,528,528), (36,666,666), (40,820,820). No numerical extrapolation needed. Propp's supplied sequence starts n=4 M=6, n=8 M=6276, n=12 M=807343128, each with valuation k.

## Priority and audit
Primary exact problem printed p.285, original year 1999. Latest arXiv copy of Dunkelberg is v1 only (submission metadata checked); Remark1 explicitly says exact v2 when n≡0 mod4 not proved. Web search for "Propp Problem 30 exact matching divisibility", "Dunkelberg Propp" and OEIS A071105/A071106 found no proof of missing assertion beyond prior. A071105 is a coordinate/data source, not a proof; it mislabels Problem29 in links, original Fig14 Problem30 definitive. Modern 2021 Tri Lai problem survey has separately numbered Problem30 about matching polynomials, not this. MathNotSlop current main README fetched 786244 chars; related Propp Problem27 Aztec Gram determinants note only, not a duplicate. Complete Left to Solve API https://lefttosolve.com/api/solved 91081 rows retrieved 26 Dec 2026; title regex Propp|One and Seven|right triangle graph|Blum.*matching|matching.*divisibility produced zero entries. Not a proof no prior exists; report searches as evidence. Historical question completion with credit, not a prize claim. 
Citations:
- Propp, James (1999). Enumeration of Matchings: Problems and Progress. New Perspectives in Geometric Combinatorics, MSRI Publications 38, 255–291. arXiv:math/9904150v2.
- Dunkelberg, Aidan (2026). One and Seven-Eighths Divisibility Problems of Propp. arXiv:2609.38493v1, doi:10.48550/arXiv.2609.38493.
- Ciucu, Mihai (1997). Enumeration of perfect matchings in graphs with reflective symmetry. Journal of Combinatorial Theory, Series A 77(1), 67–97.
- Hwang, Kyung-Won; Sheikh, Naeem N.; Hartke, Stephen G. (2009). A Note on Divisibility of the Number of Matchings of a Family of Graphs. Electronic Journal of Combinatorics 16(1), N10. Context only; separate Problem31.
- OEIS Foundation, A071105 and A071106, https://oeis.org/A071105; https://oeis.org/A071106.
AI Usage: research and mathematical derivation by OpenAI Dot subagent, exact JS sanity check; source-aware proof candidate; no Lean or human certification. AI Reviewers: separate coordinating OpenAI Dot independently visually checked source figures and Dunkelberg Eq(1)/Remark1, and verified all mathematical steps; PASS. No new prize, no Git or external contact.

