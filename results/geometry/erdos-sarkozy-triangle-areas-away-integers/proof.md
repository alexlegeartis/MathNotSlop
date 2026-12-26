# Triangle areas uniformly separated from the integers (1993)

Exact P. Erdős and A. Sárközy, Some solved and unsolved problems in combinatorial number theory, II, Colloquium Mathematicum 65 (1993), 201–211, DOI 10.4064/cm-65-2-201-211, p203 Problem 1 https://matwbn.icm.edu.pl/ksiazki/cm/cm65/cm6525.pdf#page=3 (secondary direct PDF publisher and Polish archive https://bibliotekanauki.pl/articles/967357.pdf#page=3). Source asks for an infinite sequence of plane points with all triangle areas at distance >ε from the closest integer for some ε>0; moreover for fixed ε>0, N→∞, estimate maximal t(ε,N) such points in a radius-N circle. We fully answer the first existential clause, actually for every 0<ε<1/2, and give superlogarithmic lower and polynomial upper bounds for the second. The sharp finite growth is not settled; do not claim exact asymptotics. The exact existential clause is solved; the sharp finite asymptotic is not claimed.
 
## Theorem
For all fixed 0<ε<1/2, infinitely many points can satisfy the strict triangle area condition. Moreover there is γ_ε>1 such that, for large N,
 t(ε,N) ≫_ε (log N/loglog N)^γ_ε
and t(ε,N) ≪_ε N^{12/7+o(1)} by the 2025 Cohen–Pohoata–Zakharov Heilbronn bound. For ε<2/7 one may use γ_ε=log7/log4=1.403677.... General choose prime p≡3 mod4 with (p−3)/(2p)>ε, and γ_p=log p/log((p+1)/2). For ε≥1/2 no triple is possible since distance to nearest integer ≤1/2 (strict inequality). The upper bound follows from the credited incidence result.
 
## Elementary infinite construction (also logarithmic finite lower)
Let B≥4 be an even integer chosen so 1/(B−1)<1/2−ε. For j=1,2,..., put P_j=(B^j,Σ_{r=1}^{j−1}B^(−r)). For i<j,
 det(P_i,P_j)=Σ_{r<j}B^(i−r)−Σ_{r<i}B^(j−r).
All terms with r<i in both sums are even integers. The r=i term in the first sum is 1, remaining sum e_{ij}=Σ_{i<r<j}B^(i−r) lies in [0,1/(B−1)). Thus det(P_i,P_j)≡1+e_{ij} (mod 2). For i<j<k, twice the signed area is det(P_i,P_j)+det(P_j,P_k)−det(P_i,P_k) ≡1+e_{ij}+e_{jk}−e_{ik} (mod2). This error lies in (−1/(B−1),2/(B−1)), so signed area modulo 1 lies within 1/(B−1) of 1/2. Absolute value of signed area has same distance to nearest integer, so all triangles satisfy strictly >ε. Coordinates give ||P_j||≤B^j+1, hence t≥floor(log_B(N−1)).

## Superlogarithmic lower: finite-field construction and reverse base
Fix prime p≡3 mod4 with p≥7 and τ=(p−3)/(2p)>ε. Infinitely many such primes exist by elementary Euclidean proof (if finite, prime divisors of 4·product−1 include a new 3 mod4 prime). Let m be an odd positive integer and q=p^m. Index q points by u∈F_q. Put λ=(p−1)/2 and
 A_{uv}=λ (u−v)^((q−1)/2) in F_q, considered as a matrix over F_p. Euler criterion in finite fields gives offdiag in {±λ}⊂F_p, diagonal0. Since q≡3 mod4, A is alternating. For distinct u,v,w, A_uv+A_vw+A_wu is one of ±λ,±3λ modulo p; the distances of their divided-by-p integer representatives to nearest integer are all at least τ (3λ≡(p−3)/2 modp).
Rank bound: expand (u−v)^((q−1)/2) via binomial theorem in F_q. The base-p digits of exponent are all λ, so Lucas's theorem gives exactly (λ+1)^m=((p+1)/2)^m nonzero binomial coefficients. Each term is an outer product of powers of u and v, yielding rank over F_q ≤((p+1)/2)^m. Rank over F_p is the same since entries belong to F_p and ranks are characterized by nonzero minors. Standard alternating-form canonical basis (quotient by radical, symplectic basis) represents A as A_uv = a(u)·b(v)−a(v)·b(u) over F_p for a(u),b(u)∈F_p^d, with 2d=rank A≤((p+1)/2)^m. All vectors for distinct u distinct as A_uv≠0. Lift their coordinates to integers 0,...,p−1.
Choose integer base B divisible by p and large enough that (p−1)^2 d/[p(B−1)] < (τ−ε)/3. For each u, define
 x(u)=Σ_{l=1}^d a_l(u) B^(l−1),
 y(u)=(2/p)Σ_{l=1}^d b_l(u) B^(−(l−1)).
Choose B>p as well, so each encoding is injective on its own digit vector (for reverse fractions, first differing digit dominates trailing digits). Therefore distinct vector pairs produce distinct plane points. Alternatively the triple area property alone implies distinct for q≥3.
Then half det(P_u,P_v)=p^(-1)Σ_{l,k}(a_l(u)b_k(v)−a_l(v)b_k(u)) B^(l−k).
Terms l>k integer since p|B; terms l=k give A_uv/p modulo1; terms l<k have absolute sum ≤(p−1)^2 d/[p(B−1)] since each difference bounded by (p−1)^2 and Σ_{h≥1}(d−h)_+ B^-h ≤ d/(B−1). Thus half determinant mod1 differs from A_uv/p by error of magnitude <(τ−ε)/3. Summing three pair halves around any triangle yields distance to integer >ε by triangle inequality. Again unoriented area has same distance.
Choose B=O_{p,ε}(d+1), multiple p and above strict threshold. x(u)≤(p−1)Σ_{j=0}^{d−1}B^j<B^d, y(u)≤2, so all q points fit within radius B^d+2. With s=((p+1)/2)>1, 2d≤s^m, we have log radius≤C_{p,ε} m s^m. For arbitrary sufficiently large N choose largest odd m with C m s^m≤log N (C uniform, d may be smaller). Then log N<C(m+2)s^{m+2}, and m+2≪_{p,ε}loglog N. Consequently s^m≫_{p,ε}log N/loglog N, and q=p^m=(s^m)^(log p/log s) gives the claimed lower. No dependence on an exact rank computation. 
Upper: any admissible set has every ordinary area>ε. Scale containing square of side 2N to unit square; min normalized area>ε/(4N²). Cohen–Pohoata–Zakharov, Lower bounds for incidences, Invent. Math. 240 (2025), 1045–1118, DOI 10.1007/s00222-025-01331-2, arXiv:2409.07658, gives Δ(t)≤t^(−7/6+o(1)), implying t≤N^(12/7+o(1)) for fixed ε. Elementary grid bound O(N²/ε) also immediate: partition into squares of side√ε, no square contains three because max area≤ε/2.
 

## Related results and verification
The original question concerns triangle areas modulo integers, not pairwise distances or the ordinary minimum triangle area. The finite-field construction uses classical quadratic characters, Lucas's theorem, and the canonical form of alternating bilinear forms. Searches of the subsequent literature and proof catalogues did not locate an earlier exact answer to the existence question. Research led by OpenAI Dot and independently reviewed by an AI mathematical reviewer. No human or Lean verification is claimed.

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale.
