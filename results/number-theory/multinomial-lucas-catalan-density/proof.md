# Almost-all integrality of multinomial Lucas–Catalan numbers

Original question: Joaquim Cera Da Conceição, *Multinomial Catalan Numbers and Lucas Analogues*, Journal of Integer Sequences 26 (2023), Article 23.9.7 (published 29 December 2023), Conjecture 28, p. 25. Primary https://cs.uwaterloo.ca/journals/JIS/VOL26/Cera/cera4.pdf and https://arxiv.org/abs/2410.04857 (2024). The conjecture asks whether C_{U,l}(n) is integral for almost all n, for every fixed positive integer l and every Δ-regular Lucas sequence U. Section 4 p. 12 defines U(0)=0, U(1)=1, U(n+2)=P U(n+1)−Q U(n) with integer P,Q, Q≠0; Δ=P²−4Q≠0, gcd(P,Q)=1, U(n)≠0 for all n≥1. Define n!_U=∏_{i=1}^nU(i), and
C_{U,l}(n)=((l+1)n)!_U / ((n!_U)^{l+1} U(n+1)^l).
The original proves eventual integrality for certain pairs, infinite exceptions for others, and explicitly leaves almost-all integrality for general l open. We resolve all l and U, more strongly with a power-saving exceptional count.

**Theorem.** For every Δ-regular Lucas sequence U and fixed positive integer l, there exists η=η(U,l)>0 such that
#{1≤n≤x : C_{U,l}(n)∉Z}=O_{U,l}(x^{1−η}).
In particular Conjecture 28 holds.

**Proof.**
We use Proposition 13 of the source p. 12–13. Each prime p not dividing Q has a rank of appearance ρ=ρ_U(p)≥2, with p|U(m) iff ρ|m. There are constants A=v_p(U(ρ))≥1 and δ≥0 such that
v_p(U(ρt))= A + v_p(t) + δ 1_{p|t}
for every t≥1; δ=0 except possibly p=2 with P odd, in which case δ=v_2((P²−3Q)/2). All primes dividing Q divide no term of positive index. The displayed δ is nonnegative because when relevant P,Q are odd and P²−3Q is a nonzero even integer (regularity excludes zero).

For r≥1 put
F_r(n)= floor((l+1)n/r)−(l+1)floor(n/r)=floor((l+1){n/r})≥0.
Then summing valuations over the factorials gives
v_p(((l+1)n)!_U/(n!_U)^{l+1})=A F_ρ(n)+∑_{j≥1}F_{ρp^j}(n)+δ F_{ρp}(n).  (1)
Only finitely many summands are nonzero. This also immediately verifies integrality of central Lucas multinomial coefficients.

If ρ∤n+1, the denominator U(n+1)^l contributes no p-factor, so (1) is nonnegative. Otherwise write n+1=ρ t and j0=v_p(t). For every 0≤j≤j0, the modulus r=ρp^j divides n+1. If ρ>l (equivalently ρ≥l+1), then r≥l+1 and
F_r(n)=floor((l+1)(r−1)/r)=l.
Consequently (1) is at least l(A+j0+δ 1_{j0≥1})=l v_p(U(n+1)), so p is never a denominator obstruction. This reproduces the source Theorem 19 directly.
The only potentially bad primes lie in the finite set S={p∤Q:ρ_U(p)≤l}, among prime divisors of the fixed nonzero integer ∏_{r=1}^l U(r). Empty S gives integrality everywhere.

Fix p∈S. Denote the fixed rank by ρ, and let q=floor(n/ρ). If the (j−1)-th base-p digit of q is at least ceil(p/2), then
{n/(ρp^j)}=(q mod p^j + {n/ρ})/p^j ≥ ceil(p/2)/p ≥1/2.
Hence F_{ρp^j}(n)≥1 (l≥1). For M≥1 let H_M(q) count such high digits among its M least significant base-p digits. By (1),
v_p(((l+1)n)!_U/(n!_U)^{l+1}) ≥ H_M(q).  (2)

For a uniformly selected integer q modulo p^M, these digits are mutually independent and uniform. Thus H_M has Bin(M, θ) law with θ=floor(p/2)/p ≥1/3. In particular
Pr(H_M≤M/6) ≤ e^{M/6} E[e^{-H_M}] ≤ [e^{1/6}(1-(1-e^{-1})/3)]^M = h^M, where 0<h<1.
The q=floor(n/ρ) residue class distribution for n=1,...,floor(x) differs in total variation from uniform by at most ρ p^M/floor(x), since each complete block of ρ p^M consecutive n gives exactly ρ of each residue. Therefore
#{n≤x : H_M(floor(n/ρ))≤M/6} ≤ x h^M + ρ p^M. (3)

For large x take M=floor(log_p(x)/2), J=floor(log_p(x)/(32l)), with J≥1. Outside ρp^J|n+1 (at most x/(ρp^J)+1=O(x^{1-1/(32l)}) integers), we have v_p(U(n+1))≤A+δ+J, including the case ρ∤n+1. For all sufficiently large x depending on U,l,p,
l(A+δ+J)≤M/6
because lJ≤log_p(x)/32 and M/6=log_p(x)/12+O(1). Thus (2) ensures p-integrality outside the two exceptional events counted above. By (3) and p^M≤sqrt(x), the total number of p-exceptions is
O_{U,l,p}(x^{1−1/(32l)} + x^{1+log(h)/(2log p)} + x^{1/2}).
This is O(x^{1−η_p}) with η_p=min(1/(32l),−log(h)/(2log p),1/2)>0. Since S is finite, sum over it and take minimum η_p. Rationality and nonzero U terms imply a rational whose every prime valuation is nonnegative is integral. ∎

Notes: The original source Theorem 19 already bounds bad primes by rank≤l; we give a direct short proof from Proposition 13 to clarify the mechanism and cover all primes including discriminant and 2. No primitive-divisor theorem, computation, or unproved statement needed. This is separate from finite-exception classifications and Ballot's Lucasnomial Fuss-Catalan generalizations (different denominator/exponent). No claim that all terms are integral. No prize.

Priority: searches for the exact question across the current SLOP catalogue, Left to Solve's full public checked-proof feed, aiXiv's corpus API, and indexed arXiv, Zenodo, Hexagon, and ProbXiv records found no earlier solution. Direct Zenodo API access was unavailable. The mathematical argument is independent of the priority search.
