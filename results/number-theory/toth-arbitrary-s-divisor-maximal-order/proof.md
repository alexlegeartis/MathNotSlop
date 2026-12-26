# Tóth 2002: exact maximal order of S-divisor sums for arbitrary S
Alexey Kravatskiy · 26 December 2026. Research led by OpenAI Dot. Independent AI mathematical review passed. No human peer review or Lean certification is claimed.
Primary László Tóth, On a class of arithmetic convolutions involving arbitrary sets of integers, Mathematica Pannonica 13(2) (2002), 249–263, printed p.262 after Thm 5.2, https://emis.de/ft/46403#page=14. The author asks what the maximal order of σ_S(n) is for arbitrary S; his theorem 5.1 determines it only for multiplicative S. ArXiv version math/0610581 (2006), p.11, same question. σ_S(n)=sum of d|n with gcd(d,n/d)∈S.

## Formula
Put G(n)=∏_{p|n}(1+1/p), F_S(n)=σ_S(n)/(n G(n)). For finite T⊂N set P(T)={p:p|d for some d∈T}, b_p=max_{d∈T}v_p(d), and for each p∈P(T) choose integer a_p∈{0,2,3,…,2b_p+1}. Local weights W_p(a,t) are 1 for a=t=0; 0 for 2t>a; for a≥1 and 2t<a, [p^{-t}+p^{-(a-t)}]/(1+p^{-1}); for a≥1 and 2t=a, p^{-t}/(1+p^{-1}). (Thus a=1,t=0 also equals 1, although a=1 is redundant.)
Define the finite rational optimization
C(T)=max_{a_p} ∑_{d∈T}∏_{p∈P(T)} W_p(a_p,v_p(d)).
Empty set C=0, no primes means empty product 1.
For arbitrary S define C(S)=lim_{M→∞}C(S∩[1,M]); this monotone limit exists and lies in [0,ζ(2)].
Then exactly
limsup_{n→∞} σ_S(n)/(n log log n)=e^γ C(S)/ζ(2).
This is an exact arbitrary-set maximal constant via finite rational optimizations solely in the listed finite subsets, not an asymptotic over n. For finite S the computation is finite and exact. If ∑_{d∈S}1/d converges then its partial tail also bounds the error C(S)−C(S∩[1,M]). Every nonempty S has positive constant, so maximal scale n log log n occurs in all nonempty cases, independent of multiplicativity. No claim of a uniform finite termination for infinite arbitrary membership data.

## Proof
Factor n=m r with m squarefull (all positive prime exponents≥2), possibly m=1, and r squarefree coprime to m. For each divisor of n, gcd(d,n/d) has no prime from r. Accordingly σ_S(n)/n = σ_S(m)/m · G(r) by summing the unrestricted local choices for each prime of r. Hence F_S(n)=F_S(m). Also F_S(n)≤σ(n)/(n G(n))≤∏_{p|n}(1−p^{-2})^{-1}≤ζ(2). Define C*=sup_{m squarefull incl1}F_S(m).

For the upper asymptotic bound, take z=log n and split the prime factors at z. Large primes contribute log product ≤∑_{p|n,p>z}1/p ≤(log n)/(z log z)=1/loglog n. The small-prime product is at most ∏_{p≤z}(1+1/p)∼(e^γ/ζ(2))log z by Mertens. Therefore limsup G(n)/loglog n≤e^γ/ζ(2). For lower bound fix m and set n_x=m∏_{p≤x,p∤m}p. For x at least the maximum prime factor of m, G(n_x)=∏_{p≤x}(1+1/p) and F_S(n_x)=F_S(m). By θ(x)∼x, log n_x=x(1+o(1)) and loglog n_x∼log x (m fixed). Therefore lim σ_S(n_x)/(n_x loglog n_x)=(e^γ/ζ(2))F_S(m), and taking supremum proves exact equality with C*.

To eliminate the supremum over integers, first suppose S=T finite. Writing a=v_p(n), j=v_p(n/d), the factor contributed to σ_S(n)/n is p^{-j}; exponent of gcd is t=min(j,a−j). Summing those j with same t and dividing by 1+1/p for a≥1 gives precisely W_p(a,t), with the separate absent-prime rule. Thus F_T(n)=∑_{d∈T}∏_p W_p(a_p,v_p(d)), only finitely many nontrivial factors. For p outside P(T), every relevant t=0 and W≤1, so dropping p cannot decrease the objective. For p∈P(T) and a>2b_p+1, on every relevant t≤b_p both a and 2b_p+1 are strictly greater than 2t, and the weight decreases with a. Truncate a to 2b_p+1 to improve all terms. Exponent a=1 equals a=0 for all t. This establishes exactly the finite rational maximum C(T)=sup_m F_T(m). For arbitrary S, the increasing limit of finite-table maxima is ≤C*. Conversely for any fixed m only gcds dividing m can occur, so F_S(m)=F_{S∩[1,M]}(m) if M≥m. Then C*≤lim C(S∩[1,M]), proving equality.
For every p and t≥0, W_p(a,t)≤p^{-t}: it is zero if unavailable, singleton at a=2t with smaller weight, and largest at a=2t+1 when t≥1; for t=0, a=0 gives equality (a=1 also). Therefore each product for d is ≤1/d; equality can be obtained for the singleton d by n=∏_{p|d}p^{2v_p(d)+1}. This proves C({d})=1/d, monotonicity lower bound, C(S)≤Σ_{d∈S}1/d, and tail approximation bound since F_S(m)−F_{S∩[1,M]}(m)≤∑_{d∈S,d>M}1/d for all m.
 
## Illustrative exact constants beyond multiplicative S
1. For a singleton {d}, limsup is e^γ/[ζ(2)d] by above. For S=dN, for each p|d and b=v_p(d), admissible j lie between b and a−b, so local factor in F is bounded by p^{-b}/(1−p^{-2}). For other p the factor is bounded by (1−p^{-2})^{-1}. Thus C≤ζ(2)/d. For any cutoff y covering all primes of d, take n with all primes≤y raised to a common exponent tending to infinity. Each permitted local sum tends to p^{-b}/(1−p^{-2}) with b=0 outside d, giving C≥(1/d)∏_{p≤y}(1−p^{-2})^{-1}. Then y→∞ establishes C=ζ(2)/d, giving maximal constant e^γ/d.
2. If S cofinite, let finite excluded set E. For fixed cutoff y containing all prime factors in E, take n=∏_{p≤y}p^a and a→∞. All-divisor normalized F_N tends to ∏_{p≤y}(1−p^{-2})^{-1}; the excluded exact gcd d contributes ∏_{p≤y} [p^{-v_p(d)}/(1+p^{-1})]=(1/d)∏_{p≤y}(1+p^{-1})^{-1}. Their finite sum tends to zero as y→∞, hence C(S)=ζ(2). In particular all finite holes (even excluding 1) do not reduce the Grönwall constant. This is genuinely nonmultiplicative behavior.
3. For multiplicative S containing 1, the local maximization factorizes and reproduces Tóth's 2002 theorem 5.1; no new count for that known special case.

## Related work and scope
Tóth's multiplicative case is credited. No exact prior resolution of the arbitrary-set question was found in the literature and contemporary archives searched. We do not claim a uniform finite algorithm for arbitrary infinite sets, a solution to the separate Möbius questions, or prize eligibility.

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale. [Overview](https://mathnotslop.github.io/overview/).
