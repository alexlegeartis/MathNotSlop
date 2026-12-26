# Wirsing's quotient conjecture for finite and infinite abelian groups (2004)

Alexey Kravatskiy · 26 December 2026 · Refutation, with a finite-group theorem.

## Exact source and scope (2004)

E. Wirsing, “On a problem of Kátai and Subbarao”, Ann. Univ. Sci. Budapest., Sect. Comp. 24 (2004), 69–78, p.71, https://ac.inf.elte.hu/Vol_024_2004/doi/069_24.pdf#page=3. After proving Theorem 2 for locally compact abelian G, Wirsing proposes Conj(G): a surjective homomorphism F from positive integers under multiplication to G should have quotient-sequence limit set all G. Immediately following, he observes that the finite-abelian-group case suffices to sharpen Theorem 2, and cyclic groups μ_k correspond to KS3. The displayed Conj(G) explicitly has only the surjective homomorphism condition, not relative compactness; Theorem 2 separately states relative compactness and finitely many quotient limit points. Page 69 says G any multiplicative abelian group in its notation, and Section 1/Thm DKM and Theorem 2 work with locally compact abelian groups. A discrete countable group is locally compact Hausdorff. Therefore the following refutation is precisely of the literal unrestricted Conj(G), not an implicit compact/relatively compact variant.

Prior result correction: Klurman and Mangerel, “Rigidity theorems for multiplicative functions”, Math. Ann. 372 (2018), 651–697, doi:10.1007/s00208-018-1724-6, arXiv:1707.07817, Theorem 1.6 (numbering in arXiv), explicitly establishes the Kátai–Subbarao cyclic/full-unit-circle dichotomy, including KS1 and KS3. Sun-Kai Leung, “Value distribution of multiplicative functions along linear fractional sequences”, arXiv:2608.27418 (Aug 27 2026), Theorem 1.1 extends it to linearly fractional sequences on the circle. His simultaneous recurrence for finitely many unimodular functions concerns approximation of identity, not full support of their joint finite target values. These scalar results are credited as prior, even though some later Kátai surveys still repeat original conjectures. Neither is counted as a new solution.

## Theorem A (refutation of Conj(G) as stated)
Let G=⊕_{p prime} C₂, with discrete topology. There is a surjective completely multiplicative F:N→G whose quotient-sequence limit set is exactly G minus its identity. In particular Conj(G) is false.

Proof. Regard G as the additive group of finite-support parity vectors and put F(n)=(v_p(n) mod 2)_p. Every vector is the image of the product of those primes whose coordinate is 1. Additivity of valuations proves multiplicativity in group terminology. Since consecutive positive integers n,n+1 are coprime, F(n+1)-F(n)=0 holds only if each of n and n+1 is a square. Two positive squares cannot differ by 1. So the identity is never assumed and cannot be a sequential limit in the discrete topology.

Every nonidentity vector corresponds to a squarefree integer d>1. Pell's equation x²−d y²=1 has infinitely many positive solutions with x odd and y even: take powers of the square of a fundamental positive unit, whose coordinates are 2x₀²−1 and 2x₀y₀. Then n=(x−1)/2 is a positive integer and n(n+1)=d(y/2)². Thus F(n+1)-F(n)=F(n(n+1))=F(d). These n tend to infinity. Hence precisely all nonidentity elements recur infinitely often.

The example does not have relatively compact QF(N). In fact any Hausdorff locally compact group that is the surjective image of N is countable and therefore discrete by the Baire category theorem. If relative compactness of QF(N) is added, discreteness makes it finite, and Wirsing's Theorem 1 implies F(N)=G finite. A compact group surjectively reached from N is likewise necessarily finite. The next theorem completely handles that restricted interpretation too.

## Theorem B (finite abelian groups)
Let A be any finite abelian group and F:N→A a surjective completely multiplicative function. For every a∈A the logarithmic density
 lim_{X→∞}(1/log X)∑_{n≤X, F(n+1)F(n)^{-1}=a} 1/n
exists and is strictly positive.
Consequently Conj(A) is true for every finite abelian A, including noncyclic groups. This is stronger than infinitely recurring individual character projections. For the circle-valued cyclic case, the support statement is already the 2018 theorem of Klurman–Mangerel, and not new here; the general finite-group result uses the joint distribution. Under Wirsing's Theorem 2 assumptions with f completely multiplicative into a locally compact abelian group, the finite limit set of Qf is exactly F(N) in his factorization f=χF, even if the finite subgroup is noncyclic.

## Inputs from literature
For 1-bounded multiplicative scalar functions g,h write D(g,h;X)^2=Σ_{p≤X}(1−Re(g(p)overline{h(p)}))/p. Call g pretentious if D(g,χ(n)n^{it};∞)<∞ for some Dirichlet character χ and real t. Two primary tools:
1. Charamaras et al., “On multiplicative recurrence along linear patterns”, J. London Math. Soc. (2025), DOI 10.1112/jlms.70292, https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/jlms.70292, Corollary 2.6: nonpretentious finite-valued multiplicative functions are strongly aperiodic. In particular for every fixed B, inf_{|t|≤BX, q≤B}D(g,χ(n)n^{it};X)→∞, where χ ranges over characters mod q.
2. Tao, “The logarithmically averaged Chowla and Elliott conjectures for two-point correlations”, arXiv:1509.05422v4, Theorem 1.3, https://arxiv.org/pdf/1509.05422v4: for bounded multiplicative functions g_1,g_2 and distinct proportionality classes of fixed linear forms, logarithmically averaged two-point correlation tends to zero when g_1 meets the strong aperiodicity hypothesis. Use forms n+1 and n, g_1=g, g_2=overline g, and full logarithmic interval [1,X]. Thus for every nonpretentious finite-valued g, (1/log X)Σ_{n≤X}g(n+1)overline{g(n)}/n→0.

## Proof
### 1. Pretentious character subgroup and projection
Let A^ be the character group; put H={ξ∈A^ : ξ∘F is pretentious}. Since F is finite-valued and all unitary, H is a subgroup: identity belongs, products and inverses preserve finite pretentious distance by the pointwise inequality |uv−u'v'|≤|u−u'|+|v−v'| for unit-modulus numbers off the finitely many conductor primes. Let K=H^, π:A→K be evaluation π(a)(ξ)=ξ(a). Finite abelian duality gives surjectivity (the annihilator H^⊥ has cardinality |A|/|H|). The projected function U=π∘F surjects onto K.

For every ξ∈H pick a character ψ_ξ and twist t_ξ with D(ξ∘F,ψ_ξ(n)n^{it_ξ})<∞. Necessarily t_ξ=0: raise to a positive integer power L killing ξ(A) and the finite values of ψ_ξ off the conductor. The inequality |z^L−w^L|≤L|z−w| implies Σ_p(1−cos(Lt_ξ log p))/p<∞ (ignore finite conductor primes). If Lt_ξ≠0, the intervals where |Lt_ξ| log p lies in [2πj+π/2, 2πj+3π/2] have prime harmonic mass ≫_{t,L}1/j by the prime number theorem for fixed-ratio intervals; the sum diverges. Thus the twists vanish. As both ξ(F(p)) and ψ_ξ(p) are drawn from a finite set of roots of unity, the discrepancy set {p∤cond ψ_ξ: ξ(F(p))≠ψ_ξ(p)} has convergent reciprocal-prime sum.

Take Q a common multiple of the conductors. On units mod Q, the characters ψ_ξ satisfy ψ_{ξζ}=ψ_ξψ_ζ and ψ_1=1. Indeed any defect is a nontrivial character, nontrivial on some unit residue class; its values on the primes in that class differ from 1, which cannot fit in a finite union of discrepancy sets with convergent reciprocal sum, by the prime number theorem in arithmetic progressions. Therefore the map η:(Z/QZ)^×→K defined by η(u)(ξ)=ψ_ξ(u) is well-defined and is a homomorphism. Outside a set B of primes (not dividing Q) with Σ_{p∈B}1/p<∞, U(p)=η(p).

### 2. Full support for projected ratios
For every p|Q let a_p=v_p(Q) and let η_p:(Z/p^{a_p}Z)^×→K be the local factor of η from the Chinese remainder theorem. For other primes set a_p=0 and η_p trivial. For p|Q set λ_p(n)=η_p(n/p^{v_p(n)}), and Λ(n)=∏_{p|Q}λ_p(n), both completely multiplicative. Set c_p=U(p)Λ(p)^{-1}; then c_p=1 outside B∪{p|Q}. By equality on primes,
  U(n)=Λ(n)∏_p c_p^{v_p(n)}.
Hence the ratio R_U(n)=U(n+1)U(n)^−1 is the product of local factors
  L_p(n)=λ_p(n+1)λ_p(n)^−1 c_p^{v_p(n+1)−v_p(n)}
where λ_p=1 if p∤Q.

At each p define K_p to be the subgroup generated by c_p and η_p's image. Every L_p takes values in K_p. Conversely every element c_p^{-k}η_p(u)^{-1} of K_p can be attained on a nonempty p-adic residue class: choose k≥max(1,a_p) in the needed residue modulo the order of c_p and a unit u with prescribed η_p(u); prescribe n=p^k u modulo p^{k+max(1,a_p)}. Then v_p(n)=k, n+1≡1 mod p^{a_p}, v_p(n+1)=0, so exactly the displayed local ratio holds. This includes the identity, even at p=2, by using k a multiple of the order of c_p. Since K is generated by the U(p) (complete multiplicativity and surjectivity) and every U(p)=c_pΛ(p) belongs to the subgroup generated by all K_q, the product of the K_p is all K.

Fix a desired b∈K. Write it as product of finitely many chosen elements of K_p (combine factors at the same prime, since A is abelian). Choose real P sufficiently large to include these primes, all p|Q, and ensure Σ_{p∈B,p>P}1/p<1/4. The local factors at B∩[2,P] and p|Q not used for b are prescribed to be the identity. Chinese remainder produces one residue class n≡r mod M, with M supported only on primes ≤P, on which the truncated product equals b. No tail factor alters this value unless a p∈B with p>P divides n(n+1). Such p is coprime to M; among n≤X in the fixed AP, the count for a given p is ≤2X/(Mp)+2 by CRT. Summing over p≤X+1 gives
  #{n≤X:n≡r mod M, some p∈B,p>P divides n(n+1)}
    ≤ (2X/M)Σ_{p∈B,p>P}1/p + 2π(X+1).
The last term is o(X) by PNT. Thus R_U(n)=b has lower natural density at least (1−2Σ_{p∈B,p>P}1/p)/M>0.

In fact the natural density exists: for any finite truncation over primes ≤P and all p|Q, each local function depends on the p-adic valuation and the unit part modulo a fixed power of p. Cutting valuations at level s excludes a set of upper density ≤Σ_{p used}2/p^s, and outside it the truncation is periodic. Let s→∞ to get each truncation's exact natural distribution. The full ratio differs from the truncation only on tail divisibility, whose unconditional upper density is ≤2Σ_{p∈B,p>P}1/p by the same estimate with M=1. This bound tends to zero, proving existence and positivity of the full natural density. Partial summation gives the identical logarithmic density.

### 3. Lift full support to A
Write R_F(n)=F(n+1)F(n)^−1. For ξ∉H, ξ∘F is a nonpretentious finite-valued scalar multiplicative function, so by inputs 1–2 its ratio average tends to zero. Character orthogonality on A gives exactly
  1_{R_F(n)=a} = (1/|A|)Σ_{ξ∈A^} ξ(R_F(n)a^{-1}).
Taking logarithmic averages, the contributions outside H tend to zero. For the remaining terms, Fourier inversion on K=H^ gives
  (1/|A|)Σ_{ξ∈H} ξ(R_F(n)a^{-1})
    = (|H|/|A|)·1_{R_U(n)=π(a)}.
The logarithmic density of the right-hand side exists and is positive by Step 2. This proves the theorem, including the trivial H or A case (then the identities remain valid).



### Consequence for the compact/relatively compact version
For Wirsing's Theorem 2, F has finite image A by the theorem and complete multiplicativity. Apply Theorem B to this finite image; QF's limit set is all A. Since Qχ(n)=χ(1+1/n)→1 by continuity of χ on positive reals, Qf's limit set is A as well. This is exactly the finite-subgroup strengthening he proposes. If an infinite compact group is only densely hit, rather than surjectively hit, that is a different question; its unrestricted full-support analogue is false already for n↦n^{it} on the circle. For a metrizable profinite abelian group densely hit by a completely multiplicative F, Theorem B applied to every finite quotient implies every open cylinder of the quotient sequence has positive logarithmic density and all elements are sequential limit points; no assertion for general connected compact dense-image variants.

## Related work and scope
The circle-valued KS1/KS3 are prior (Klurman–Mangerel, 2018, Theorem 1.6; Leung, 2026, Theorem 1.1, extends the scalar dichotomy). Our original question is Wirsing's 2004 Conj(G). The finite-group proof includes noncyclic groups and all joint ratio values, not just identity recurrence. The unrestricted statement fails by the discrete squareclass example, while the finite-group/relatively compact interpretation is true. No new claim for KS1 or KS3, and no assertion for dense-image versions in arbitrary compact groups.

## AI Usage
OpenAI Dot developed the finite-group character-projection and local-support proof and the discrete squareclass/Pell counterexample.

## AI Reviewers
Independent mathematical review by the root agent of OpenAI Dot checked exact wording, earlier scalar result, squareclass and Pell argument, two-point inputs, projection, CRT and density estimates. No human peer review or formal verification is asserted.

Part of [SLOP](https://mathnotslop.github.io/overview/).
