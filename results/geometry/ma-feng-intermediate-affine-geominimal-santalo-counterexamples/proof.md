# Ma (2014) and Ma–Feng (2015): all intermediate affine, geominimal and generalized Santaló inequalities fail

Root mathematical and source review PASS on December 26, 2026. Research led by OpenAI Dot. Three explicit conjectures, one common mechanism, no claim of absolute priority.

## Exact original questions

- Tongyi Ma, *The ith p-geominimal surface area*, Journal of Inequalities and Applications 2014, article 356, September24 2014, DOI10.1186/1029-242X-2014-356. Official open-access primary https://link.springer.com/article/10.1186/1029-242X-2014-356 , last two Conjectures4.13 and4.14, Eqs(4.3),(4.4). For every centroid-zero convex body K∈K_c^n, i∈{0,…,n−1}, p≥1, conjecture
    (G) G_{p,i}(K)^{n-i} ≤ n^{n-i} ω_n^p W_i(K)^{n-p-i},
    (S) W_i(K) \widetilde W_i(K^*) ≤ ω_n².
  In both, equality conjectured for i=0 exactly ellipsoids, for all i>0 exactly balls (naturally centered). The author explicitly identifies i=0 as classical Lutwak and Blaschke–Santaló cases.
- Tongyi Ma and Yibin Feng, *The ith p-affine surface area*, Journal of Inequalities and Applications 2015, article187, June11 2015, DOI10.1186/s13660-015-0703-7. Official source p25 Conjecture5.8, Eq(5.9): https://journalofinequalitiesandapplications.springeropen.com/counter/pdf/10.1186/s13660-015-0703-7#page=25 . For K∈F_{i,o}^n (origin-interior, positive continuous ith curvature function), i∈{0,…,n−1}, p≥1, conjecture
    (A) Ω_p^{(i)}(K)^{n+p-i} ≤ n^{n+p-i} ω_n^{2p} W_i(K)^{n-p-i},
  the same equality claims. They identify i0 as Lutwak; their quoted Theorem1.1 actually assumes centroid zero, unlike literal Conj5.8. Our principal counterexamples are centrally symmetric, so the inconsistency does not affect the substantive i>0 refutations.

**Results:** For every n≥2 and every 1≤i≤n−1, the inequality (S) is false even on smooth strictly convex origin-symmetric bodies arbitrarily close to the ball. For every p≥1, (A) and (G) are likewise false in all of these indices, except i=n−1,p=1: at that endpoint both inequalities are identities for every body in the relevant class, falsifying claimed equality rigidity. In fact for each fixed n a single sufficiently small centered degree-two support perturbation of a ball violates all these nonexceptional inequalities for **all** p≥1 simultaneously. The i0 centered statements are classical, and literal 2015 i0,p>1 without centering fails for any translated unit ball still containing 0; i0,p1 is translation-invariant classical affine isoperimetry. No claim of actual optimal constants.

## Priority

Actual main README e074dbd3d3f3a5ca088575cbf315517dc8115286 (857781 chars) and committed aggregate exact authors/title/DOIs, including 2014 companion queries, found no matching earlier in-project note/attempt. Fresh full official LTS 93,617 and VibeMathed 1,546 rows had no exact match. Targeted 2026, named Conjs4.13,4.14,5.8, titles, DOI, generalized Santaló product, aiXiv, Zenodo, EulerSolve, ProbXiv, TrueTuring/Omega mdbook and Hexagon searches found both primary papers, later unrelated pure-dual Santaló inequalities, no exact refutation of all positive indices. The elementary last index reciprocal/mean-width comparison is classical in substance; credit Cauchy/Jensen. Do not claim firstness for individual endpoint.

## Definitions and source consistency

Write m=n−i, N=n−1, k=m−1. B is unit ball, κ=ω_n=|B|, σ is spherical probability (unnormalized area element dS=nκ dσ). For smooth positively curved K with support h, set H_h=∇²_S h+h I on tangent spaces. Use the explicit standard mixed-area definition in Ma–Feng 2015 §2.2 p5, immediately preceding Eq(2.3):
    S_i(K)=S(K[n−i−1],B[i]),
    W_i(K)=V(K[n−i],B[i])=(1/n)∫ h dS_i.
The mixed-area density is
    F_h=dS_i(K)/dS=e_k(H_h)/binom(N,k),
where e_k is elementary symmetric polynomial, e_0=1. Indeed compare the coefficient of t^i in det(H_h+tI) with the mixed-area expansion of K+tB. Thus
    W_i(K)=κ E[h F_h],
    \widetilde W_i(K*)=κ E[h^(−m)].
Here ρ(K*,u)=1/h_K(u); dual quermass definition gives latter identity.

Note that the printed source's Eq(2.4) on p5 incorrectly asserts dS_i/dS(K)=h^(−i), inconsistent with its own standard mixed-area definition (e.g. S_{n−1}=spherical area). It is not used. We adhere to the explicit mixed-area and quermass definitions, obtain the density by classical determinant polarization, and independently verify the relevant integral formula rather than depending on that incorrect identity. Source 2015 Eq(2.6),(2.7), Theorem1.4 Eq(1.8) and Prop5.7 explicitly give f_{p,i}=h^(1−p)f_i and Ω formula. For Q a star body with continuous positive radial ρ, its extended W_{p,i}(K,Q*) is (1/n)∫ρ^(−p)h^(1−p)F_h dS. Indeed for convex Q this follows from ρ^{-1}=h_{Q*} and the Firey first variation. For general star Q this is the literal source extension. The infimal definition of Ω (2015 Eq1.7) and Hölder establish directly
    Ω_p^{(i)}(K)=nκ E[(h^(1−p)F_h)^a],   a=m/(m+p).
In detail let F=h^(1−p)F_h>0. Hölder gives
    (∫F^a dS)^(1/a) ≤ (∫ Fρ^(−p) dS)(∫ρ^m dS)^(p/m),
equality at ρ∝F^(1/(m+p)), which is a valid continuous positive radial function. The source definition exactly matches the factors n and κ after replacing unnormalized dS by nκ dσ.

The comparison
    Ω_p^{(i)}(K)^(m+p) ≤ (nκ)^p G_{p,i}(K)^m
is source Ma 2014 Theorem1.5 Eq(1.8) and Ma–Feng 2015 Remark3.13 Eq(3.8), and also immediate by restriction of the infimum from star Q to polars of convex Q. It reduces violation of (G) to violation of (A).

## Main calculation

For n≥3 choose any nonzero degree-two spherical harmonic f, for example f(u)=u_1²−u_2²; it is even, E f=0, Δ_S f=−λ f, λ=2n. Set h=1+ε f. For sufficiently small ε, h>0 and H_h=I+ε Q>0 with Q=∇²_S f+fI, so it is the support function of an origin-symmetric smooth positively curved body K_ε. Let d=N−λ=−(n+1), s=k d/N, v=E f²>0. Trace Q=d f and expanding the normalized e_k gives
    F_h = 1+ε s f+ε² B_f+O(ε³),
    B_f=k(k−1)/(2N(N−1))[(tr Q)²−tr(Q²)].
For k=0,1 take B_f=0. The coefficient formula follows by diagonalizing Q and expanding the sum of products of k of the N diagonal entries. The spherical Bochner identity (Ric=(N−1)g) gives
    E||∇² f||²=(λ²−(N−1)λ)v.
Consequently
    E tr(Q²)=[λ²−(N+1)λ+N]v,
    E[(tr Q)²−tr(Q²)]=(N−1)(N−λ)v=(N−1)d v,
    E B_f=(k−1)s v/2
(the latter also holds for k=0 or1).
It follows that
    W_i(K_ε)/κ=1+ ε² m s v/2+O(ε³).
All Taylor expansions are uniform in u because h and H_h range in a small compact positive neighborhood, for each fixed n,i,p.

For (S), dual quermass expansion is
    \widetilde W_i(K_ε*)/κ=1+ ε² m(m+1)v/2+O(ε³).
Therefore
    W_i \widetilde W_i(K_ε*)/κ² = 1+ ε² m(m+1+s)v/2+O(ε³)
       = 1+ ε² m i v/(n−1)+O(ε³).
Here m+1+s=m+1−(m−1)(n+1)/(n−1)=2i/(n−1). This is strictly larger than one for each i>0.

For (A), put
    R_p(K)=Ω_p^{(i)}(K)^(m+p)/(n^(m+p)κ^(2p)W_i(K)^(m−p)).
In normalized quantities log R_p=(m+p)log E[(h^(1−p)F_h)^a]−(m−p)log(W_i/κ).
Expand the first expectation to order two. Its ε-linear term vanishes by E f=0. The ε² coefficient divided by v is
    a[(k−1)s/2 +(1−p)s +p(p−1)/2] + a(a−1)(s+1−p)²/2.
Multiplying by m+p, using (m+p)a=m and subtracting the W contribution (m−p)m s/2, gives
    log R_p(K_ε) = (mp/2) ε² v t(1−t/(m+p))+O(ε³),
    t=p−1−s=p−1+(m−1)(n+1)/(n−1).
For 1≤m≤n−1, p≥1, t≥0, zero only for p=m=1. Also
    m+p−t=m+1+s=2i/(n−1)>0.
Thus every nonexceptional i>0,p≥1 violates (A) strictly for sufficiently small nonzero ε. This includes p=1 for all 1≤i≤n−2. Source inequality comparing Ω and G proves (G) fails at the very same examples.

### One perturbation works for all p simultaneously

The preceding expansions alone choose ε depending on p. For fixed n,i with m≥2 choose ε sufficiently small just for p=1. The source Prop4.9 already shows R_p^(1/p) nondecreasing. To avoid any dependency on the printed source errors, here is an independent short verification. Write D=h F_h, E D=W_i/κ, Z=h^(m+1)F_h, dν=D dσ/E D and β=p/(m+p). Then
    (h^(1−p)F_h)^{m/(m+p)} = D Z^(−β)
and exactly
    R_p(K)^(1/p)=(E D)^2 (E_ν Z^(−β))^(1/β).
This is a fixed positive multiple of a power mean of Z^(−1) under a probability measure. Since β increases with p, the expression is nondecreasing. Thus R_p>1 for all p≥1 on that one K. For a fixed n there are only finitely many i, so choose a common sufficiently small ε for all 1≤i≤n−2, and also (S) all i. The last index works on any nonconstant h by direct inequalities below.

For completeness degree ℓ instead of 2 yields same formula with s=(m−1)(N−ℓ(ℓ+n−2))/N. Large even ℓ makes log ratio negative for any fixed m≥2,p, so the ball is a saddle in positive intermediate indices; a universal reversed inequality is not established (indeed fails for m≥2). This optional observation is not necessary to resolve any source conjecture.

## Endpoint and lower index

For i=n−1, m=1, F_h=1 on every body (since the mixed area measure uses no copies of K), W_i=κ E h. Thus (S) is globally reversed by Cauchy:
    W_{n−1}(K)\widetilde W_{n−1}(K*)/κ²=E h E(1/h)≥1,
strict unless h constant. For p>1 put a_p=(p−1)/(p+1)>0; the affine ratio is
    R_p(K)=(E h^(−a_p))^(p+1)(E h)^(p−1)≥1
by strict Jensen; equality iff h constant. At p=1, Ω=nκ exactly, R_1=1 for all. Under source Ma 2014 Eq(1.6) (m=p=1) and the standard W_{1,n−1}(K,Q)=κ E h_Q,
    κ G_{1,n−1}(K)=inf_{Q∈K_o^n} [nκ E h_Q · κ E(1/h_Q)] = nκ²,
because Cauchy gives ≥ and Q=B attains. Therefore endpoint G_{1,n−1}=nκ, again all bodies, defeating equality rigidity. This handles n=2 without using Bochner denominators.

For i=0 the centered classes in 2014, and the natural centered reading in 2015, are exactly the classical Lutwak p-geominimal/affine and Blaschke–Santaló inequalities, equality centered ellipsoids. Literal 2015 Conj5.8 asks F_{0,o}^n, unlike its own Theorem1.1 K_c^n. Let K=B+a with 0<|a|<1. Then W_0=κ, h=1+a·u, F_h=det H_h=1. If p>1, exponent (1−p)n/(n+p)<0 and Jensen applied to h of mean one gives Ω/(nκ)>1, strictly refuting the uncentered literal i0 clause. At p=1 affine surface area is translation invariant and the standard inequality holds for all K, equality all ellipsoids containing the origin (not necessarily centered). Our main theorem for i>0 does not exploit that wording issue at all.

## Scope

All three explicitly posed yes/no conjectures fully negated for the intermediate indices, with complete parameter classification and endpoint equality exception. The two 2014 conjectures use centroid-zero bodies, the 2015 one asks origin interior and positive continuous curvature. Examples are smooth and origin-symmetric, so satisfy both. No claim of sharp replacement constants. Ma's separate conjecture about the exact equality class E_i (2015 §3.5) is not counted here; the conjectured exact ellipsoid class has additional issues not needed for this work.

Final expanded official LTS screen: 93,617 solved rows and VibeMathed 1,546 rows, no relevant exact match of either paper, DOI, conjecture or generalized Santaló product. One regex hit in Vibe was an unrelated Patterson cubic Gauss sum Conjecture 4.13. Source gate passed.
