# Arbitrary compact Steiner processes converge in shape (Bianchi–Burchard–Gronchi–Volčič, 2012)

**Original problem:** [Open Problem 6.2](https://flore.unifi.it/retrieve/e398c378-d220-179a-e053-3705fe0a4cff/shape-revision-A.pdf#page=11), Bianchi, Burchard, Gronchi, Volčič, Indiana Univ. Math. J. 61 (2012), 1695–1710. They ask whether arbitrary iterated Steiner symmetrizations converge in shape, with the common correcting isometries working for every compact seed.

**Prior:** [Ulivelli 2026](https://arxiv.org/abs/2611.21167), Theorem 1.1, proves the convex-body case with square-summable rotation increments; Lemmas 2.3 and 3.1 supply the reflection-word average and local orbit lift. His compact-set extension concerns Minkowski symmetrization. Here we give an independent proof for all compact Steiner seeds through a summably perturbed linearization. An earlier same-scope claim by [Deng, 27 November 2026](https://doi.org/10.5281/zenodo.24585439) was identified after our derivation. The [December 24 AIM review](https://github.com/MColbrook/AIM/blob/main/research/solution_reviews/2026-12-24-literature-sweep/820-review.md) records the same compact-seed scope and outstanding proof checks. We have not obtained the full earlier text for mathematical comparison; original-question priority is not asserted.

## Theorem

Let n≥2 and H_m be ANY sequence of linear hyperplanes in R^n. There exist rotations R_m∈SO(n), chosen solely from the direction sequence, such that for every nonempty compact initial K, the corrected Steiner symmetrals R_m K_m, K_0=K, K_m=S_{H_m}K_{m−1}, converge in Hausdorff distance and in symmetric difference to a compact limit L_K, with |L_K|=|K|. Moreover the same rotations can be chosen with ∑_m d(R_m,R_{m−1})²<∞ in any standard bi-invariant Riemannian metric on SO(n). If some uncorrected sequence fails to converge, these rotations necessarily have divergent first-power increment sum. (If all sequences converge, choose Id.) This answers OP6.2 for all compact sets, extending the prior convex-body theorem. Rotations need not be computable from finite data and limits need not be balls.

### 1. Parallel neighborhoods and a one-step summable error inequality

Steiner symmetrization S_H means the usual compact-set convention: in a line y+R u perpendicular to H, a nonempty compact fiber A_y is replaced by the closed centered interval of equal one-dimensional length, including the point y if length zero; empty fibers remain empty. It preserves compactness, volume and inclusion. It fixes a centered ball, hence if K⊂aB all iterates K_m⊂aB. For δ>0 write K^δ=K+δB; by BBGV (2.2),
(S_H K)^δ⊂S_H(K^δ).
For completeness, write any point of the left as sum of points in centered symmetrized fibers of K and δB, transverse coordinates y_1,y_2. The fiber of K+δB at y_1+y_2 contains the sum of the two original nonempty fibers, whose length is at least the sum of their lengths by the one-dimensional Brunn–Minkowski inequality (also if one has length zero). The centered interval on the right therefore contains the sum of the centered intervals.

Let T(A)=∫_A (1+|y|²)dy. It does not increase under Steiner symmetrization: volume stays fixed, and on every line the centered interval of given length minimizes integral of t². It is also monotone under inclusion.

Here is the crucial general estimate. For every bounded C² test φ on R^n with bounded directional second derivatives, every compact A and B=S_H A, and reflection ρ_H,
| ∫_B φ − (1/2)(∫_A φ+∫_{ρ_H A} φ) | ≤ (M/2)(T(A)−T(B)), where M=||∂_{uu}φ||_∞.
Proof: put φ_e(y,t)=(φ(y+tu)+φ(y−tu))/2. It is even in t and |∂_t φ_e|≤M t for t≥0, because derivative vanishes at 0. Thus the even functions M t²/2 ± φ_e(y,t) are nondecreasing in |t|. The centered interval J of the same length as the fiber A_y minimizes the integral of each such function: points of A_y\J have |t| at least the endpoint of J and points of J\A_y have |t| at most this endpoint, and these two differences have equal measures. This gives
|∫_J φ_e−∫_{A_y}φ_e| ≤ (M/2)(∫_{A_y} t²−∫_J t²).
Zero or empty fibers contribute zero. Integrate over y∈H. The transversal part |y|² cancels by equal lengths and T(A)−T(B) is precisely the integral of the right-hand inertia difference. B is reflection invariant, proving the displayed inequality.

Fix the radial Gaussian ψ(x)=exp(−|x|²). Let f_δ(K)(x)=∫_{K^δ} ψ(x−y)dy, x in the unit ball (Lebesgue L²). For orthogonal Q, U_Q f(x)=f(Q^{−1}x), and P_H=(Id+U_{ρ_H})/2 is an orthogonal projection. The Gaussian gives f_δ(QK)=U_Q f_δ(K). Apply the test estimate to φ_x(y)=ψ(x−y); M and sup φ are uniform in x and H. With A=K_{m−1}^δ, B=S_H A, A′=K_m^δ⊂B, we obtain
||f_δ(K_m)−P_H f_δ(K_{m−1})||_2 ≤ C_n[T(K_{m−1}^δ)−T(K_m^δ)].       (1)
Indeed the error between integrals over B and A′ is at most supψ·|B\A′|≤T(B)−T(A′); combine with the even-test estimate and multiply uniform bound by |B_1|^{1/2}. T(K_m^δ) decreases; therefore errors have summable norms in m.

### 2. A joint Hilbert embedding which detects full Hausdorff shape

Let δ_l=2^{−l} for l=1,2,..., and Hilbert F(K)=(2^{−l} f_{δ_l}(K))_l in the square-summable direct sum of L²(B_1). The rotations U_Q and projection P_H act diagonally. On any fixed class X_a of nonempty compact subsets of aB, F is uniformly bounded because K^{δ_l}⊂(a+1)B. By (1), triangle inequality for direct-sum norm, and summability of 2^{−l},
F(K_m)=P_{H_m}F(K_{m−1})+e_m,     ∑_m ||e_m||≤C_n ∑_l 2^{−l} T(K_0^{δ_l})<∞.       (2)
For any finite tuple of initial compact sets, take another finite direct sum so (2) holds jointly with the same P_H, and all F(K_m) tuples are uniformly bounded.

F is continuous for the Hausdorff metric on X_a and injective. For continuity of each f_δ, if K_j→K, then for small η_j=d_H(K_j,K), K^{δ−η_j}⊂K_j^δ⊂K^{δ+η_j}. The volume of K^r is continuous at each r>0: the distance level {dist(·,K)=r} has zero volume because at every such point the open r-ball centered at a nearest point of K gives positive lower density of {dist<r}, and the Lebesgue differentiation theorem excludes positive-measure level points. Thus |K_j^δ△K^δ|→0 and convolutions converge uniformly. Uniform boundedness and summable squared weights give full F continuity.

For injection, if F(K)=F(L), for each δ_l the Gaussian convolutions agree a.e. on B1 and hence everywhere there by continuity. Let dμ(y)=e^{−|y|²}(1_{K^{δ_l}}(y)−1_{L^{δ_l}}(y))dy, compactly supported. Gaussian equality says ∫e^{2x·y} dμ(y)=0 on the open unit ball (multiply by e^{|x|²}); differentiating at 0 proves that all polynomial moments of μ vanish. By uniform polynomial approximation on a containing box and finiteness of μ, μ=0. Thus parallel sets agree a.e. Each K^δ is the closure of {dist(·,K)<δ} (approach any point at distance δ along segment to a nearest point), hence regular closed and equal a.e. implies exactly equal. Finally K=∩_l K^{δ_l} gives injection. X_a is compact (Hausdorff hyperspace of a compact metric ball), so convergence in embedding for a bounded family implies Hausdorff convergence.

### 3. Quotient-Cauchy from summably perturbed reflection averaging

For a fixed finite tuple of seeds, abbreviate f_m=F(K_m) (tuple convention) with uniformly bounded norm B and e_m as in (2). Let ε_i=∑_{m>i}||e_m||→0. Norms ||f_m|| converge: ||f_m||≤||f_{m−1}||+||e_m||, so ||f_m||+∑_{r>m}||e_r|| is nonincreasing and bounded below.

For j>i≥1, let g=P_{H_j}...P_{H_{i+1}} f_i, which differs from f_j by at most ε_i, using contractions in (2). Expand product of projection averages as equally weighted average of U_Q f_i over all 2^{j−i} words in identity and reflections of these steps. As in Ulivelli Lemma 2.3,
E_Q ||U_Q f_i−f_j||² = ||f_i||²+||f_j||²−2⟨g,f_j⟩
≤ ||f_i||²−||f_j||²+2B ε_i.
One word attains at most this bound. If det Q=−1 replace Q by Qρ_{H_i}; the actual i-th symmetrals of every seed are H_i-reflection invariant, as are their embeddings, so the value is unchanged. Hence the infimum over SO(n) tends uniformly to 0 as i,j→∞. In words, every finite tuple of sequences is Cauchy in the distance modulo a COMMON rotation, and any two subsequential limits of the tuple differ by a common rotation. Precisely, the quotient distance is continuous in the two tuples (triangle inequality, compact rotation group and equivariance); pass to the limits along two subsequences and use that F is injective. The same holds for any selected joint cluster limit.

This already proves per-seed shape convergence by compact subsequence K_{m_k}→L, quotient-Cauchy and rotations minimizing distance in F to F(L); the next steps prove common rotations and the square-summability stronger than this.

### 4. A finite subfamily determines the orientation of all compact seeds

For every nonempty compact initial K put a(K)>0 with K⊂a(K)B. The tuple (K_m)_K belongs to the compact product ∏_K X_{a(K)}; by Tychonoff choose a point (L_K)_K in the intersection of closures of its tails. For any finite family of seeds, their simultaneous target limits (L_K) are subsequential limits of their uncorrected sequences: neighborhoods of this finite tuple have arbitrarily late common indices, and its finite product is metrizable. Section 3 thus ensures every joint subsequential limit of every finite family is one common rotation of its target tuple.

Let G=SO(n). Consider intersections of stabilizers of the target compact sets. In a compact Lie group any descending chain of closed subgroups stabilizes: their dimensions eventually stabilize, the inclusions then force their connected identity components to coincide (same Lie algebra), and each has finitely many components, so proper inclusions with that identity component can occur only finitely often. Consequently a finite subfamily of the target sets L_{K^1},...,L_{K^N} has joint stabilizer equal to G_*:=∩_K Stab(L_K). To see this directly, begin with G; whenever the current finite intersection is strictly larger than G_*, select an additional target whose stabilizer decreases it. The descending-chain property terminates. If G_*=G, all L_K are rotation invariant and Section 3 alone gives ordinary convergence for every seed, so choose R_m=Id. Otherwise use this finite nonempty family (indexed by 1,...,N).

Suppose R_m aligns the finite family to its target tuple. Then it aligns ALL initial compact sets to their targets. For any additional K, take any subsequence of R_m K_m and pass to a convergent subsequence, possible by boundedness. The limit together with the already aligned finite targets is one rotation Q of the TARGET finite+K tuple: this follows from Section 3, since after extracting a subsequence R_m→R by compactness, any uncorrected tuple limit lies in the same common rotation orbit. Since Q fixes all targets of the finite family, Q∈G_*, so it fixes L_K as well. Hence unique cluster limit L_K for the additional seed, proving simultaneous convergence.

### 5. Square-summable corrections for the determining finite family

For this finite tuple, retain f_m and e_m from (2) and target f=F((L_{K^s})_{s=1}^N). The quotient-distance conclusion gives dist(f_m,G f)→0. We also have ∑_m ||f_m−f_{m−1}||²<∞. Indeed orthogonality of P gives
||P_{H_m}f_{m−1}−f_{m−1}||²=||f_{m−1}||²−||P_{H_m}f_{m−1}||²
≤ ||f_{m−1}||²−||f_m||²+2B||e_m||+||e_m||²,
so sum telescopes up to summable terms; adding errors using ||a+b||²≤2||a||²+2||b||² gives the claim.

Use finite-dimensional invariant subspaces V_d of the tuple Hilbert space: take polynomials of total degree≤d on B1 in each of the first d δ components of each seed, zero in the other components. Increasing, union dense (polynomials dense in L²(B1) by Stone–Weierstrass), invariant under G. Orthogonal projections q_d commute with G. The descending stabilizers Stab(q_d f) have intersection Stab(f), since q_d→Id strongly. By the same descending-chain property, choose d with exact equality; put q=q_d, v=q f, v_m=q f_m. We have ∑||v_m−v_{m−1}||²<∞ and dist(v_m,O)→0 where O=Gv is a compact smooth embedded submanifold in V_d (orthogonal smooth polynomial rotation representation, standard compact-group orbit theorem). If O is a singleton, exact stabilizer equality makes f invariant and the preceding proof gives convergence with Id. Otherwise let y_m be the nearest-point projection of v_m to O, for all sufficiently large m. A compact smooth embedded submanifold has a smooth nearest-point projection on a tubular neighborhood; it is Lipschitz for pairs sufficiently close in a smaller compact tube (straight segment remains in larger tube, bounded derivative). Since v_m−v_{m−1}→0 and dist(v_m,O)→0, we get ∑||y_m−y_{m−1}||²<∞ and ||v_m−y_m||→0.

For y,z in the same compact smooth G-orbit and sufficiently close, there is W∈G with Wy=z and d(W,Id)≤C||y−z||. This is Ulivelli Lemma 3.1; proof via smooth local section of orbit submersion G→O at one basepoint and conjugation by group elements, using bi-invariance and orthogonality. Choose R_{m0} with R_{m0} y_{m0}=v. For each large m choose W_m y_m=y_{m−1} with d(W_m,Id)≤C||y_m−y_{m−1}||, then let R_m=R_{m−1}W_m. Finite prefix arbitrary. Thus R_m y_m=v, R_m v_m→v, and ∑d(R_m,R_{m−1})²<∞.

Now every subsequential limit of the aligned determining tuple lies in the orbit of the target (as in Section 4). If its embedding is g f, the projected limit is q(g f)=g v=v, since R_m v_m→v. Thus g∈Stab(v)=Stab(f); the limit tuple equals the target. Hence R_m aligns finite family, and Section 4 aligns every compact initial set with the same rotations. If some uncorrected sequence fails to converge, ∑d(R_m,R_{m−1}) cannot be finite, because then R_m converges in compact group and convergence of corrected sets would imply ordinary convergence.

### 6. Volume and symmetric difference

Let R_m K_m→L_K in Hausdorff distance. For each δ>0, |K_m^δ|≤|K_0^δ| by parallel inclusion and preservation of volume. By continuity of positive parallel volumes under Hausdorff limits, |L_K^δ|≤|K_0^δ|. Let δ↓0 to get |L_K|≤|K|. Conversely eventually R_m K_m⊂L_K^η for every η>0, so |K|=|K_m|≤|L_K^η| and η↓0 gives ≥. Equality and the same inclusion show |R_m K_m\L_K|→0; equal volumes imply the other difference tends to 0 too. This proves the claimed convergence in symmetric difference for every seed including null sets.

AI Usage: OpenAI Dot located and checked the primary question, derived the parallel-set Gaussian mechanism and adapted the prior rotation proof. AI Reviewers: a separate root OpenAI Dot agent independently checked the complete source and proof, including common rotations and convergence in measure. No human refereeing or formal verification is claimed.

