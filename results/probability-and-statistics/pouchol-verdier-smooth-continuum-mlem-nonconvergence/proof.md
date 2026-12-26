# Pouchol–Verdier (2019): smooth continuum ML–EM with no weak limit

Status: complete original-source refutation, independent root mathematical review PASS. Ordinary SLOP, no cash offer found, no experiments. ★4. Fresh direct LTS 92,624 rows searched by root; three broad regex hits unrelated. Only one original question counted: full sequence weak-* convergence (2019 v1 §7). The related optimality of all cluster points (2020 v2 §7) is prior-implied and not counted. The nested-well idea is classical; the genuinely source-specific result is its transfer through the nonlinear, data-compatible discrete EM clock with smooth positive detectors, including feasible boundary data.

## 1. Exact source and scope

Camille Pouchol and Olivier Verdier, *The ML-EM algorithm in continuum: sparse measure solutions*, Inverse Problems 36(3) (2020), 035013, DOI 10.1088/1361-6420/ab6d55. arXiv:1909.01966v1, submitted 4 September 2019; v2, 18 December 2019. https://arxiv.org/abs/1909.01966; https://arxiv.org/pdf/1909.01966v1#page=25 (v1 section 7 spans PDF pp25–26); https://arxiv.org/pdf/1909.01966v2#page=24 (v2 section 7 p24).

The exact original 2019 §7 heading is Convergence of iterates. Its explicitly postulated open problem is “the convergence of the whole sequence to a single point”; the same question remains in v2 §7 after the separate question of whether cluster points are optimal outside the data cone. The v1 text ends the convergence paragraph with “we postulate this holds true as well.” (Verbatim excerpts total under 25 source words.) v1 Proposition 4.2 had claimed global cluster optimality under its (26) full support condition; v2 removes that claim and §4.1 (immediately after Proposition 4.3) explicitly conjectures the second optimality condition under supp(μ0)=K. This note does not claim that v1 argument establishes global optimality; in particular its pointwise multiplier limit for all k does not follow merely from picking a subsequence. The optimality question itself is already implied by 1984 general alternating KL minimization, detailed in §5 below. Thus one count only.

Source v2 §2.1.1 p4 defines Radon measures on compact K; if using Lebesgue measure, §2.1.2 p5 presumes closure of bounded connected open Euclidean domain. Eq(4) nonnegative a_i in C(K); (5) sum_i a_i strictly positive; after normalizing (8), sum_i a_i=1. Eq(12)/(13) normalized objective and (14) update; (15) requires positive observed moments initially. Supp(μ0)=K is explicit in the v2 §4.1 conjecture and v1 (26). These permit smooth nonanalytic detectors, degenerately flat maxima and positive y. Source Prop4.6 in v2 (v1 Prop4.3) explicitly proves convergence in the one-active-detector case with finitely many nondegenerate interior maxima and positive continuous initial density; our maxima are infinitely flat so no theorem is contradicted. Positivity, linear independence and domain assumptions are all met below. No special medical acquisition structure or noisy-data frequency claim.

Let K compact, a_i:K→[0,1] continuous, sum_i a_i=1, and y_i≥0, sum_i y_i=1. Let w_i(μ)=∫a_i dμ, and on probability measures write L(μ)=−Σ_{i:y_i>0} y_i log w_i(μ); normalized source ℓ(μ)=1+L(μ). The original unnormalized nonnegative problem ℓ(μ)=μ(K)−Σ_i y_i log w_i(μ) is minimized at mass 1 (scale derivative; source Prop3.1). For positive observed moments, the EM update
    μ_{k+1}=m_k μ_k,
    m_k(x)=Σ_{i:y_i>0} y_i a_i(x)/w_i(μ_k)
has mass 1 after the first step. We initialize a probability measure. Absent terms with y_i=0 are omitted.

## 2. Theorem (counterexample, complete)

There exist strictly positive C∞ functions a_1,a_2 on K=[−2,2] with a_1+a_2=1, linearly independent in C(K), and μ_0 equal to uniform Lebesgue probability on K, such that for every fixed y=(r,1−r) with 1/2≤r≤3/4, the actual discrete ML–EM sequence fails to converge weakly. Its complete weak cluster set is exactly
    {λ δ_{−1}+(1−λ)δ_{+1} : 0≤λ≤1}.
Every member is a likelihood minimizer, and there are no other minimizers. For r=1/2, y belongs to the boundary of the moment cone; for r=3/4, y lies outside the cone. Both data coordinates are strictly positive. In particular no failure relies on zero observations, a bad initial support, discontinuous detectors or non-optimal limiting points. This fully refutes the original universal whole-sequence conjecture including feasible boundary data, but makes no claim for interior feasible data or real-analytic detectors.

### 2.1. Construct a smooth two-well energy with alternating volume

Let r_j = 2^{−3^j} (j≥1). To avoid confusion, r_j is a radius, while r (without subscript) is data mass. Choose R_{j,+}=r_j and R_{j,−}=r_j² when j is even, and switch roles when j is odd. Each sequence of radii decreases strictly because r_{j+1}=r_j³<r_j². Both radii are at most 1/8 initially, hence 2R_{1,±}≤1/4.

Let ψ∈C∞(R) be a function with 0≤ψ≤1, ψ(t)=0 for t≤1 and ψ(t)=1 for t≥2. It may be chosen nondecreasing (integral of a nonnegative smooth bump supported in (1,2)). Choose positive b_1≤min(1/8,r_1²). Recursively, after b_j has been chosen, choose an integer N_j>N_{j−1}+2 satisfying
    N_j b_j/2 ≥ j+2log(1/r_j²);
then choose
    0<b_{j+1}≤min{b_j/2, 1/[2(N_j+1)²], (r_{j+1}²)^{j+1}}.
All choices exist. Set N_0=0. Thus ∑b_j≤1/4 and B_{j+1}:=∑_{l>j}b_l≤2b_{j+1}≤(N_j+1)^{−2}. For any fixed derivative order q≥0, the jth smooth function b_j ψ(|x|/R_{j,±}) has derivative sup norm at most C_q b_j R_{j,±}^{−q} (the absolute value causes no problem, function identically zero near 0). For j≥q+1 this is bounded by C_q (r_j²)^{j−q}, a summable series. The initial finite terms do not matter. Consequently all derivative series converge uniformly, including order zero, and
    E_±(s)=Σ_{j≥1} b_j ψ(|s|/R_{j,±})
are smooth on R, nonnegative, bounded by 1/4, equal to B:=Σ b_j for |s|≥1/4, and zero exactly when s=0. Indeed every nonzero s eventually satisfies |s|≥2R_{j,±}, yielding positive term; at zero every term vanishes. Every derivative at zero vanishes by the uniform convergence or the same constant-near-zero argument.

Paste
    E(x)=E_−(x+1) for −2≤x≤0,
    E(x)=E_+(x−1) for 0≤x≤2.
The two definitions agree as a constant B in a neighborhood of 0; E also extends smoothly across both endpoints. Hence E∈C∞ on a neighborhood of K, 0≤E≤B≤1/4<log2, and its only zeros are −1, +1 (infinitely flat). For either sign and every j, the nested radius properties give
    E_±(s)≤B_{j+1}   if |s|≤R_{j,±},
    E_±(s)≥b_j       if |s|≥2R_{j,±}.                       (1)
The first inequality holds because all terms l≤j vanish. The second follows just from term j.

### 2.2. The source's actual nonlinear EM update becomes a uniformly sandwiched Gibbs clock

Set M=1/2 and
    a_1(x)=a(x)=M exp(−E(x)),  a_2(x)=1−a(x).
Both functions are C∞ and bounded strictly away from zero: a_1∈[M e^{-B},M]⊂[1/4,1/2], a_2∈[1/2,3/4]. Since a is not constant, a_1,a_2 are linearly independent (if c_1 a+c_2(1−a)=0 identically then nonconstancy forces c_1=c_2=0). Initial μ_0(dx)=dx/4 has full support and positive constant continuous density, with all moments positive. Thus each iteration multiplies it by a continuous strictly positive function and remains absolutely continuous with positive continuous density. Put w_k=∫a dμ_k; then w_k∈[1/4,M) because a<M except at the two points, each μ_k assigns them zero mass.

For y=(r,1−r), r≥M, write
    m_k(x)=r a(x)/w_k+(1−r)(1−a(x))/(1−w_k)
          = c_k a(x)+d_k,
    c_k=(r−w_k)/(w_k(1−w_k))>0,  d_k=(1−r)/(1−w_k)>0.
Let m_k(M)=c_k M+d_k denote the maximum of m_k, and
    θ_k= c_k M/(c_k M+d_k)∈(0,1).
Then EXACTLY
    m_k(x)/m_k(M) = g_k(x)=1−θ_k(1−exp(−E(x))).
Because the omitted factor m_k(M) is independent of x, the iteration satisfies
    μ_k(dx)= [ρ_k(x)/∫ρ_k dμ_0] μ_0(dx),
    ρ_k(x):=∏_{l=0}^{k−1} g_l(x), ρ_0=1.
This follows directly by induction on the original update (or normalize since μ_k mass 1).

Define τ_k=Σ_{l=0}^{k−1} θ_l with τ_0=0. For 0≤E≤log2, one has E/2≤1−e^{-E}≤E and z=θ_l(1−e^{-E})≤1/2, so z≤−log(1−z)≤z/(1−z)≤2z. It follows uniformly in k,x that
    e^{-2 τ_k E(x)} ≤ ρ_k(x) ≤ e^{-τ_k E(x)/2}.             (2)
This is a product bound for the actual discrete nonlinear iteration, not an approximation or an externally scheduled temperature.

Crucial: τ_k→∞. Otherwise τ_k≤T finite. From (2), ρ_k≥e^{-2TB} and ∫ρ_k dμ_0≤1; thus μ_k dominates e^{-2TB} μ_0 as measures. In particular
    M−w_k = ∫(M−a)dμ_k ≥ e^{-2TB}∫(M−a)dμ_0 =: δ>0
by nonconstancy. Then w_k stays in compact interval [1/4,M−δ] (or improved [a_min,M−δ]); θ_k is continuous strictly positive function of w_k there, because r≥M, r≤3/4<1. Hence θ_k has a uniform positive lower bound, contradicting bounded τ. Therefore τ→∞, with every increment between 0 and 1.

### 2.3. Alternate between the two wells at genuine discrete times

For each j let k_j be the first integer k such that τ_k≥N_j. Existence follows from divergence. Then N_j≤τ_{k_j}<N_j+1, and k_j increase strictly, since N_j>N_{j−1}+2 and each increment is <1.

On the j-favored half interval (the well with radius r_j, center x_j∈{−1,+1}), integrate the lower bound (2) over radius r_j using (1):
    ∫_{|x−x_j|≤r_j} ρ_{k_j}(x) dx
        ≥ 2r_j exp(−2(N_j+1)B_{j+1})
        ≥ 2r_j exp(−2/(N_j+1)).
On the disfavored half interval, ρ≤1 gives contribution at most 4r_j² within distance 2r_j² of its center, and outside that radius it is at most e^{−N_j b_j/2} by (1),(2). The whole half interval has length 2, hence
    ∫_{disfavored half} ρ_{k_j}(x) dx
        ≤4r_j²+2e^{−N_j b_j/2}.
On the favored half interval but outside distance 2r_j of its center, the same term-j bound gives
    ∫_{favored half, |x−x_j|≥2r_j} ρ_{k_j}(x) dx
        ≤2e^{−N_j b_j/2}.
The clock choice ensures e^{−N_j b_j/2}≤e^{-j} r_j^4. Dividing the sum of the two unwanted integrals by the stated lower bound on ∫ρ_{k_j} dx gives
    μ_{k_j}(|x−x_j|>2r_j)
      ≤ (4r_j²+4e^{-j}r_j^4)/(2r_j exp(−2/(N_j+1)))
      →0.
The factor 1/4 of μ_0 cancels exactly. Since r_j→0, uniform continuity of test functions on compact K gives μ_{k_j}⇒δ_{x_j} along even/odd indices choosing the different center. This proves nonconvergence even with both coordinates of y nonzero, including the feasible boundary.

### 2.4. The complete weak cluster set equals the full optimal face

For any open neighborhood U of {−1,+1}, compactness gives η:=min_{x∈K\U} E(x)>0 (if complement empty no issue). There is an open interval V around a center with E≤η/8 and positive μ_0 mass. By (2), numerator mass outside U≤ e^{-τ_kη/2}, denominator≥ μ_0(V)e^{-τ_kη/4}. Therefore μ_k(K\U)→0. All cluster points are supported on the two centers, and w_k→M.

Moreover the normalized one-step identity is μ_{k+1}=g_k μ_k/∫g_k dμ_k. Let s_k=∫(1−g_k)dμ_k. Since 0≤θ_k≤1, s_k≤∫(1−e^{-E})dμ_k=(M−w_k)/M→0. For total variation in the convention sup_A|μ(A)−ν(A)|=1/2 L^1, direct triangle gives
    TV(μ_{k+1},μ_k) = [1/(2(1−s_k))] ∫|s_k−(1−g_k)|dμ_k
        ≤ s_k/(1−s_k)→0.
The positive-half mass p_k=μ_k([0,2]) has vanishing successive jumps; even/odd subsequences from §2.3 approach 1 and 0. For any λ∈(0,1), take successively late intervals between one endpoint-near-0 index and one endpoint-near-1 index, choose first crossing of λ; the crossing overshoot is at most the maximum one-step jump on that late interval, tending to zero. Thus some subsequence has p_k→λ. Every such subsequence converges weakly to (1−λ)δ_{−1}+λδ_{+1} (use all-time concentration plus uniform continuity on the two half intervals); endpoints already established. This gives exactly the whole segment.

Finally for any probability μ, L(μ)=−r log w−(1−r)log(1−w), with w∈[M e^{-B},M]. Its derivative in w is (w−r)/(w(1−w)), negative for w<M and r≥M; hence minimizing uniquely requires w=M. Since M−a≥0 vanishes exactly at two centers, this is equivalent to support on those centers, giving exactly the segment above. Normalized moment cone intersection with simplex is the segment {(w,1−w): M e^{-B}≤w≤M} because a continuous attains both endpoints and mixtures of point masses yield every intermediate value. For r=M=1/2, y lies on the boundary of the full 2-dimensional cone generated by (M e^{-B},1−M e^{-B}) and (M,1−M). For r>M, y is outside that cone (if Aμ=y with y mass1 then μ mass1). This verifies exact model and source-conjecture assumptions, including y feasible boundary as companion, not different count.

## 3. Mathematical priority: nonconvergence, related known mechanism

- The original source itself proves the isolated, nondegenerate maximum Laplace limit (2019v1 Prop4.3 / v2 Prop4.6). Our example only concerns infinitely flat competing wells; it does not contradict its theorem.
- A. C. D. van Enter and W. M. Ruszel, “Chaotic Temperature Dependence at Zero Temperature,” Journal of Statistical Physics 127 (2007), 567–573, DOI 10.1007/s10955-006-9260-2, arXiv:math-ph/0609024. Primary https://arxiv.org/abs/math-ph/0609024 and publisher PDF https://pure.rug.nl/ws/files/10204783/2007JStatPhysvEnter2.pdf#page=3. Their §2 explicitly uses alternating nested wells with asymmetrical radii ε^{3^n}, and proves oscillating low-temperature Gibbs states. This is the classical overlapping idea behind §2.1. D. Coronel and J. Rivera-Letelier, “Sensitive dependence of Gibbs measures at low temperatures,” J Stat Phys 160 (2015), DOI 10.1007/s10955-015-1288-8, https://arxiv.org/pdf/1411.3309#page=4, constructs smooth such interactions, also credited. The new source-specific step is not a new Gibbs nonconvergence phenomenon: all-positive data and actual iterative multiplier products under a changing standard normalization, internally generated unbounded clock even at feasible boundary, and complete segment of limit points. No claim of firstness for the nested-well/smooth construction.
- The same authors' later “Linear inverse problems with nonnegativity constraints: Singularity of optimisers,” Inverse Problems and Imaging 18 (2024), DOI 10.3934/ipi.2023026, https://cpouchol.github.io/assets/publications/PV2024.pdf#page=18, §5.1 assumes convergence of an algorithm in order to analyze dual certificates, §5.2 explicitly discusses finite-dimensional multiplicative convergence and numerical iterations. No continuum weak nonconvergence result there found. Do not mistake assumption in §5.1 for a theorem.
- Mair, Rao & Anderson 1996, “Positron emission tomography, Borel measures and weak convergence,” Inverse Problems 12, 965–976, DOI 10.1088/0266-5611/12/6/011. Publisher abstract explicitly reports partial convergence; original Pouchol–Verdier §1 details comparison. Full older PDF not retrieved in this pass. It must remain a stated priority access limitation.
- Search exact primary title, Pouchol/Verdier “whole sequence” / cluster points / “weak convergence” counterexample, Richardson–Lucy, finite data, and 2024–2026. Targeted archive indexed search Zenodo, EulerSolve, aiXiv, ProbXiv and LTS found no exact prior for second conjecture. Cached current main catalogue (819,449 chars from earlier pass) had no author/source/ML-EM/Richardson-Lucy matching rows; live GitHub connector search exact 1909.01966 and authors on main returned none; internal checkpoint source-ID search none. Direct up-to-date full LTS/FC/API priority gate must still be rerun before release: direct networking repeatedly timed out earlier; this is not an exhaustive fresh negative. No direct cash prize term identified, no contact, no outside submission.

## 4. Separate prior-implied optimality question: direct elementary proof, credited and not counted

Retain this proof as explanatory context for distinction between all cluster points optimal versus convergence to a single point. It also establishes the dual vector convergence suggested in v2 §6.1 (inactive components use 1 even when moment is 0), with no separate count.

Suppose μ_0 is finite nonnegative full support, observed moments positive, and each a_i is nonnegative continuous, sum 1. Use μ_1 probability. From monotonicity (source v2 Cor4.2), L_k=L(μ_k) is nonincreasing with finite first value, and each observed w_{k,i} lies in [c_i,1], c_i=exp(−L_1/y_i)>0 because each −y_i log w is nonnegative. Compactness plus lower semicontinuity of extended L yields minimizer μ* probability with finite L*, all observed w_i*>0. For compact Hausdorff K use weak-* nets or cluster points; usual Euclidean K is compact metric. The minimum over all nonnegative finite μ equals this probability minimum plus source's mass constant, as noted in §1.

For x∈K, varying μ* toward δ_x gives derivative 1−m_*(x)≥0, with m_*=Σ y_i a_i/w_i*. Integrating m_* against μ* gives 1, hence m_*=1 on S=supp μ* by continuity and support. Define q_i*(x)=y_i a_i(x)/w_i* for active i, so on S they sum1. Concavity of log implies on S
    log m_k(x)=log[ Σ q_i*(x) w_i*/w_{k,i}]
      ≥ Σ q_i*(x) log(w_i*/w_{k,i}).
Integrate against μ*; ∫q_i* dμ*=y_i. Therefore
    ∫ log m_k dμ* ≥ L_k−L*.                                 (3)
This is the source Prop4.7 entropy mechanism, but singular μ* need not have finite KL(μ*||μ_0); do not directly telescope with it.

On S, W(x)=Σ_{i active}a_i(x)>0 (because m_*=1); continuity and compactness give W uniformly bounded below in a neighborhood of S. There the m_k are uniformly bounded below (using w_{k,i}≤1 and min positive y_i), above and equicontinuous (finite number of continuous a_i, w_{k,i}≥c_i). Thus log m_k share a uniform continuity bound near S for the finite detector evaluations. Also suppμ_1 contains S: on that neighborhood m_0>0, and μ_0 full support. For any ε>0 choose a finite cover of S by open neighborhoods V_j with center s_j∈S so every x∈V_j and index k has |log m_k(x)−log m_k(s_j)|<ε/2 and μ_1(V_j)>0. Make a measurable disjoint partition of S subordinate to this finite cover, weights p_j=μ*(partition_j). Define ν_ε=Σ p_j μ_1(·∩V_j)/μ_1(V_j). It is a probability supported in the safe neighborhood, has bounded density w.r.t. μ_1 and finite D(ν_ε||μ_1). By comparing both integrals to Σ p_j log m_k(s_j), for every k≥1
    |∫log m_k dν_ε−∫log m_k dμ*|≤ε.
(The family is uniformly equicontinuous in compact metric topology; for general compact Hausdorff continuous detector-vector map, choose neighborhoods by their finite-vector preimages.) Since all m_k strictly bounded below there, ν≪μ_k and D(ν||μ_k) finite for every finite k. The exact entropy relation is
    D(ν||μ_{k+1})=D(ν||μ_k)−∫log m_k dν
                 ≤D(ν||μ_k)−(L_k−L*)+ε.
Sum k=1,…,N and use D≥0 and monotone L_k to find
    0≤L_N−L*≤ε+D(ν_ε||μ_1)/N.
Taking N→∞ and ε↓0 gives optimal objective convergence. Any weak-* cluster point has same L* because observed moments stay uniformly positive and continuous. Strict convexity of −Σ y_i log w_i in the active moment vector yields uniqueness of that vector on compact convex moment image, so active moments converge as full sequence, and λ_{k,i}=1−y_i/w_{k,i} converge using λ_{k,i}=1 for inactive i. No need infer all inactive moments converge; generally they need not.

### 4.1. Direct older theorem implies this; not a new original question count

I. Csiszár and G. Tusnády, “Information geometry and alternating minimization procedures,” Statistics & Decisions Supplement Issue 1 (1984), pp205–237, primary https://www.mit.edu/~6.454/www_fall_2002/shaas/Csiszar.pdf and https://dominik-peters.de/archive/csiszar1984.pdf#page=3 . Original Thm2 + §3 convex KL five-point property states limits achieve infimum over accessible P_0 (those P having finite divergence to some Q_n); if this infimum equals full infimum, global optimality holds. This covers singular unattainable comparators by approximation and is already cited in original PV v1 references (incorrectly single-author abbreviated). Precise reduction:

On K×{1,…,m} let P be convex probability joint laws whose observed marginal is y; Q={Q^μ(dx,i)=a_i(x) μ(dx): μ probability}, convex. Given Q^{μ_k}, its I-projection onto P is posterior Π^{μ_k}(dx,i)= y_i a_i(x) μ_k(dx)/w_{k,i}, with inactive components zero (conditional KL decomposition). The minimizer over Q of D(Π^{μ_k}||Q^μ) is Q^{μ_{k+1}}, where μ_{k+1} is the X marginal of Π^{μ_k}; this follows from chain rule, since conditional kernel of Q is fixed. Finite observed moments guarantee well-defined alternating sequence; starting from Π^{μ_0} or μ_1 is equivalent. Its divergence between consecutive projection pair Π^{μ_k}, Q^{μ_k} is D(y||w_k). The two alternating sequences of divergences share their limit by monotonicity interlacing.

For accessibility of an optimal comparison, choose finite-entropy ν_ε as above in safe neighborhood, weakly approximating μ* against detectors and with bounded dν/dμ_1. Then Π^{ν_ε}∈P and derivative with respect to Q^{μ_1} is (dν_ε/dμ_1) y_i/w_i(ν_ε) in each active component where a_i>0, so bounded; consequently D(Π^{ν_ε}||Q^{μ_1}) finite. Further D(Π^{ν_ε}||Q^{ν_ε})=D(y||Aν_ε)→D(y||Aμ*) by finite moment continuity (choose cover neighborhoods also making every detector oscillation→0). Thus accessible infimum equals global infimum. Csiszár–Tusnády gives precisely the optimal objective/cluster conclusion, even with possible detector zero coordinates. This is why §4 is prior-implied, discovered independently before the decisive 1984 priority lookup.

Pierre-Cyril Aubin-Frankowski, Anna Korba and Flavien Léger, “Mirror Descent with Relative Smoothness in Measure Spaces, with application to Sinkhorn and EM,” NeurIPS 2022, arXiv:2206.08873, primary https://arxiv.org/pdf/2206.08873#page=10 Proposition11 and Appendix F.6, also gives convergence bounds for latent EM with uniformly bounded log-kernel and finite comparator KL (Theorem4 permits arbitrary finite comparator). Their assumptions do not literally include all vanishing detector cases, but the prior 1984 general theorem already does after accessibility check. No new convergence-rate or optimality novelty claim. We give a short direct proof in §4 only to show precisely what the source's remaining objective question reduces to; primary positive result and new candidate remain distinct.

## 5. Ledger / chronology and limitations

15:08–15:12 UTC 26 Dec 2026: selected Pouchol–Verdier after cached current MNS catalogue no exact hit; read original v2 convergence questions and Prop4.7. Independently derived positive result using sparse optimal comparator approximation, then independently derived two-well C∞ alternating radius construction and product bounds before closest prior lookup. Subsequent search found 2022 latent EM and decisive 1984 Csiszár–Tusnády theorem. Reclassify first as prior_implied after_candidate, independently developed mechanism before prior lookup yes. v1 §7 verified later and first exact explicit whole-sequence question Sep2019. Found van Enter–Ruszel 2007 and Coronel–Rivera-Letelier 2015 overlapping classical nested/smooth Gibbs mechanisms after construction; partial prior, not a discovery of Gibbs phenomenon, not exact EM answer. Nonconvergence freeze remains source-specific with all-positive outputs and feasible-boundary clock, 1 question. No cash, no experiments, no Git. Priority searches had some direct archive access limitations (must renew before release). Independent root review passed, including original scope and all proof steps. No firstness, human peer review or Lean verification claim.
