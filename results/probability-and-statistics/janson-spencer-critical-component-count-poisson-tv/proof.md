# Janson–Spencer: a Poisson approximation despite critical random graph mass rigidity
## Exact source and priority
Svante Janson and Joel Spencer, *A point process describing the component sizes in the critical window of the random graph evolution*. First primary May 24, 2005 arXiv math/0505529v1, https://arxiv.org/pdf/math/0505529v1#page=2; revised Oct2 2006 in author preprint https://math.nyu.edu/~spencer/papers/pointprocess.pdf#page=2, published 2007 CPC16:631–658 DOI10.1017/S0963548306008327. Theorem1.2 defines W_ε=Ξ[ε,∞), the count of points ≥ε in the limiting critical-window component-size point process at fixed λ. The immediately following Remark1.3, both exact v1 and revised source, predicts that its “total variation distance to a Poisson distribution with the same mean tends to 0 as ε → 0” (p2). Their Theorem1.2 already proves E Wε∼Var Wε∼(2/(9π))^(1/2) ε^(−3/2), but leaves even asymptotic normality open there. Our proof gives exact TV claim. No claim for the full Poisson point process (mass rigidity incompatible with independent Poisson) or the opposite λ→±∞ regimes in source §9.

## Theorem
For every fixed real λ in p=n^(−1)+λ n^(−4/3), and the corresponding limiting point process Ξ, as ε↓0,
d_TV( Law(Ξ[ε,∞)), Poisson(E Ξ[ε,∞)) ) →0.
In particular its standardized count tends to standard Gaussian (the source already provided asymptotically equal variance and mean), and it satisfies uniform point probabilities in the summed absolute-error sense of TV.

## 1. Independent Poisson assembly with a finite cap
Put b=n^(2/3). Fix B>0 large enough that P(ξ_1≤B)>0, and let K_n=floor(B b). We first prove the claim conditioned on the largest scaled component being ≤B. Set q_n=p/(1−p) and let C(k,ℓ) be the number of connected labelled simple graphs on k vertices with k+ℓ−1 edges. For k=1 allow the single vertex at ℓ=0 in Cayley's convention. Write
a_k=k^(k−2)e^(−k)/k!, A_(n,k)=Σ_(ℓ≥0) [C(k,ℓ)/k^(k−2)] q_n^ℓ,
r_(n,k)=q_n^(−1) a_k A_(n,k),  1≤k≤K_n,
and let Z_(n,k) be independent Poisson(r_(n,k)), with T_n=Σ_{k≤K_n} k Z_(n,k).
Exactly, the joint counts of components of G(n,p) conditioned on max component size≤K_n have the law of (Z_(n,k)) conditioned on T_n=n. Indeed a graph with components of given sizes has combinatorial weight n! (1−p)^(n choose 2) times the product over k of [ ( Σ_ℓ C(k,ℓ) q_n^(k+ℓ−1) ) / k! ]^(z_k)/z_k!. Multiplying each weight by ((e q_n)^(−1))^k multiplies the product by a constant depending only on total n, and yields r_(n,k). The independent Poisson exponential factors cancel under the conditioning. This is the usual labelled assembly conditioning identity; no independence claim about unconditioned graph components.

Let c=(2π)^(-1/2), Ψ be the Brownian excursion area MGF in source (3.3), and define
ν_0(x)=c x^(−5/2),  ν(x)=ν_0(x) Ψ(x^(3/2)).
Source (3.1), (3.7), (3.8)–(3.10) give the needed uniform estimates. Namely C(k,0)=k^(k−2), for fixed ℓ C(k,ℓ)/k^(k−2)∼w_ℓ k^(3ℓ/2), and for ℓ≥1 C(k,ℓ)/k^(k−2)≤(C/ℓ)^(ℓ/2)k^(3ℓ/2). Since q_n~1/n, q_n k^(3/2)≤2 B^(3/2) on the cap. The resulting absolutely convergent power series bound gives
1≤A_(n,k)≤C_B,   0≤A_(n,k)−1≤C_B k^(3/2)/n                 (1)
and A_(n,k)→Ψ(x^(3/2)) whenever k/b→x>0. Stirling yields a_k∼c k^(−5/2) and two-sided bounds a_k≍k^(−5/2) uniformly. Thus b r_(n,k)→ν(x) for k/b→x∈(0,B], uniformly on compact x-subintervals away from zero (sequential compactness), with r_(n,k)≍_B n k^(−5/2). In particular Riemann sums against functions vanishing quadratically at zero converge by a uniform small-x bound. Ψ(x^(3/2))−1=O(x^(3/2)) as x↓0 since the source establishes its finite entire MGF.

Write μ_n=E T_n=Σ k r_(n,k). Critical Borel total progeny (equivalently Cayley rooted-tree exponential generating function at its radius) gives Σ_{k≥1} k a_k=1. Hence
(μ_n−q_n^(−1))/b → d_B :=
∫_0^B x(ν(x)−ν_0(x))dx − ∫_B^∞ xν_0(x)dx.                 (2)
For first term use (1) to see k q_n^−1 a_k(A−1)≤C_B uniformly in k≤K_n; the sum over k≤δ b divided by b is O(δ). Away from zero use Riemann sums. For second term use a_k∼c k^−5/2 and n b^−3/2=1; this yields 2c B^−1/2. Since q_n^−1=n−λ b+o(b),
s_n=(n−μ_n)/b → s_B=λ−d_B.                                (3)

## 2. A compensated-mass lattice local limit
Let S_B be the centered compensated Poisson integral on (0,B] with Lévy measure ν(x)dx, i.e. L² limit as δ↓0 of Σ_{x>δ} x−∫_δ^B xν(x)dx. It exists since ∫_0^B x²ν(x)dx<∞, and has CF
φ_B(u)=exp{∫_0^B (e^(iux)−1−iux)ν(x)dx}.
Dominated Riemann sums as in §1 give CF convergence (T_n−μ_n)/b→S_B; the small-k exponent is O_u(Σ_{k≤δ b} r_(n,k)(k/b)²)=O_u(δ^(1/2)), using n b^−3/2=1. We need the stronger mass local limit
sup_{z∈Z} | b P(T_n=z) − g_B((z−μ_n)/b)|→0               (4)
where g_B is the continuous bounded density of S_B. For Fourier inversion on the lattice, the centered CF modulus is exp(−Σ r_(n,k)(1−cos(uk/b))) for |u|≤π b. For constants C_B≤|u|≤b/4, take all k between b/|u| and 2b/|u|; this integer interval has length ≥4, is within the cap when C_B large, and contributes at least c_B n(b/|u|)^−3/2=c_B |u|^(3/2), since phases lie in [1,2]. For b/4≤|u|≤π b, just k=1 contributes ≥c n≥c'|u|^(3/2), since 1−cos(u/b)≥1−cos(1/4) here. Thus the Fourier integrands on [−π b,π b], extended by zero, have an integrable common majorant 1 for bounded u and e^(−c_B|u|^(3/2)) otherwise. This also bounds φ_B by taking limits, so g_B exists and is bounded continuous by Fourier inversion. Dominated convergence in L¹ of the CFs gives (4) uniformly in inverse Fourier spatial argument. In particular b P(T_n=n)→g_B(s_B).

We require g_B(s)>0 at every s; here is a proof, independent of any strict stable density asymptotic. The compensated law with half the Lévy measure has the same smoothness/density existence by the same integral CF estimate, and has full support ℝ. To see the latter, split at δ: its compensated smaller jumps have variance tending to zero, so lie within any fixed neighborhood of zero with positive probability for small δ. The remaining jumps form an independent compound Poisson variable on (δ,B] minus D_δ= (1/2)∫_δ^B xν(x)dx, and D_δ→∞. Given any target s, choose δ small enough and a positive integer m such that s+D_δ is well inside (mδ,mB), for example m nearest 2(s+D_δ)/B. Conditional on m jumps, their sum has positive chance in every open subinterval of (mδ,mB), since ν is strictly positive on (δ,B). Combining independent parts shows positive chance in every open neighborhood of s. A half-law continuous density is bounded below by some positive constant on a nonempty interval, since it is nonnegative and integrates to one. The convolution of this density with the second independent same half-law is therefore positive at every s by full support. This convolution is g_B (continuous versions), proving g_B(s_B)>0.

## 3. Exact tilted law for the count in the capped limit
Fix temporarily 0<ε<B. Define the reference large-component count
C_(n,ε)=Σ_{ceil(ε b)≤k≤K_n} Z_(n,k), with mean M_(n,ε)→ M_ε:=∫_ε^B ν(x)dx.
It is Poisson before conditioning T_n. Given C_(n,ε)=m, the large jump sizes (k/b) are m independent variables with mass r_(n,k)/M_(n,ε) on the range, independent of the smaller Poisson components. Their law tends weakly to X_ε having density ν(x)/M_ε on [ε,B]. Let
D_ε=∫_ε^B xν(x)dx,   φ_<ε(u)=exp{∫_0^ε (e^(iux)−1−iux)ν(x)dx}.
For fixed m, the CF of (T_n−μ_n)/b under C=m converges pointwise to
φ_(ε,m)(u)=φ_<ε(u) e^(−iu D_ε) χ_ε(u)^m, χ_ε(u)=E e^(iu X_ε).
The same Fourier LLT bound as (4) applies using ONLY the small component weights k<ceil(ε b), with C_ε large enough and constant depending on ε, fixed here: the large-jump characteristic factor is at most one. Thus b P(T_n=n|C=m)→g_(ε,m)(s_B), where g_(ε,m) is the bounded continuous density of the compound split law φ_(ε,m).

By the exact finite-n assembly identity, Bayes' formula, and (4),
P(C_(n,ε)=m | T_n=n) → e^(−M_ε) M_ε^m/m! · g_(ε,m)(s_B)/g_B(s_B).       (5)
On the graph side, this conditional C_(n,ε) is the count of components ≥ε b given largest≤B b. Aldous' convergence of scaled ordered component sizes and source Prop1.4 establish joint convergence for these statistics. Source intensity Thm4.1 is absolutely continuous, so no atoms exactly at ε or B a.s.; therefore the events for each integer m jointly with the cap converge in probability law. Choose B large enough that P(ξ_1≤B)>0 (ξ_1 finite a.s.; source intensity tail also gives this). Dividing confirms that the conditional law of W_ε given ξ_1≤B is exactly the right side of (5). In particular it sums to one. This identity is a concrete count-law density tilt, not an assertion of a conditional Poisson point process without a specified version.

## 4. Invisibility of the density tilt to the count
Now ε↓0 with B fixed. Since ν(x)∼c x^−5/2,
M_ε∼(2c/3)ε^−3/2,   D_ε=O(ε^−1/2),   E X_ε=D_ε/M_ε=O(ε).
Let I_ε={m≥0: |m−M_ε|≤sqrt(M_ε) ε^(−1/8)}. A Poisson(M_ε) variable lies in this window with probability tending to one by Chebyshev, and m≥M_ε/2 throughout it for small ε. We prove
sup_{m∈I_ε, s∈ℝ}| g_(ε,m)(s)−g_B(s)|→0.                       (6)
For fixed u, |χ_ε(u)−1|≤|u|E X_ε=O_u(ε). The ratio φ_(ε,m)/φ_B has logarithm
m log χ_ε(u) − M_ε(χ_ε(u)−1)
= (m−M_ε)(χ_ε−1)+ O(m|χ_ε−1|²)
= O_u(ε^(1/8)+ε^(1/2))→0 uniformly in I_ε.
Indeed |m−M_ε|=O(ε^−7/8), and use the analytic log branch near 1. Thus pointwise CF convergence uniformly in m.

For high frequencies |u|≥1/(4ε), small jumps alone give the common modulus bound e^(−c_1|u|^(3/2)): integrate ν(x)(1−cos(ux)) over x∈[1/(8|u|),1/(4|u|)] ⊆[0,ε], where phase is bounded away from 0, and ν(x)≥c_0 x^−5/2. For intermediate frequencies 2/B≤|u|≤1/(4ε), take X,X' independent with law X_ε and use
1−|χ_ε(u)|²=E[1−cos(u(X−X'))].
Restrict to X'∈[ε,2ε], which has probability bounded below uniformly, and X∈[1/|u|,2/|u|], whose probability is at least c_2 |u|^(3/2)/M_ε. Both intervals lie in [ε,B] for these frequencies (and small ε), and |u|(X−X') lies in [1/2,2], bounded away from zero. It follows that 1−|χ_ε(u)|²≥c_3|u|^(3/2)/M_ε, so m≥M_ε/2 implies |χ_ε(u)|^m≤exp(−c_4 |u|^(3/2)). For bounded frequencies use modulus1. These estimates give an integrable majorant independent of ε,m in the window, and similarly for φ_B. Uniform pointwise convergence followed by dominated convergence of the supremum of CF differences and Fourier inversion proves (6).

In (5) the tilt ratio thus tends uniformly to 1 on I_ε, since g_B(s_B)>0. Poisson probability of I_ε tends to one, so the tilted law also gives it probability tending to one by summing (5). The total variation distance of the two laws is bounded by the supremum ratio error on the window plus their two small complementary probabilities. We conclude
d_TV(Law(W_ε | ξ_1≤B), Poisson(M_ε))→0.                     (7)
This is a conditioning argument, not an inference from matching first two moments.

## 5. Correct the Poisson mean and remove the cap
Source Thm4.1 (4.7) gives exact intensity Λ_λ(x)=ν(x)e^(−F(x,λ)), F(x,λ)=((x−λ)^3+λ³)/6. Therefore actual m_ε=E W_ε=∫_ε^∞ Λ_λ(x)dx, asymptotic (2c/3)ε^−3/2 per source Thm1.2 (follows also from expansion near zero). For fixed B,
|m_ε−M_ε| ≤ ∫_ε^B ν(x)|e^(−F(x,λ))−1|dx +∫_B^∞Λ_λ(x)dx = O_(B,λ)(ε^−1/2+1),
since F(x,λ)=O_λ(x) near zero and tail integral finite. This is o(sqrt(m_ε)). Poisson Hellinger affinity is exp(−(sqrt(a)−sqrt(b))²/2), by direct summation; Cauchy–Schwarz yields d_TV(Poi(a),Poi(b))≤sqrt(1−exp(−(sqrt(a)−sqrt(b))²)). Thus d_TV(Poi(M_ε),Poi(m_ε))→0.

Finally the distance between unconditioned W_ε and its law given ξ_1≤B is at most P(ξ_1>B), as follows by writing the unconditioned law as a mixture. Combine with (7) and the mean comparison, first letting ε↓0 for fixed B, then B→∞. Since ξ_1<∞ a.s., TV tends to zero as claimed. All λ real fixed covered. Standardized Poisson CLT and the source variance asymptotic yield normality with either mean's square root or actual SD. The proof does not claim uniform simultaneous n→∞, ε=ε_n or whole-process approximation.
