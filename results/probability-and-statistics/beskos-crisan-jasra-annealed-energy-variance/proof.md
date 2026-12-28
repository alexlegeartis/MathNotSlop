# Annealed energy fluctuations of full-dimensional random-walk Metropolis (2012)

**Status:** Refutation of the specified 2012 Eq. (34) equivalence. Independent mathematical, source and scoped-priority review passed. No proof-assistant or human verification claimed.

## Exact historical question and scope

Alexandros Beskos, Dan Crisan, Ajay Jasra, *On the stability of sequential Monte Carlo methods in high dimensions*, arXiv:1103.3965v2 (18 April 2012), §6.2 p16 (https://arxiv.org/pdf/1103.3965v2#page=16), journal Annals of Applied Probability 24(4) (2014), DOI 10.1214/13-AAP951. The direct v2 primary PDF was read, 572106 bytes in the retrieved latest arXiv version. The first 2011 arXiv v1 is a materially different version: it does not contain this exact full-dimensional-kernel equivalence statement, so use 2012. The 2014 indexed publisher §6.2 has the same equations (33),(34), PDF p16, https://projecteuclid.org/journals/annals-of-applied-probability/volume-24/issue-4/On-the-stability-of-sequential-Monte-Carlo-methods-in-high/10.1214/13-AAP951.pdf#page=16 . Full publisher binary was not obtained; exact indexed published text corroborates v2.

The original §6.2 remains in the i.i.d. target setting without resampling. Target at bridge n has density proportional to exp(φ_n Σ_j g(x_j)), φ_n=φ_0+n(1−φ_0)/d, 0<φ_0<1 fixed. Run d full-dimensional random-walk Metropolis steps with Gaussian increment variance l²/d per coordinate, at each of the d bridges. The initial particle follows Π_0. They ask whether the centered log-weights in Eq(34) have the same weak limit after replacing each d-step RWM kernel by the product of independent scalar unit-time Langevin transition kernels given in Eq(33). This is an explicit distinct assertion, stronger than the surrounding stability conjecture. The proposed coupling with difference tending to zero would imply this equality.

We answer the Eq(34) equivalence negatively within the smooth, strictly log-concave Gaussian setting. Genuine acceptance limit strictly between 0 and 1, all moments finite. Set g(x)=−x²/2 and l=1. At l=1 the printed and conventional powers of the proposal scale coincide, so this is not the reason for the counterexample. There is NO assertion that the broader SMC stability conjecture is false for Gaussian targets, that the single-coordinate diffusion limit is false, or that MALA or §6.3 conjectures are resolved. No reliance on discontinuous or heavy-tailed targets. No measured performance claims.

## Theorem

Fix φ_0=1−10^−6, φ_n=φ_0+(1−φ_0)n/d, and let Q_{φ,d}=N(0,φ^−1 I_d). Let P_{φ,d} be full-dimensional RWM with proposal x+Z/√d, Z standard d-dimensional normal, accepted with probability min(1,exp(−φ(||x+Z/√d||²−||x||²)/2)). Let X_0~Q_{φ_0,d} and X_n | X_{n−1} have kernel (P_{φ_n,d})^d. Define the literal Eq(34) random variable

W_d=−(1/(2d)) Σ_{n=1}^d (||X_{n−1}||²−d/φ_n).

Let W_d^* be the same statistic with independent scalar OU kernels, each of duration 1 and SDE dY=−(a_φ φ/2)Y dt+√(a_φ)dB, where a_φ=2Φ(−√φ/2). Here Φ and ϕ_std are the standard normal CDF and density.

Define b_φ=√φ/2 and

κ_φ=2φ[(1+b_φ²)Φ(−b_φ)−b_φ ϕ_std(b_φ)].

For φ(u)=φ_0+(1−φ_0)u, both sequences have uniformly bounded fourth moments, and their variance limits are

V_R=(1/2)∫_0^1 φ(u)^−2 coth(κ_{φ(u)}/2) du,

V_*= (1/2)∫_0^1 φ(u)^−2 coth(φ(u)a_{φ(u)}/2) du.

The limits are finite, strictly positive, and V_R>V_*. Thus W_d and W_d^* cannot have the same weak limit; this remains true if one subtracts their true means (or any bounded deterministic centering). Only one exact historical question proposed, Eq(34) equality of limits. The RWM full CLT is not needed to disprove equality (we prove variance limits + uniform integrability). Both computations concern the literal no-resampling SMC paths. Actual log weights multiply W_d by the fixed nonzero 1−φ_0 and add a deterministic term, so the discrepancy persists.

We present the exact fixed l=1 case and stated annealing span.

## 1. The radial fluctuation eigenvalue and strict mismatch

Write S=||x||², s=S/d, f_{φ,d}(x)=(S−d/φ)/√d. Under Q_{φ,d}, f has mean 0, variance 2/φ², and uniformly bounded moments of each fixed finite order, for φ∈[1/2,1]. This follows from the centered chi-square moments (sum of independent centered squared standard normals, expand any fixed even moment; only index multiplicities at least two contribute). Furthermore S/d concentrates exponentially outside any fixed neighborhood of 1/φ by the chi-square exponential MGF, uniformly on this φ range.

By rotation invariance, the proposed energy increment conditional on S is

D_d=1+2√s Z_1+E_d,  E_d=(Σ_{j=1}^d Z_j²−d)/d.

Let A_φ(v)=min(1,e^{−φv/2}) and F_φ(v)=v A_φ(v). F_φ is continuously differentiable, with bounded derivative and globally Lipschitz derivative uniformly for φ∈[1/2,1] (on v<0 it is v; on v>0 it is v e^{−φv/2}, with derivative matching 1 at 0). Taylor with quadratic remainder gives

| E F_φ(D_d)−E F_φ(1+2√s Z_1) |
≤ | E F'_φ(1+2√s Z_1) E_d | + C E E_d²
≤ C'/d.

Indeed the contribution from Σ_{j=2}^d (Z_j²−1) is exactly zero by independence, and the Z_1²−1 part is bounded by the uniform derivative bound divided by d. E E_d²=2/d. This improved O(1/d) centered-proposal estimate is essential; a mere O(d^−1/2) bound would not suffice.

Put m_φ(s)=E F_φ(1+2√s Z), Z standard normal. For s in any fixed compact positive interval, this is twice continuously differentiable in s with bounded derivatives uniformly in φ, by differentiating the normal density; at the equilibrium s_*=1/φ, the limiting increment V=1+2Z/√φ has density p_φ satisfying p_φ(v)/p_φ(−v)=exp(φv/2). Hence p_φ(v)A_φ(v) is even and m_φ(s_*)=0. As f/√d=s−s_*,

d(P_{φ,d}−I) f_{φ,d} = m'_φ(s_*) f_{φ,d} + R_{φ,d},

with norm ||R_{φ,d}||_{L^p(Q_{φ,d})}=O(d^−1/2), uniformly φ∈[1/2,1], for each fixed p<∞. To justify the norm: on say s∈[1/2,4] the Taylor remainder is bounded by C(1+f²)/√d; outside this region use the crude bound E|D_d|≤1+2√s E|Z| together with bounded m'(s_*) and Gaussian chi-square tail bounds, which make the remaining polynomial factors exponentially small in L^p. All constants may depend on p but not φ or d.

Compute the derivative via stationarity and reversibility rather than a cumbersome normal derivative. The Dirichlet identity gives

−⟨f,d(P−I)f⟩_{Q} = (d/2) E[(f(X')−f(X))²] = (1/2) E[D_d² A_φ(D_d)].

Under equilibrium, s→1/φ in probability, E_d→0 in L² and all fixed moments are uniformly bounded. Thus the right side converges to D_φ/2, with D_φ=E[V² A_φ(V)], V~N(1,4/φ). The residual inner product tends to zero and Var_Q f=2/φ², so m'_φ(s_*)=−φ² D_φ/4=−κ_φ.

The same accepted density symmetry yields a_φ=E A_φ(V)=2P(V≤0)=2Φ(−b_φ). The accepted second moment is

D_φ=2 E[V² 1_{V<0}]
=(8/φ)∫_{−∞}^{−b_φ}(z+b_φ)² ϕ_std(z) dz
=(8/φ)[(1+b_φ²)Φ(−b_φ)−b_φ ϕ_std(b_φ)].

Thus κ_φ is the claimed formula, positive. Also

κ_φ/(a_φ φ)=1+b_φ²−b_φ ϕ_std(b_φ)/Φ(−b_φ)<1,

since ∫_b^∞ zϕ_std(z) dz = ϕ_std(b)>b∫_b^∞ϕ_std(z) dz for b>0. This difference is the mechanism: common accept/reject suppresses fluctuations of total energy more than the independently refreshed coordinate model. The scalar OU coordinate speed is a_φ (correct RGG limit), hence the OU squared-energy mode has relaxation rate a_φ φ rather than κ_φ.

## 2. Uniform block gap; a trace on a common overwhelmingly likely ball

We use the published quantitative RWM gap bound (Andrieu, Lee, Power, Wang, *Explicit convergence bounds for Metropolis Markov chains: isoperimetry, spectral gaps and profiles*, 2024, preprint arXiv:2211.08959v2, Theorem 1 and Corollary 35; https://arxiv.org/pdf/2211.08959v2). Theorem 1 gives gap at least C L d σ² exp(−2 L d σ²)(m/L)/d for m-strongly convex L-smooth target, Gaussian proposal variance σ², C=1.972×10^−4. Here L=m=φ∈[1/2,1], σ²=1/d. Consequently the spectral gap is ≥c_0/d for c_0=10^−5 (e²<9, so C/(2e²)>10^−5). This is an existing theorem, prominently credited; our result is not a new mixing bound.

For technical control of adjacent target ratios, use B_d={S≤4d}, ν_{φ,d}=Q_{φ,d} conditioned on B_d. Since φ≥1/2 and S~φ^−1 χ²_d, Q(B_d^c)≤Ce^−cd, and all polynomial moments of S and f on the tail are exponentially small (possibly changed c). Constants in O and e^−cd below are uniform in φ∈[φ_0,1].

Let T_{φ,d} be the trace of P_{φ,d} on B_d: sample the original chain until its first visit to B_d at a strictly positive time. This is purely a proof device, not the sampler modification being advocated. The trace is well-defined ν-a.e. by recurrence on B (stationary positive measure and irreducible Gaussian RWM), reversible for ν by path reversal. Its right gap is ≥ the right gap of P. Proof for bounded functions h on B: extend by H=h on B and H(x)=E_x h(X_{τ_B}) on B^c (τ_B first hit), so H=PH on B^c. On B, PH=Th. Consequently E_P(H,H)=Q(B) E_T(h,h), whereas Var_Q H≥Q(B)Var_ν h, by total variance. Apply the full-chain gap and extend by density of bounded functions. Definitions on null exceptional starting states do not affect any laws here.

We need absolute rather than just right contraction. Gaussian RWM P is a positive self-adjoint operator: its off-diagonal reversible quadratic kernel is q(y−x)min(p(x),p(y)), where p is target density and q Gaussian proposal density. Write the minimum as ∫_0^∞1_{p(x)≥t}1_{p(y)≥t}dt; each Gaussian convolution kernel is positive definite by its nonnegative Fourier transform. First check bounded compactly supported test functions and then use L² approximation; the rejection diagonal is also nonnegative. Thus P positive. The trace is positive too: in L²(Q) block notation with projections to B and C=B^c, its return-kernel expansion is P_BB+Σ_{k≥0}P_BC P_CC^k P_CB on B. Each summand is positive as an operator on L²(Q|_B), using positivity of the principal compressions and adjointness of the off-diagonal blocks. For bounded tests the series of integrals converges absolutely by total return probability 1 (sum kernel dominated by Markov trace applied to |h|); density then extends positivity to L². Therefore absolute gap(T)≥c_0/d.

Set K_n=T_{φ_n,d}^d (trace microsteps), ν_n=ν_{φ_n,d}, and use ν_0 initial law. These Markov kernels have uniform stationary centered L² contraction factor at most ρ=(exp(−c_0))<1. They also contract every stationary L^p by Jensen.

The radial approximate eigenfunction transfers to the trace. Indeed couple one P step and the trace first-step continuation. They coincide if the first step remains in B. For fixed p≥1, by Jensen the pth power of ||T f−P f||_{p,ν} is bounded by the first-step exit expectation of |f(X_return)−f(X_1)|^p. On B, |f(X_return)|≤C√d; and the distribution of X_1 under ν is bounded by Q/Q(B) as measures. Thus this error is exponentially small. Multiplying by d does not affect the exponential order, and Section 1 implies

||d(T_{φ,d}−I) f_{φ,d}+κ_φ f_{φ,d}||_{p,ν_{φ,d}}=O(d^−1/2).

Use telescoping of powers and L^p contraction. For d large, 0≤1−κ_φ/d≤1 uniformly, so

||T_{φ,d}^d f_{φ,d}−(1−κ_φ/d)^d f_{φ,d}||_{p,ν}=O(d^−1/2).

Writing r_φ=e^−κ_φ gives the uniform approximate block eigenfunction

||T_{φ,d}^d f_{φ,d}−r_φ f_{φ,d}||_{p,ν}=O(d^−1/2).           (E)

This estimate holds with fixed standard-Gaussian-centered f; the restricted ν mean differs from zero only exponentially.

## 3. Adiabatic marginal control and two-sided operator bounds

All subsequent steps first concern the trace-block chain. Let ε=1−φ_0=10^−6, Δφ=ε/d. The density ratio R_n=dν_{n−1}/dν_n is

R_n(x)= exp(Δφ S/2)/E_{ν_n} exp(Δφ S/2).

It is bounded above by B=exp(2ε), since S≤4d. For every fixed finite p, ||R_n−1||_{p,ν_n}=O(d^−1/2): the exponential as a function of S is Lipschitz with constant ≤(Δφ/2)e^{2ε} on [0,4d], and ||S−d/φ_n||_{p,ν_n}=O(√d). The denominator is at least 1, and subtracting the mean costs at most an additional factor 2.

Let q=ρ√B, so qB=exp(−c_0+3ε)<1 by our explicit constants. The following operator arguments are uniform in n,d. For i≤j, define the backward expectation U_{i,j}=K_{i+1}⋯K_j, mapping functions on state at j to functions on state at i, with U_{i,i}=I. Their forward density adjoints S_{i,j} are relative to ν_i and ν_j. A single forward step is S_{n−1,n}h=K_n(R_n h) by reversibility. It preserves the ν-integral. On centered h,

||S_{n−1,n}h||_{2,ν_n} ≤ ρ||R_n h||_{2,ν_n} ≤ q||h||_{2,ν_{n−1}}.

For all h, ||S_{n−1,n}h||_∞≤B||h||_∞. Write Π_i for mean projection under ν_i. For m=j−i, S_{i,j}(I−Π_i) has L² norm ≤q^m and L∞ norm ≤2 B^m. Riesz–Thorin between L² and L∞ (different finite measure spaces allowed) gives L⁴ norm ≤√2(qB)^{m/2}. Thus the forward centered density evolution is summably contracting in L⁴.

For the backward evolution define the quotient seminorm ||h||_{2/const,ν} = inf_c||h−c||_{2,ν}. Using density ratio upper bound to change measures, and then stationary centered L² contraction, yields

||K_n h||_{2/const,ν_{n−1}}≤√B||K_n h−ν_n h||_{2,ν_n}≤q||h||_{2/const,ν_n}.

Since constants are preserved, (I−Π_i)U_{i,j} has L² norm at most q^m and L∞ norm at most 2. Thus for every fixed p≥2 its L^p norm is at most 2^{1−2/p}q^{2m/p}. Only p=2 and p=8 are required below.

Marginal density tracking: let μ_j^{(i)} be the law at j of trace chain started at ν_i, and h_j^{(i)}=dμ_j^{(i)}/dν_j. For i<j,

h_j^{(i)}−1=Σ_{k=i+1}^j S_{k,j} e_k,   e_k=K_k(R_k−1).

Each e_k has mean zero and L⁴ norm O(d^−1/2) by Jensen and ratio estimate. Sum the geometric bound for S on centered functions. Therefore uniformly for all i≤j,

||h_j^{(i)}−1||_{4,ν_j}=O(d^−1/2).                         (M)

In particular actual trace marginal h_j=h_j^{(0)} has uniformly bounded L⁴ norm. All fixed moments of f_j=f_{φ_j,d} under any μ_j^{(i)} are uniformly bounded by Hölder and the corresponding ν_j moments. Also E_{μ_j} f_j=O(d^−1/2), since ν_j mean is exponentially small.

## 4. Local covariances and the variance integral

Let W_j=f_j(X_j)−E_{μ_j} f_j for the trace chain. For any i≤j,

Cov(f_i(X_i),f_j(X_j)) = ∫ h_i (f_i−E f_i) U_{i,j} f_j dν_i.

We may subtract ν_i(U_{i,j} f_j) from its last factor. Hölder gives uniform bound on ||h_i(f_i−E f_i)||_{2,ν_i}. Backward L² quotient contraction therefore implies

|Cov(f_i(X_i),f_j(X_j))|≤C q^{j−i}.                       (C)

For each fixed h≥0 (lag), uniformly in i with i+h≤d−1,

U_{i,i+h} f_{i+h} = r_{φ_i}^h f_i + O_{L²(ν_i),h}(d^−1/2).     (L)

Proof: (E) holds at each stage n. Changing from ν_n to ν_{n−1} costs ≤√B in L². Also f_n−f_{n−1}=√d(1/φ_{n−1}−1/φ_n)=O(d^−1/2) deterministically; r_φ is continuously differentiable and neighboring φ differ by ε/d. Induction over the fixed h, with bounded operator norms √B for each backward step, yields (L). The errors are uniform in i for fixed h. Using (M) and Holder, covariance in (C) thus equals

(2/φ_i²) r_{φ_i}^h + O_h(d^−1/2)

uniformly, because Var_{μ_i} f_i=2/φ_i²+O(d^−1/2) (gaussian tail adjustment exponentially small; use h_i−1 in L² and f_i² in L²).

Put Z_d=d^−1/2 Σ_{j=0}^{d−1} f_j(X_j). Its variance is d^−1 times the covariance double sum. For each fixed lag h, apply (L) and Riemann sums; the geometric bound (C) allows the infinite lag sum by dominated convergence. Thus

lim Var Z_d = ∫_0^1 (2/φ(u)²)(1+2Σ_{h≥1}e^−κ_{φ(u)}h) du
= ∫_0^1 (2/φ(u)²)coth(κ_{φ(u)}/2) du.

No unproved uniform long-lag diffusion approximation appears here: fixed lags use (E), growing lags are controlled by the published spectral gap transported through the bridge ratios.

## 5. Uniform fourth moment proving genuine weak-limit obstruction

Variance mismatch alone is insufficient without uniform integrability. We give an explicit fourth-moment estimate for the actual trace process.

For 0≤i≤j≤k≤l≤d−1, bound |E W_i W_j W_k W_l| in two ways. First, condition on X_k for the final factor. H=U_{k,l}(f_l−E_{\mu_l} f_l) has mean zero under μ_k. By backward L^8 contraction, ||H−ν_kH||_{8,ν_k}≤C q^{(l−k)/4}. Using density h_k in L², ||H−ν_kH||_{4,μ_k}≤C q^{(l−k)/4}; its μ_k mean is −ν_kH, so ||H||_{4,μ_k} obeys the bound with twice the constant. Hölder with the first three factors, each uniformly L⁴, gives |E W_iW_jW_kW_l|≤C q^{(l−k)/4}.

Second, define at stage j the function J(x)=W_j(x)E_x[W_k(X_k)W_l(X_l)] on the subsequent conditional path (if some indices coincide, the same formula remains valid). Its L²(ν_j) norm is uniformly bounded: by conditional Jensen its squared norm is bounded by E_{ν_j start}[W_j² W_k² W_l²], and Hölder with twelfth stationary moments and the uniformly bounded density in (M) controls this product. Condition at stage i, and subtract the ν_i mean of U_{i,j}J because E W_i=0. Then our backward L² contraction and ||h_i W_i||₂≤C imply |E W_i W_j W_k W_l|≤C q^{j−i}.

Combining, there is θ=q^{1/4}<1 such that each quadruple moment in absolute value is ≤C θ^{max(j−i,l−k)}. Sum over ordered quadruples. The two outer gaps a=j−i and b=l−k have finite total Σ_{a,b≥0} θ^{max(a,b)}. For each such pair there are at most d² ways to choose i and the middle gap k−j. Including at most 4! permutations gives E(Σ_j W_j)^4≤C' d². Hence the centered Z_d has bounded fourth moments; its mean is O(1) by (M), so the uncentered fourth moments are also bounded. This argument uses no assumed CLT.

The source Eq(34) equals −Z_d/2−(1/2)(1/φ_0−1) exactly, by telescoping the deterministic difference between φ_n and φ_{n−1}. Thus variance is one quarter of the Z_d variance, and its fourth moments are bounded.

## 6. Transfer exactly to original, non-trace, RWM chain

Couple the original initial law Q_{φ_0,d} to its restriction ν_0, with failure probability Q_{φ_0,d}(B_d^c)≤e^−cd. At each subsequent microstep, use the same first proposed-and-accepted RWM move for the original and trace chains. On a first move outside B_d, complete the trace transition by simulating until return, and mark the coupling failed. Until then actual chains agree on every microstep.

At a bridge n, the trace chain entering it has density R_n h_{n−1} relative to ν_n, bounded L² norm by √B ||h_{n−1}||₂. Subsequent trace microsteps preserve ν_n and contract L², so the norm stays bounded uniformly. Under ν_n, one original RWM move exits B_d with probability at most Q_{φ_n,d}(B_d^c)/Q_{φ_n,d}(B_d) by stationarity. Its conditional exit-probability function has L² norm at most the square root of that number (bounded by 1). Cauchy–Schwarz bounds the actual trace arrival exit risk at each microstep by Ce^−cd with changed c. Union bound over d² attempts plus initial failure yields probability of any divergence ≤C d²e^−cd.

This already transfers weak-limit statements. It also transfers the claimed variance and moment limits. In the original chain for each of the d² independent Gaussian proposals, the accepted displacement has norm bounded by ||Z||/√d; hence pathwise max ||X||≤||X_0||+(1/√d)Σ_{a=1}^{d²}||Z_a||, regardless of acceptance. Minkowski gives O(d²) bound on its L^p norm for each fixed p, so max S has L^p norm O(d⁴). The Eq(34) statistic is bounded by (max S+2d)/2 in absolute value, thus its L^p norm is polynomial in d. For the trace statistic the deterministic bound is O(d). On the exponentially rare coupling failure, Hölder now gives o(1) difference in first, second, and fourth moments. Therefore the original actual sampler has the same variance limit and bounded fourth moments as the trace proof. In particular V_R is the unmodified-source-chain variance limit, not merely a conditioned-chain result.

## 7. The independent OU surrogate variance

For the proposed independent scalar product diffusion, each coordinate is exactly a time-inhomogeneous Gaussian AR(1) chain:

Y_{n,j}=α_n Y_{n−1,j}+√((1−α_n²)/φ_n) Z_{n,j},
α_n=exp(−a_{φ_n}φ_n/2),

with mutually independent innovations and independent initial N(0,1/φ_0) coordinates. Let v_n=Var Y_{n,j}. Then v_n=α_n² v_{n−1}+(1−α_n²)/φ_n, v_0=1/φ_0. Since sup α_n²<1, geometric recursion and adjacent equilibrium-variance change O(1/d) give v_n=1/φ_n+O(1/d) uniformly. For i≤j,

Cov(Y_{i,1}²,Y_{j,1}²)=2 v_i² ∏_{k=i+1}^j α_k²,

by Wick's identity for centered Gaussian pair. Consequently, for f_i^*=(Σ_j Y_{i,j}²−d/φ_i)/√d, the covariance is exactly the same expression (sum of d independent coordinate pairs divided by d). For fixed lag h this tends uniformly to 2φ_i^−2 exp(−a_{φ_i}φ_i h), and for all lags has a uniform geometric bound. Summing as in Section 4 proves the displayed V_* after the source factor 1/4. The mean is O(1): E f_i^*=√d(v_i−1/φ_i)=O(d^−1/2). Its centered Eq(34) statistic is a quadratic form in a finite centered Gaussian vector. After diagonalization a centered quadratic form is Σ λ_j(G_j²−1) for independent standard G_j, for which E U⁴≤15 (Var U)² (expand fourth moments, E(G²−1)²=2, E(G²−1)⁴=60). Bounded variance and mean therefore give bounded fourth moments for W_d^* as well.

For completeness the product scalar kernels satisfy source main regularity conditions, rather than only satisfying an abstract diffusion formula: α_φ, variance parameter (1−α_φ²)/φ, and their derivatives are bounded, variance parameter uniformly positive and α_φ uniformly<1 on [φ_0,1]. Gaussian densities yield uniform compact-set one-step minorization. For V(x)=exp(ηx²) with sufficiently small η>0, the Gaussian moment identity K_φ V(x)=(1−2ησ_φ²)^−1/2 exp(ηα_φ²x²/(1−2ησ_φ²)) gives uniformly strict quadratic exponent contraction, hence drift K_φ V≤λ V+b 1_C, λ<1, and finite initial V moment. Differentiating the Gaussian transition density in φ gives density times a polynomial of degree at most two in x,y, with coefficients bounded on φ interval. Integrating its absolute value times V(y) against dy and using the same strict exponent contraction bounds this derivative's V-weighted operator norm uniformly. Thus the source Lipschitz-in-φ condition holds. The log-density −x²/2 is upper bounded and belongs to L_{V^r} for every r>0. We do not rely on source's mean centering convention in their CLT: our variance mismatch survives arbitrary deterministic centering.

## 8. Conclusion

κ_φ<φ a_φ pointwise, and coth is strictly decreasing on (0,∞). Thus V_R>V_* (continuous strictly positive difference on compact φ interval). If the two Eq(34) sequences were to converge weakly to the same distribution, uniform bounded fourth moments would force convergence of the first and second moments of each to the corresponding common finite moments, and consequently identical variance limits. This contradicts the strict inequality. The equivalent stronger coupling proposed in the source cannot hold.

The substantive answer is to Eq(34)'s replacement-of-kernels conjecture for a genuinely regular Gaussian target, not a technical boundary point, and not a refutation of the paper's proved product-kernel results. The actual RWM may still yield a stable ESS (indeed a finite limiting variance is consistent with that), and no broader stability conjecture or full RWM CLT is claimed. The exact limiting variance is correction to using independent coordinate limits for an aggregate statistic.

## Related Work and Scope

The scalar coordinate limit is classical: [Roberts–Gelman–Gilks (1997)](https://doi.org/10.1214/aoap/1034625254) and [Mattingly–Pillai–Stuart (2012)](https://doi.org/10.1214/10-AAP754). The deterministic Gaussian second-moment relaxation rate above is already present in [Jourdain–Lelièvre–Miasojedow](https://arxiv.org/pdf/1212.5517#page=10), Eq. (20) of Lemma 1 and Eq. (30) of Remark 3 (after rescaling the proposal). It is not a new deterministic rate; the stationary approximate eigenfunction, adiabatic variance, and rigorous non-equivalence are distinct. [Sherlock–Roberts (2009)](https://doi.org/10.3150/08-BEJ176) studies related radial scaling. The quantitative spectral gap used here is the published [Andrieu–Lee–Power–Wang theorem](https://doi.org/10.1214/24-AAP2058), not a new gap estimate. The related [Beskos–Crisan–Jasra–Whiteley (2014)](https://doi.org/10.1239/aap/1396360114) and [Andrieu–Ridgway–Whiteley](https://arxiv.org/abs/1612.07583) address independent-product SMC and inhomogeneous diffusion fluctuation estimates respectively. No claim is made against these results. In particular no full RWM CLT or failure of broad SMC stability is asserted.

## AI Usage and Reviewers

Research led by OpenAI Dot. Independent OpenAI Dot review checked the exact primary statement, core mathematics and scoped priority. No human or proof-assistant verification is claimed.
