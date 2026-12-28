# The stationary-increment threshold in scale-invariant shot noise (2000)

**Status:** Sharp stationary-increment criterion and counterexample to the universal expectation, with independent mathematical, source and scoped-priority review passed. One original historical question. No human or proof-assistant verification claimed.

## 1. Primary historical question and precise model

Jaume Masoliver, Miquel Montero, Alan McKane, *Integrated random processes exhibiting long tails, finite moments and 1/f spectra*, arXiv:cond-mat/0007468v1 (2000), §VIII p12, https://arxiv.org/pdf/cond-mat/0007468v1#page=12. Published as *Integrated random processes exhibiting long tails, finite moments, and power-law spectra*, Physical Review E 64, 011110 (25 June 2001), DOI10.1103/PhysRevE.64.011110. Direct author institutional final PDF https://diposit.ub.edu/server/api/core/bitstreams/d14b00aa-b97b-4b9c-abe5-d8c593d50745/content#page=8.

The closing §VIII explicitly asks whether the increment process becomes stationary as initiation is moved to the infinite past. The original v1 has an inconsistent sign in the endpoint notation; the published final p011110-8 correctly writes t_0→−∞, with Z(τ,t−t_0)=X(t−t_0+τ)−X(t−t_0), t>t_0. We address that precise corrected limit at fixed lag τ>0. The closing separate proposed application is not counted.

Source's scale-invariant model is determined by v1 Eqs(20)–(27), final Eqs(21)–(28). In scale z>0 the jump rate is b z^(−α) and amplitude z times a symmetric density h of mean zero and variance one; the unit-scale causal pulse is φ, with φ(v)=0 for v<0. We interpret the model by the standard compensated marked Poisson integral giving exactly the source characteristic functions, rather than a problematic literal Lebesgue integral of uncountably many pointwise-independent random processes. Let b>0, α>0, and let N be a Poisson random measure on z>0, s∈R, a∈R of intensity

ν(dz,ds,da)= b z^(−1−α) dz ds h(a) da.

Write M=N−ν for the compensated measure on integrable kernels (L² initially). The process initiated at 0 is

X(T)=∫ z a φ(b z^(−α)(T−s)) 1_{s≥0} M(dz,ds,da), T≥0.

For finite-time L², E X(T)=0 and its log characteristic function is

∫_0∞ b z^(−1−α)dz ∫_0^T [ hhat(ω z φ(b z^(−α)t'))−1 ]dt'.

This equals source v1 Eq(26)/final Eq(27); joint two-time functions agree with v1 Eq(27)/final Eq(28) by independent increments of N, splitting s≤t1 and s>t1. Thus the representation does not change the stated stochastic model. For symmetric marks, the linear compensation term vanishes after mark integration. We assume h is a symmetric density with unit second moment; stronger source examples (Gaussian, all cumulants finite) are included. No model about finance is used, only the abstract stochastic process.

## 2. The exact general increment criterion

Assume a measurable causal φ for which each finite-time X(T) is defined by the preceding L² integral. For fixed lag τ>0 define Z_T(τ)=X(T+τ)−X(T). Put δ(z)=bτ z^(−α) and

F_τ(z,v)=z[φ(v+δ(z))−φ(v)].

Changing the time coordinate v=b z^(−α)(T−s) in the characteristic exponent of Z_T, ds=z^α dv/b and the measure in (z,v) becomes dz dv/z. Therefore

−log E exp(iξZ_T(τ))
 = ∫_0∞ dz/z ∫_{−δ(z)}^{bT z^(−α)} [1−hhat(ξ F_τ(z,v))] dv.       (A)

Since h is a symmetric nondegenerate density with variance one, its characteristic function is real and 1−hhat(u) is nonnegative. It satisfies

c min(1,u²) ≤ 1−hhat(u) ≤ C min(1,u²)                              (B)

for constants c,C>0. Proof: at zero, Taylor expansion using dominated convergence (bounded by second moment) gives (1−hhat(u))/u²→1/2; at every u≠0, E cos(ua)<1 since h is a density and the set of a with cos(ua)=1 is countable; at infinity hhat(u)→0 by Riemann–Lebesgue. Continuity and compactness give the two-sided bound. (For standard Gaussian marks, (B) immediately follows from 1−e^(−u²/2).)

Define the deterministic integrability functional

I_τ = ∫_0∞ dz/z ∫_R min(1,F_τ(z,v)²) dv.                         (C)

The integrand is zero for v<−δ(z). The time domain in (A) increases to that of (C) as T→∞. For every fixed ξ≠0, min(1,ξ²F²) and min(1,F²) differ by factors bounded above and below by positive constants depending on ξ. Monotone convergence and (B) show:

* If I_τ=∞, E exp(iξZ_T(τ))→0 for every ξ≠0, while at ξ=0 the characteristic function equals1. Thus there is no weakly convergent subsequence with T→∞ and no tight limiting family. This conclusion is stronger than divergent variance, and does not rely on uniform integrability.
* If I_τ<∞, the limiting exponent is (A) with upper endpoint infinity. It is continuous at ξ=0 by dominated convergence: for |ξ|≤1 use (B) and bound by C min(1,F²). Lévy's continuity theorem yields weak convergence.

This is also exactly a finite-dimensional stationary-increment criterion. First, replacing τ by cτ, c>0, and z by c^(1/α)z leaves δ unchanged and scales F by c^(1/α); dz/z unchanged. Thus finiteness for one positive τ is equivalent to all positive lags. For increments on finitely many time intervals [t_j,t_j+τ_j] use a realization of the same process initiated at −T on the whole line and the kernels z a[φ(b z^-α(t_j+τ_j−s))−φ(b z^-α(t_j−s))]1_{s≥−T}; all time endpoints fixed. By min(1,|sum u_j|²)≤m Σ_j min(1,|u_j|²), with constants for any coefficients, the characteristic exponent of a finite linear combination is integrable over the untruncated domain when I_τ finite. Translation of s preserves ν; each full-line marginal integral bound is exactly (C) by the same coordinate change. Dominated convergence for these finite combinations and continuity at the zero vector yields convergence of every joint law. The limits are consistent and invariant under common translation of all t_j because Lebesgue ds is translation invariant. Hence they define a strictly stationary increment process (for each lag), or an anchored process with stationary increments. This argument only needs characteristic functions and the usual Poisson-integrability condition for symmetric integrals, not the existence of second moments of the infinite-past limit. The universal criterion (C) is a source-specific application of classical symmetric Poisson/Lévy integral criteria (Rajput–Rosiński 1989); the particular threshold and endpoint asymptotics below are independent derivations.

## 3. Sharp threshold for H¹ pulses

Suppose now that φ is nonzero, causal, and belongs to H¹(R)=W^{1,2}(R), with each finite-time X(T) square integrable as above. Write D_uφ(v)=φ(v+u)−φ(v). Then the exact L² full-line increment energy is

J_τ = ∫_0∞ z dz ∫_R |D_{bτz^-α}φ(v)|² dv
    = (bτ)^(2/α)/α ∫_0∞ u^(−1−2/α) ||D_uφ||²_2 du.              (D)

The change of variables u=bτ z^−α gives z dz=−(bτ)^(2/α)u^(−1−2/α)du/α. For α>1, large u integrability follows from ||D_uφ||₂≤2||φ||₂; small u from ||D_uφ||₂≤u||φ'||₂. Indeed near zero the integrable power is u^(1−2/α)>u^−1 in exponent. Thus J_τ<∞, I_τ≤J_τ, and all translated increments converge in L² under the natural full-line coupling. The full-line variance is exactly J_τ (unit mark variance), is nonzero for each τ>0, and scales as τ^(2/α). The nondegenerate anchored limiting process is self-similar of exponent 1/α: scaling all times by c, s↦cs and z↦c^(1/α)z preserve the intensity b z^(−1−α)dz ds and multiply the integrated kernels by c^(1/α). This holds for both finite-duration X and the full-line difference integrals.

For α≤1, divergent variance alone does not suffice, so prove I_τ infinite. The H¹ difference quotient D_uφ/u→φ' in L² as u↓0 (fundamental theorem for weak derivative and continuity of translations). Nonzero φ∈H¹(R) cannot have φ'=0 a.e. because then φ is constant and in L². Choose a>0 and a set E of finite positive Lebesgue measure on which |φ'|≥2a. For all sufficiently small u, by Chebyshev and L² convergence there is a subset E_u of E with measure at least |E|/2 on which |D_uφ|≥a u. In (C), take z sufficiently large so u=δ(z) is small. On those v∈E_{δ(z)},

|F_τ(z,v)|≥a z δ(z)=a bτ z^(1−α).

For α≤1, z≥1 this is bounded below by the positive constant a bτ. Thus the inner integral in (C) is bounded below uniformly by (|E|/2)min(1,(a bτ)²)>0 for all sufficiently large z. The logarithmic dz/z measure diverges. By (A)–(C), no tight weak limit exists even for a single fixed increment. This proves an exact iff α>1 for the entire indicated H¹ pulse class. Step jumps are outside H¹ and need not obey the same threshold: the pure Heaviside source case is the stable Lévy process as the authors already proved. The general criterion (C) covers such possible exceptions when finite-time integrals are defined; here finite-time L² is imposed for the rigorous match and no claim about every infinite-variance pulse is made.

## 4. Explicit counterexample inside source's finite-cumulant and spectral-integral assumptions

Choose standard Gaussian marks and

φ(v)=v²/(1+v)^4 for v>0, and 0 for v≤0.

This is causal, nonnegative, nonzero, in H¹(R), C¹ with bounded derivative, integrable, behaves as v² at zero and v^−2 at infinity. Its right derivative is φ'(v)=2v(1−v)/(1+v)^5. Take α=3/4, b>0 arbitrary. The source v1 Eq(36)/final Eq(37) gives each even cumulant via a positive multiple of ∫_0∞ φ(v)^(2n) v^(−2n/α)dv. All are finite: at zero exponent 2n(2−1/α)=4n/3>−1; at infinity exponent −2n(2+1/α) is less than −1. Equivalently, the finite-time variance from Poisson isometry is precisely

E X(T)² = (bT)^(2/α)/2 ∫_0∞ φ(v)² v^(−2/α) dv,                 (E)

by integrating z over 0<z≤(bT/v)^(1/α) after the change v=b z^-α(T−s). This proves existence of each finite-time integral. Each finite-time deterministic mark coefficient zφ(bz^-α(T−s)), 0≤s≤T, is bounded: for z small use ||φ||∞, and for large z use C_T z^(1−2α)→0. Gaussian exponential formula, boundedness of the coefficient, and (E) give all exponential moments, since e^(u²K²/2)−1≤C(u,T)K² for |K| bounded. Thus no missing high moment condition. Source explicitly allows α>1/β for integrable pulses (v1 p8/final p011110-6); β=2 and α=3/4 meet it strictly.

For completeness even the source's formal spectral coefficient integral (v1 Eq47/final Eq46) is finite: the pulse is L¹, and from two integrations by parts across v=0 using φ(0+)=φ'(0+)=0, followed by a third on (0,∞) (φ'' has a finite right limit and φ''' is integrable), its Fourier transform is O(|ξ|^−3) at high frequency. It is bounded near zero. Therefore ∫_0∞ ξ^(2/α)|φhat(ξ)|²dξ<∞ since 2/α−6=−10/3<−1. This only certifies the source's displayed coefficient integral, not a claim that the nonstationary process itself has ordinary stationary power spectral density. The proof uses the exact two-time characteristic exponent rather than the covariance formulas.

Yet by section 3, Z_T(τ) has no tight limiting law for any τ>0. Thus the original universal belief in stationary increments when initiated in the infinite past is refuted even with the desired finite-time moment and pulse properties. Sections 2–3 characterize the actual condition and not merely this example.

## 5. Critical α=1 Gaussian scaling (smooth pulse class)

For an additional quantitative answer on the same model, suppose in addition φ is causal C¹, in H¹ with bounded derivative and |φ'(v)|≤C v^(β−1) for 0<v≤1, β>1/2. For the argument we may take β≥1 (bounded derivative assumed anyway); the explicit pulse above has β=2. Assume finite-time L² existence, which follows here from β>1/2, causality and H¹. Let α=1 and k=bτ. By (A) and the isometry,

V_T=Var Z_T(τ)=∫_0∞ dz/z A(z,T),
A(z,T)= z² ∫_{−k/z}^{bT/z} |D_{k/z}φ(v)|² dv.

We show V_T/log T→k²||φ'||²₂. For z≥1, A(z,T)≤k²||φ'||²₂ by the H¹ difference quotient inequality. For z≤1, integrate z dz times ≤4||φ||²₂, giving a bounded total. For z≥b(T+τ) (T large), the arguments v,v+k/z are in (−1,1] and both nonpositive sides are zero. By the local derivative estimate and Cauchy–Schwarz in the shift integral,

∫_{−k/z}^{bT/z}|D_{k/z}φ(v)|²dv
≤ (k/z)² ∫_0^{b(T+τ)/z} |φ'(v)|²dv
≤ C (k/z)² [b(T+τ)/z]^(2β−1).

Multiplying by z² and integrating dz/z gives a uniformly bounded tail since β>1/2. The middle region [1,b(T+τ)] gives the upper limit coefficient k²||φ'||². For the lower limit, fix M>0. For z in [R,bT/M] and R sufficiently large, by L² convergence D_{k/z}φ/(k/z)→φ' the inner domain contains [0,M], and A(z,T)≥k²(∫_0^M φ'^2−η) for any η>0 uniformly z≥R. Length of the interval in log measure is log T+O(1). First T→∞, then M→∞ and η→0 gives exact coefficient.

Moreover |F_τ(z,v)|≤k||φ'||∞ globally when α=1. In (A), put ξ=θ/√log T. The small-u expansion 1−hhat(u)=u²/2+o(u²) holds uniformly for all arguments because the coefficient is bounded. The exponent tends to θ²k²||φ'||²₂/2 by the preceding variance limit. Consequently

Z_T(τ)/√log T ⇒ N(0,b²τ²||φ'||²₂).

This holds for any symmetric unit-variance density, not only Gaussian marks. It is specifically the original finite-age process with no large-scale truncation in z. For the explicit rational pulse, ||φ'||²=4[B(3,7)−2B(4,6)+B(5,5)]=2/315, so the coefficient is 2b²τ²/315.

## 6. Subcritical α<1 power normalization and derivative limit

Assume the same smooth pulse with local derivative estimate and α∈(0,1), α(2β+1)>2, sufficing for finite-time L². (In particular β=2, α=3/4.) Use the original initiated-at-zero representation and causal C¹ extension. The derivative coefficient in the Poisson integral is

g_t(z,s)=b z^(1−α) φ'(b z^-α(t−s)) 1_{s≥0}.

For each t in a compact interval [t_−,t_+]⊂(0,∞), its squared L² norm with mark variance1 is

b² ∫_0∞ z^(1−2α) dz ∫_0^{b t/z^α} |φ'(v)|² dv.

For z≤1 this is integrable, using ||φ'||² and α<1. For z sufficiently large, local behavior gives the bound C z^(1−α(2β+1)), integrable by the stated inequality. Both tail bounds are uniform on the compact time interval. On any intermediate z interval, s is bounded by t_+, and the derivative is continuous and locally bounded, so dominated convergence proves t↦g_t is continuous in L². Therefore the original coefficient is differentiable in this L² space, by the fundamental theorem of calculus and these bounds (or integrate continuous L² derivative). Poisson isometry transfers to mean-square differentiability of X(t), with derivative X'(t)=∫ a g_t dM. Its variance at t=1 is strictly positive by nonzero φ', since some positive-measure v interval and suitable z admit v∈(0,b/z^α).

The exact self-similarity of X(t) follows by intensity-preserving dilation stated in section3 and is valid for joint laws (not merely the source's one-time scaling assertion). For fixed τ>0,

T^(1−1/α) Z_T(τ) =_law T[X(1+τ/T)−X(1)] ⇒ τ X'(1).

The convergence of the right-hand side is mean-square on the reference probability space by differentiability, hence also the second moments of the scaled variable converge. Thus Var Z_T is asymptotic to τ² Var X'(1) T^(2/α−2). No claim that the unscaled limit exists: (C) already rules out tightness.

For the explicit rational pulse and Gaussian marks one can also prove |Z_T(τ)|→∞ in probability. Indeed X'(1) has no atom at zero. Condition on the unmarked (z,s) Poisson points: independent normal marks give conditional centered Gaussian law with variance sum g_1². This sum is finite almost surely by its finite expectation (isometry). It is positive almost surely: choose a positive-length interval of v>0 on which φ'≠0, take sufficiently small z so integral v∈(0,b/z^α) includes this interval; the intensity of such (z,s) is ∫ dz/z times the v-length, infinite at z→0. Thus at least one such atom almost surely. The conditional Gaussian has positive variance. The conditional sum is well-defined by the sum-of-variances argument and agrees with the L² integral (use sigma-finite truncations). Since τ X'(1) is nonatomic at zero and the power scaling tends to zero, Portmanteau gives P(|Z_T|≤M)→0 for each fixed M. The analogous divergence in probability at α=1 follows from the critical nondegenerate Gaussian scaled limit.

## 7. Relation to previous work and scope

The deterministic integrability criterion for symmetric independently scattered infinitely divisible integrals is standard: [Rajput and Rosiński (1989), Theorem 2.7](https://doi.org/10.1007/BF00339998). The source-specific characteristic function and criterion specialize that theorem. The Sobolev difference-quotient energy and scale invariance are classical ingredients. [Cioczek-Georges and Mandelbrot (1995)](https://doi.org/10.1016/0304-4149(95)00046-1), [their 1996 alternative micropulse construction](https://doi.org/10.1016/S0304-4149(96)00089-0), and [Pang and Taqqu (2019)](https://doi.org/10.1002/hf2.10028) use different amplitude/intensity scaling regimes, not the fixed source's infinite-past limit. The source's Heaviside pulse example already gives stable Lévy increments and lies outside the nonzero (H¹) class. We claim the exact stationarity threshold within the stated class, not novelty for Poisson pulse constructions or general necessary bounds for self-similar stationary-increment processes.

## AI Usage and Reviewers

Research led by OpenAI Dot. Independent OpenAI Dot review checked the exact primary statement, integrability criterion, threshold, explicit example, endpoint fluctuation proofs and scoped priority. No human or proof-assistant verification is claimed.
