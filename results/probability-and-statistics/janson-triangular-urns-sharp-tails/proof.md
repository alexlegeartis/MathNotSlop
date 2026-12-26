# Sharp Tail Laws for Triangular Urn Limits

Original question: [Janson 2005 Problem 1.15](https://www2.math.uu.se/~svantejs/papers/sj169.pdf#page=8). This is a constructive and sharp quantitative answer, not a uniquely complete closed-form classification.

## Notation and theorem
Replacement matrix [[α,0],[γ,δ]], δ>0,γ>0,x0≥0,y0>0, p=α/δ>1/2, a=x0/α,b=y0/δ,c=γ/α. Define U=Z/α. Let V~Gamma(b,1), A~Gamma(a,1) independent, A=0 if a=0, and let (T_j,G_j) be unit-intensity PPP on (0,∞) with independent Gamma(c,1) marks; independent of V,A. K_p(v)=v^(1−p)/(1−p) for p≠1, log v for p=1.

(a) Exact all-parameter construction, conditional on V=v:
U = v^(−p) A + lim_{R→∞}[Σ_{v≤T_j≤R} G_j T_j^(−p) − c K_p(R)].
Equivalently U=v^(−p)A − c K_p(v) + compensated marked Poisson integral on [v,∞). Conditional a.s. and L² limit of the compensated part. If p>1, ordinary positive sum, since c K_p(R)→0; if p<1 and p=1 compensation power and logarithmic, respectively. If R=max(V,M) for fixed M>0, truncation U_R (same expression finite sum with drift −c K_p(R)) obeys exact conditional mean-zero error and
E[(U−U_R)^2 | V] = c(c+1) R^(1−2p)/(2p−1) ≤ c(c+1) M^(1−2p)/(2p−1).
This bounds unconditional squared-error difference even if U has infinite variance. Finite sampling: sample V,A, N~Poisson(R−V), independent uniform point locations in [V,R] and Gamma marks, then explicit U_R. Conditional density of Lévy measure of U is
a e^(−v^p x)/x + Γ(c+1/p, xv^p)/(p Γ(c) x^(1+1/p)), x>0.
It is an equivalent incomplete-gamma form of already-known Thm8.1, not a new ID classification.

(b) Sharp exact right tail. If a>0, with κ=b/p,
P(U>x) ~ D x^(−κ), D=Γ(a+κ)/(Γ(a) Γ(b+1)).
If a=0, replace a by c and b by b+1 in the formula. Thus all positive absolute moments exist iff order <κ (with adjusted κ if a=0), and no ambiguity at boundary. Negative part has all moments; source first/second criteria recovered. For Z multiply constant by α^κ. W formulas in Theorem1.3 are:
- 1/2<p<1: W=−[δ(δ−α)^(1+p)/(α(δ−α+γ)^(1+p))] Z.
- p=1: W=(α²/γ²)[γ log(γ/α)+γ−α−Z].
- p>1: W=δU^(−1/p)>0. Accordingly in p≤1, W left tail follows power law with explicit affine scale; p>1 small positive W satisfies P(W<w)~D(w/δ)^(pκ) as w↓0. Original gamma/balanced special cases are credited and not new.

(c) Sharp Laplace asymptotic, all p>1/2:
E exp(−s U) ~ C s^η exp(Ψ_p(s)) as s→∞, where d=1+pc, η=(bc−a)/d, C=d^((b+pa)/d−1) Γ((b+pa)/d)/Γ(b), and source stable exponent Ψ_p(s)=−Γ(c+1/p)Γ(1−1/p)s^(1/p)/Γ(c) for p≠1; p=1: Ψ_1(s)=c s log s + c[ψ(c+1)−ψ(2)] s. Here ψ is digamma. The stable exponential factor from source Lemma8.3 is prior; the polynomial prefactor and constant depend on full initial state. For a=c,b=1, C=1,η=0; exactly stable law (source Thm8.6). No assertion density is elementary; this is a constructive distribution and two-sided sharp transform/tail descriptions.

## Proof
### 1. Series from original exact conditional transform
Write m_p(v)=v^(−p)a−c K_p(v). The source Theorem8.1 explicitly gives conditional law of Z mixed over gamma v; its characteristic transform (equivalently directly combine (8.1), (7.5),(7.6)) is
E exp(iθ U)|v = (1−iθ v^(−p))^(−a) × exp{−iθ c K_p(v)+∫_v^∞[(1−iθ u^(−p))^(−c)−1−iθ c u^(−p)]du}.
Compensated PPP integral with independent Gamma(c,1) marks has exactly this exponential factor after constant shift; convergence conditional on v follows L² finite jump variance ∫_v∞u^(−2p) E G² du=c(c+1)v^(1−2p)/(2p−1), martingale convergence in upper cutoff R. This proves series by unique characteristic functions of conditional mixture. Equivalently use original explicit Lévy measure and mean, which already proves ID description. Integrate the pushforward mark density using t=x u^p to obtain Γ(c+1/p,xv^p)/(p Γ(c)x^(1+1/p)); initial gamma contributes a exp(−v^p x)/x. The stated error is the independent compensated tail over (R,∞) conditional on V. Its variance calculation is direct PPP isometry; conditional mean 0. For W p≤1 affine, error transfers exactly scaled. For p>1 the approximation U_R>0 because −cK_p(R)= c R^(1−p)/(p−1)>0. W_R=δU_R^(−1/p)→W in probability (U>0 a.s. by positive PPP sum). To give certified CDF bands at any w>0, put z=(δ/w)^p. For ε>0 and E_M=c(c+1)M^(1−2p)/(2p−1), P(U_R≥z+ε)−E_M/ε² ≤P(W≤w)≤P(U_R≥z−ε)+E_M/ε². Analogous bands for Z and affine W, valid regardless of U's moments. No Monte Carlo for proof.

### 2. Unconditional right-tail proof (not conditional heuristic)
For a>0 let B0=V^(−p)A and R0=U−B0. On {V<1},
R0 = Σ_{V≤T≤1} G T^(−p) + C0,
where C0=∫_1∞G u^(−p)(N−intensity) − c K_p(1). This is an exact cancellation of drift; K_p(R)−K_p(v)=∫_v^R u^(−p)du. The C0 term has two-sided exponential moments for sufficiently small |θ| because Gamma mgf analytic for |θ|<1 and ∫_1∞u^(−2p)<∞; constant finite for every p≠1, and K_1(1)=0. Thus no divergent negative or positive drift as v↓0 is ignored, including p=1 and p>1.

On {V≥1}, R0=compensated tail from v to∞−cK_p(v). For fixed sufficiently small |θ|, centered tail mgf is uniformly bounded in v≥1 by exp(Cθ ∫_1∞u^(−2p)du). Drift |K_p(v)| grows at most polynomial or logarithmic and V has all finite power moments. Hence this region contributes finite absolute moments of every positive order to R0.

For V<1 choose q with b/p<q<(b+1)/p. Let N_1 count all PPP points in (0,1] and S=Σ_{V≤T≤1} G T^(−p). For q≤1 use subadditivity, and for q>1 Hölder: S^q≤ (1+N_1)^((q−1)_+) Σ_{T≤1} 1_{V≤T} G^q T^(−pq). By Campbell–Mecke (insert one point, N_1 becomes N_1+1) and independent V, marks,
E S^q ≤ E[(2+Poisson(1))^((q−1)_+)] E G^q ∫_0^1 P(V≤u) u^(−pq)du < ∞
because Gamma CDF ≤u^b/Γ(b+1), pq<b+1. Therefore E|R0|^q<∞ unconditionally covering all V, and P(|R0|>εx)=O(x^(−q))=o(x^(−b/p)).
Meanwhile P(B0>x)=E F_V((A/x)^(1/p)); as t↓0, F_V(t)~t^b/Γ(b+1), and F_V(t)≤t^b/Γ(b+1) all t, so dominated convergence with finite E A^(b/p) yields x^(b/p)P(B0>x)→D. Sandwich P(B0>(1+ε)x)−P(|R0|>εx)≤P(U>x)≤P(B0>(1−ε)x)+P(|R0|>εx), let x→∞ then ε↓0. For a=0 use first-draw shift (source around p422 Thm1.8): first white deterministic, process becomes initial x0'=γ,y0'=y0+δ one draw later. Each normalization in Thm1.3(iii)–(v) is unchanged in limit by finite shift, hence same W and invertible W↔Z under α,γ,δ>0, all p. Or directly use V+Exp(1) first PPP arrival, Gamma(b+1,1) and independent mark. This reduces a=0 to positive a=c,b'=b+1. Entire negative tail has finite moments: from same decomposition B0≥0, S≥0, negative part for v<1 bounded by C0_− (all moments); for v≥1 the previous uniform centered-tail estimate and drift moments suffice. Exact power tail gives positive moment criterion and transformed W tails. This establishes tail uniformly through the random gamma mix.

### 3. Large Laplace asymptotic with exact prefactor
Use source (8.11), or compute by conditional series:
E e^(−sU) = e^(Ψ_p(s))/Γ(b) ∫_0∞ v^(b−1) (1+s v^(−p))^(−a) exp[−J_s(v)] dv,
J_s(v)=∫_0^v(1+s u^(−p))^(−c)du.
Indeed log integrand exponent after gamma e^(−v) absorbed is H_s(v)=c s K_p(v)+∫_v∞[(1+su^(−p))^(−c)−1+c s u^(−p)]du−v. Differentiate H_s'(v)=−(1+s v^(−p))^(−c). The constant H_s(0)=Ψ_p(s) is the original Lemma8.3 (including p=1 logarithmic normalization); limit exists since derivative bounded. Thus no untracked centering. This exact representation is already implied by original (8.11) and transform; novel use is asymptotic as s→∞.

Set d=1+pc, L=s^(c/d), v=Lz. Then
J_s(Lz)=∫_0^z t^(pc)(1+s^(−1/d)t^p)^(−c)dt → z^d/d.
Also s^(a/d)(1+s(Lz)^(−p))^(−a)=z^(pa)(1+s^(−1/d)z^p)^(−a)→z^(pa), bounded by z^(pa). For s≥1 and z≥1, the scaled J integral is ≥ ∫_1^z [t^p/(1+t^p)]^c dt ≥ 2^(−c)(z−1). Thus dominated convergence by function z^(b+pa−1)exp(−2^(−c)(z−1)_+), integrable at 0 because b>0,a≥0 and at∞ exponentially. Pulling out L^b s^(−a/d)=s^η, limiting normalized integral is Γ(b)^−1 ∫_0∞ z^(b+pa−1) exp(−z^d/d) dz = C. Applies to a=0,p=1 and p>1 exactly. The a=0 first-draw shift preserves C and η by Gamma recursion, independent cross-check. This proves exact prefactor, not just logarithmic equivalence. Prior stable base Ψ_p(s) fully credited.
