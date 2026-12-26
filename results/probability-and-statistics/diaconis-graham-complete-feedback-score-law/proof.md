# Complete mathematical proof

## 1. Exact finite distribution

Given nonnegative integer counts c=(c_1,...,c_r) and N=Σ c_i, uniformly random deck word, any predictable optimal strategy guesses one of the maximum positive remaining counts (ties chosen arbitrarily, even adaptive/randomized independent of the hidden future). Let H_c denote score. Backward induction gives this is exactly the expectation-maximizing action at each realized state, as future information and state transitions do not depend on guessing choices.

Read the deck backwards and let V_i(t) be the number of cards of type i among the last t cards, t=0,...,N. Put M=max_i c_i and τ_{a}=min{t:max_i V_i(t)=a} for a≤M, τ_{M+1}=N+1. Define ℓ_a = number of types whose reversed count attains a strictly before τ_{a+1}. Then 1≤ℓ_a≤r. The order-statistics representation is particularly explicit: give c_i independent uniform marks to type i, let U_{i,a} be its a-th increasing mark, infinity if a>c_i. Then ℓ_a = Σ_i 1_{U_{i,a}<min_j U_{j,a+1}} (min=∞ for a=M), using independent uniform samples across types.

The exact law is a mixture of independent cycle counts:
\[
\boxed{ E z^{H_c} = E \prod_{a=1}^M \frac{(z)_{\ell_a}}{\ell_a!} },
\quad (z)_d=z(z+1)\cdots(z+d-1).
\tag{1}
\]
Equivalently, conditional on the sorted reversed count path, the H_c distribution is Σ_{a=1}^M Σ_{d=1}^{ℓ_a} B_{a,d}, independent Bernoulli B_{a,d} with P=1/d. Terms d=1 equal one. This is the sum of independent cycle counts in uniform permutations of lengths ℓ_a, conditional on the ℓ_a themselves. It is not a claim that score equals those record counts on a specific labelled word.

Proof: In forward order, the sorted remaining positive counts λ form a Markov process. A transition removes one from a group of d equal positive counts b, probability db/|λ|. Conditional on the entire current labeled state and on this specific sorted transition, the removed type is uniform among that group. If b is the maximal remaining count, success occurs at probability 1/d regardless of tie choice; if b is not maximal, success impossible. The future sorted chain law from the new shape is independent of which labeled type was removed: all labelings of a shape give exactly the same shape transitions. Conditional on an entire admissible shape trajectory, one can therefore retain the preceding conditional Bernoulli probabilities, even conditional on all earlier labels/guesses/auxiliary tie randomization. Thus successive hit indicators at top-removal steps are conditionally independent Bernoulli(1/d); this also establishes tie-strategy independence of the whole score law. In reverse order, the maximum level a begins at τ_a with a unique maximizer, then additional types join level a before τ_{a+1}, its multiplicity incrementing 1,2,...,ℓ_a; other steps do not change this multiplicity. These are precisely all forward removals from the then maximal group, with respective group sizes 1,...,ℓ_a (the first in reversed order corresponds to a unique-max drop in forward order). Multiplying Bernoulli PGFs proves (1).

An alternative nonrandom finite expression uses all standard partition chains of corner removals from λ=sorted(c) to the zero partition. At a step removing a part of size b among d equal parts, assign weight d if b is not maximal and d−1+z otherwise. Then
\[
E z^{H_c} = \frac{\prod_i c_i!}{N!}
  \sum_{\text{all corner-removal chains}} \prod_{\text{steps}} w(\lambda,b;z).
\tag{2}
\]
Indeed each shape transition probability db/|λ|, conditional hit PGF at top step (d−1+z)/d, and the product of all removed lengths b along any chain equals ∏c_i!: the denominator is N!. Zero-count types contribute no steps and cause no pathology. Formula (2), a weighted standard Young tableau sum, computes exact pmf and all moments without enumerating label choices. It is a nonrecursive explicit formula, not just restatement of standard DP. The factorization (1) more directly identifies all conditional law and a probabilistic representation via independent ordinary uniform samples. Diagnostic exact exhaustive JS enumeration in hosted V8 for c=(1,1,1),(2,2,2),(3,3,3),(3,2,1),(2,2,1,1),(4,2,2) agreed word-score histogram, mixture (1), chain sum (2), using BigInt polynomial arithmetic. For (3,3,3), numerators for scores 3,...,9 over 1680 words are [192,518,553,307,94,15,1], mean = 8042/1680 = 4.78690476 (D-G source). No diagnostic needed for proof.

## 2. Joint continuous limiting law: all fixed r, balanced deck

Fix integer r≥2, m copies each, N=rm. Let R(k) be remaining count vector after k revealed cards. F_k full past plus independent tie randomness known before next draw. Let g_k be any predictable maximizer of R(k). Write p_i(k)=R_i(k)/(N−k). Define
\[
H_m=\sum_{k=0}^{N-1}1_{\{I_{k+1}=g_k\}},\quad
S_m=\sum_{k=0}^{N-1}p_{g_k}(k),
\]
where I is next actual type. Let B_1,...,B_r independent standard Brownian bridges [0,1], D=B−\bar B1, and M(t)=max D_i(t), with \bar B=r^{-1}Σ B_i. Symmetric semimartingale local time convention L_t^0(Y)=lim_{η↓0}(2η)^−1∫_0^t1_{|Y_s|<η}d⟨Y⟩_s. Then
\[
\boxed{
 ((H_m-m)/\sqrt m,(S_m-m)/\sqrt m)
   \Longrightarrow (Z_r,A_r) ,
}
\]
where
\[
 Z_r=\frac12\sum_{i<j}\int_0^1
 1_{\{B_i(t)=B_j(t)=\max_\ell B_\ell(t)\}}
 dL_t^0(B_i-B_j),\qquad
 A_r=\int_0^1\frac{\max_i(B_i(t)-\bar B(t))}{1-t}\,dt .
\tag{3}
\]
Jointly also with the centered interpolated remaining-count bridge D_m below. All joint polynomial moments converge, and all real joint exponential moments converge. Thus (3) identifies the joint law from independent standard Gaussian bridges, supplies numerical access via their standard Gaussian transition laws and the explicit moment integrals in §3. In particular for r=2 score limit is the known Rayleigh-type law P(Z_2≤x)=1−e^{-x²} for x≥0; it is not newly claimed. r=1 both variates zero. Time reversal converts denominator 1−t to u in modern source.

### Proof of process and compensator convergence

Let D_m(k/N)=m^{-1/2}(R(k)−(N−k)1/r) and interpolate linearly. Its law converges in C([0,1],R^r) with uniform topology to D; this is also the bridge used in original source. For self-contained derivation, attach m independent U[0,1] marks to each type and discard in ascending mark order. Joint empirical cdfs F_i^m satisfy √m(F_i^m−id)⇒ independent B_i by Donsker; pooled empirical G=(Σ F_i)/r converges uniformly to id. Let q_m(t) be pooled order statistic at rank floor(Nt), with endpoint conventions q_m(0)=0. Almost surely all marks distinct. Then m^{-1/2}(number seen type i−k/r)=√m(F_i(q_m)−G(q_m)). Uniform stochastic equicontinuity and q_m→id imply joint path convergence to B_i−\bar B (sign is opposite for remaining count, but (−B_i) have same joint bridge law). Interpolation differs by ≤C_r/√m.

For any k, hypergeometric tails (Hoeffding's inequality for sampling without replacement) imply
\[
\|\max_i|D_{m,i}(k/N)|\|_{L^p}\le C_{p,r}\sqrt{(N−k)/N},
\quad C_{p,r}\le C_r\sqrt p,\ p\ge 1 .
\tag{4}
\]
Indeed remaining N−k is uniform sample from N balanced marks, each remaining count mean (N−k)/r; tail ≤2exp(−2 x²/(N−k)) before normalization; union bound r and m=N/r. This is sufficient also at k=N (zero).
Now exact
\[
(S_m-m)/\sqrt m=\sum_{k<N}\frac{\max_iD_{m,i}(k/N)}{N-k}.
\]
On [0,1−δ] this converges jointly with D_m by continuous mapping/Riemann sum. The omitted last δN terms have L^p norm ≤ C_{p,r} Σ_{1≤j≤δN+1} (j/N)^{1/2}/j ≤ C_{p,r}(√δ+N^{-1/2}); the analogous Brownian tail bound follows from Var D_i(t)≤1−t. Hence full compensator convergence joint with D_m, in particular the A_r of already-known result.

### Proof of score convergence (smooth max, then actual decisions)

Abbreviate d_k=D_m(k/N), Δ_k=d_{k+1}−d_k=(1/r1−e_{I_{k+1}})/√m. Put v_i=e_i−1/r1, P=I−11^T/r, so Σ_i v_i v_i^T=P. Conditional EΔ_k=−d_k/(N−k), because p_i=1/r+√m d_{k,i}/(N−k). Exact score increment identity
\[
T_m:=(H_m-m)/\sqrt m=-\sum_{k<N} e_{g_k}^T\Delta_k .
\tag{5}
\]
No choice of tie rule assumed.

For ε>0, smooth potential F_ε(x)=ε log(Σ_i e^{x_i/ε}), gradient h_ε (softmax), Hessian J_ε bounded with all third derivatives bounded at fixed ε. Define T_m^ε=−Σ h_ε(d_k)^TΔ_k. Taylor and d_0=d_N=0 give
\[
T_m^\epsilon=\tfrac12\sum_{k<N}\Delta_k^T J_\epsilon(d_k)\Delta_k+O_{r,\epsilon}(m^{-1/2}).
\]
Subtract conditional means from each quadratic term, yielding a martingale sum with L² norm O_{r,ε}(m^{-1/2}) by bounded increments O(1/m). For the conditional quadratic sum, away from last δN times, max_i|p_i−1/r| ≤ (C/δ√m) sup_t||D_m(t)||→0 in probability (tightness from Donsker). Last δN terms contribute O_{r,ε}(δ) both to actual conditional sum and approximated one, since J_ε bounded. With N=rm, uniform probability mean m^{-1}r^{-1}Σv_i^TJv_i=(1/N)tr(PJ). Riemann and δ↓0 show
\[
 (D_m,(S_m-m)/\sqrt m,T_m^\epsilon)
 \Longrightarrow (D,A_r,\tfrac12\int_0^1\mathrm{tr}(P J_\epsilon(D_t))dt).
\tag{6}
\]

Now remove smoothing. Write a_k=e_{g_k}−h_ε(d_k), H(x) of a unique top when it exists. Let gap(x)=largest−second largest, continuous. If gap≥η>0 then ||a_k||_1≤2(r−1)e^{−η/ε}; always ≤2, including ties. Consequently
\[
E|\sum_k a_k^T(\Delta_k-E[\Delta_k|F_k])|^2
  \le C_r\,m^{-1}\sum_{k<N} E\|a_k\|^2
  \le C_r\left(\frac1N\sum_{k<N}E e^{-2\operatorname{gap}(d_k)/\epsilon}\right)
\]
with suitable factor depending on r (bound exponential also at gap zero). For fixed ε the right side converges by path convergence and bounded continuous functional to C_r∫_0^1 E e^{-2gap(D_t)/ε}dt; this integral→0 by dominated convergence as ε↓0 (at each interior time, every pair difference continuous Gaussian, so top unique a.s.). The predictable drift difference is particularly easy:
\[
0\le a_k^T d_k=\max d_k-h_\epsilon(d_k)^T d_k
  \le \epsilon\log r
\]
by logsumexp entropy identity and also ≤2 max_i|d_k|. Thus ∑ a_k^T d_k/(N−k) over k≤(1−δ)N is bounded by ε log r(1+log(1/δ)); last δN terms have expected absolute value O_r(√δ+N^{-1/2}) by (4). In order δ fixed, m→∞, ε↓0, δ↓0, both martingale and drift errors vanish in probability. This proves T_m−T_m^ε vanishes in the iterated limit.

Brownian D is projected bridge solving dD=P dW−D/(1−t)dt. The drift is a.s. absolutely integrable on [0,1] by expected norm integrability; martingale standard. Ito and D_0=D_1=0 identify (6) third coordinate as −∫ h_ε(D_t)^T dD_t. The same exponential gap bound gives L² convergence for its martingale part to −∫ H(D_t)^T P dW_t, since unique top a.e.; drift convergence follows ≤2 max|D_t|/(1−t) integrability. Combined, limit −∫ H(D_t)^T dD_t. This argument proves joint convergence without invoking discontinuous stochastic-integral convergence as a black box. Any predictable selector of top at ties gives same integral because quadratic variation is absolutely continuous and ties form zero Lebesgue measure. One may use lowest index Borel selector applied to the continuous adapted D (predictable).

### Identify integral by Tanaka

For r≥3, on (0,1) a.s. no triple ties: for any distinct i,j,k, (B_i−B_j,B_i−B_k) is an invertible linear transform of standard planar bridge; a specified point is polar for nondegenerate planar Brownian motion, and the bridge is absolutely continuous relative to BM on each compact interval ending before 1, excluding initial time. Countably many compact windows and finite triples give assertion. For r=2 automatic. At any interior time, a unique maximizer has a neighborhood with same maximum branch; or exactly two tie at top, and a neighborhood on which maximum of those two dominates all others. On the latter, max identity (X+Y+|X−Y|)/2 and Tanaka give dM=H^T dD+½ dL^0(D_i−D_j) locally where their tie is at top. These local semimartingale decompositions glue on each compact interior: continuous finite-variation correction is supported at top ties, and all top tie strata disjoint on the compact; a finite subcover by neighborhoods suffices pathwise, or the standard local-time formula for ranked semimartingales gives same result. Endpoints carry no atom as local times continuous and M continuous. Extending to [0,1] (each total pair LT finite a.s., drift integrable), and M(0)=M(1)=0 yields
\[
-\int_0^1H(D_t)^TdD_t
=\tfrac12\sum_{i<j}\int_0^1
 1_{\{B_i=B_j=\max B_\ell\}}dL^0(B_i-B_j).
\]
Difference projection cancels, proving (3).

For r=2, B1−B2=√2 B^0. Classical standard bridge local-time law P(L^0_1(B^0)≤x)=1−exp(−x²/2) (e.g. joint BM position/local-time density conditioned endpoint zero), so Z2=L^0_1(B^0)/√2 has required Rayleigh-type normalization. For all r, E Z_r=E A_r=(π/2)E max of r standard normals, agreeing known D-G mean (the martingale has zero mean). No novelty claim for this first moment.

### Uniform integrability and exponential moments

From (4), Minkowski gives ||(S_m−m)/√m||_{L^p}≤C_r√p uniformly m,p≥1; the martingale (H_m−S_m)/√m has increments bounded by 1/√m and N=rm steps, so Azuma–Hoeffding gives the same uniform L^p bound C_r√p. Thus both normalized score and compensator have all real exponential moments uniformly even at twice a chosen argument (subGaussian moment estimates by exponential series), enabling uniform integrability of any joint polynomial/exponential. This proves convergence of all joint moments and all joint Laplace/MGF arguments from joint weak convergence, answering BKS request for raw higher moments in substantive form.

## 3. Explicit Gaussian integral formula for all moments

For q≥1 and pair e=(i,j), i<j, write Y_e(t)=B_i(t)−B_j(t). For ordered 0<t_1<...<t_q<1 and list of pairs e_l=(i_l,j_l), define Y=(Y_{e_l}(t_l))_{l=1}^q, centered Gaussian with positive-definite covariance
\[
C_{lh}=(1_{i_l=i_h}-1_{i_l=j_h}-1_{j_l=i_h}+1_{j_l=j_h}) (\min(t_l,t_h)-t_l t_h).
\]
Positive definiteness follows because full values of independent bridges at distinct interior times are nondegenerate Gaussian, and the disjoint-time nonzero linear forms are linearly independent. Define Q(t,e) = conditional Gaussian probability, given Y=0, that the designated common pair value at each time is at least every other bridge value at that time. Conditional law explicit by Gaussian conditioning, inequalities linear within each time block. The equality boundaries in these inequalities have conditional probability zero (nonzero linear differences on the kernel of the independent constraints).
Then
\[
\boxed{
E Z_r^q=q!\sum_{e_1,\ldots,e_q}\int_{0<t_1<\cdots<t_q<1}
 \frac{Q(t,e)}{(2\pi)^{q/2}\sqrt{\det C}}\,dt_1\cdots dt_q .
}
\tag{7}
\]
This determines the law and gives all centered normalized asymptotic moments; entails raw score moments and variance constant. No claim elementary named distribution for r≥3. Formula (7) finite sum of ordinary explicit Gaussian integrals, not a tautological limit law.

Proof: Let
\[
Z_\eta=\sum_{i<j}\frac1{2\eta}\int_0^1
 1_{\{|B_i-B_j|<\eta,\ \min(B_i,B_j)\ge\max_{h\ne i,j}B_h\}}\,dt.
\]
At r=2 ignore maximum over empty set. This converges in probability to Z_r: away from endpoints, no triple ties, and on the compact zero set of each pair the property of being top is separated by strict gaps from the remaining bridges, so its indicator extends continuously on a neighborhood of that zero set (take disjoint closed top/non-top zero subsets). Compactness ensures the near-zero strip classifies identically for small η. Weighted occupation density convergence then follows from joint continuity of local time of the difference on compact interior and time partition approximations of the continuous weight. Since d⟨Y_e⟩=2dt, the 1/(2η)dt normalization converges to half the indicated LT. Uniform expected contribution from ends [0,δ] and [1−δ,1] is O_r(√δ), using Gaussian density bound P(|Y|<η)/(2η)≤1/√(4π t(1−t)) and same occupation formula for unweighted LT. Thus global convergence.

Expansion of E Z_η^q by Fubini, partition unit cube into q! orderings (sum all pair labels), yields integrand (2η)^−q P(each pair within η and above others). For fixed ordered times it converges to f_Y(0)Q(t,e) by nondegenerate Gaussian conditional continuity, including the conditional zero-prob boundaries. For domination, conditional on the full bridge vectors at all previous ordered times, Y_e(t_l) is normal with variance 2(t_l−t_{l−1})(1−t_l)/(1−t_{l−1}) (t_0=0). Discard inequalities about top and use each conditional interval density uniformly. Dividing by (2η)^q bounds every term by
\[
(4\pi)^{-q/2}(1-t_q)^{-1/2}\prod_{l=1}^q(t_l-t_{l-1})^{-1/2}.
\]
This is integrable; integral Γ(1/2)^{q+1}/Γ((q+1)/2). Thus dominated convergence yields limit (7); bounds also uniform for all q+1 moments of Z_η, so convergence in probability implies actual moment convergence. Bound
\[
E Z_r^q\le q!\binom r2^q (4\pi)^{-q/2}\frac{\Gamma(1/2)^{q+1}}{\Gamma((q+1)/2)}
\]
also proves entire moment-generating expansion and moment determinacy directly, consistent with §2. For q=1, distribution of designated pair under tie gives E Z_r=(π/2) E max normals by Ito/mean as above, not new. For q=2, (7) explicit double integral of Gaussian conditioned top inequalities gives variance constant. Joint law with A_r from same independent bridges in (3); can use bounded smooth approximants (6) and ordinary Gaussian finite-dimensional densities for computable joint law. 


