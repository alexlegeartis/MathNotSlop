# Departure-variance and residual-life asymptotics in renewal queues

Original sources: [HKNT 2013 Conjecture 1](https://arxiv.org/pdf/1311.0069v1#page=15) and [Daley–Miyazawa 2017 after Eq. 5.13](https://arxiv.org/pdf/1712.06278v1#page=17). See [typeset proof](note.pdf) for precise statements and citations.

Model standard FCFS with unrevealed independent service times, or any nonanticipatory work-conserving nonpreemptive service policy under which service order is iid (aggregate counting has the same law). Independent initial queue Q0 of finite second moment, all initial jobs have fresh iid service times unless stationary regime expressly stated. Such an initial condition suffices for counterexamples and matches standard intended queue interpretation.

## A. Full original refutation: overloaded deterministic service, exact periodic variance
Normalize B≡1, λ>1, any initial finite independent Q0=N. A busy period starting with n jobs has extinction probability q^n, q∈(0,1) solving q=e^{−λ(1−q)}, because service arrivals form Poisson(λ) offspring. Conditional on the first busy period being finite (or immediately when N=0), every subsequent idle period is an independent Exp(λ) and every new busy period is infinite with probability 1−q. Thus positive total eventual idle time I∞ has conditional Exp(c), c=λ(1−q), via geometric sum of iid exponential; it equals 0 with probability 1−α, α=E q^N>0. Finite number of finite busy periods precede last infinite one, so cumulative idle I_t equals I∞ for all sufficiently large t a.s. Service completions D(t)=floor(t−I_t). For t=k+r, 0≤r<1 fixed, D−k→−ceil(I∞−r) a.s. and in L² by exponential domination. Put z=e^{−c}, a=αe^{−cr}. The nonnegative variable X=ceil(I∞−r) satisfies P(X≥j)=a z^{j−1} for all j≥1. Hence
lim_{k→∞} Var D(k+r) = a(1+z−a)/(1−z)².
Since a runs through nontrivial interval for α>0, this quadratic is not constant in r. The proposed asymptotic slope μc_s²=0 is correct but a constant intercept is impossible. This is exact for every λ>1 (and scale arbitrary deterministic service) and every finite initial count distribution.

## B. Stronger refutation of the natural nonlattice reading: bounded two-point service
This part goes beyond a missing arithmetic condition. Let B=1 or b with equal probabilities, b>1 irrational (e.g. sqrt2, or a Liouville number for an unbounded residual). Let m=(1+b)/2, choose any λm>1. We show original linear asymptote fails for large deterministic initial count n0, even though B is nonarithmetic with every moment finite.

### B1. Ordinary renewal high-frequency obstruction
Let S_n be sum of iid B; N(t)=# {n≥1:S_n≤t}, M(t)=E N(t)−t/m, K(t)=E[(N(t)−t/m)²]. By nonarithmetic key renewal theorem, M(t)→c=g2/(2m²)−1 and is bounded, g2=E B². Write g(s)=E e^{−sB}, u(s)=g(s)/(1−g(s)) for Re s>0. Ordinary Laplace transforms (not LST) are
L(EN)=u/s, L(EN²)=(2u²+u)/s,
L K(s) = [2(g²+g'/m)/(1−g)² + u]/s − 2u/(m s²)+2/(m² s³).
First two identities follow by summing tail probabilities P(S_n≤t); third by expanding centered square and using L[t EN]=−(u/s)' and L t²=2/s³.

Take positive integer denominators Q→∞ and numerators P with |P−Qb|≤1/Q (infinitely many by Dirichlet). Let ω=2π(P+Q)/(1+b) and θ=ω−2πQ=2π(P−Qb)/(1+b), so bω−2πP=−θ, θ≠0, θ→0, ω~2π Q, ω|θ| bounded. Set ε=θ² and s=ε+iω. Taylor expansion of the two exponentials gives
1−g(s)=(m+1/2)θ²+O(|θ|³),
g'(s)=−m−i(b−1)θ/2+O(θ²),
g(s)²+g'(s)/m=−i(b−1)θ/(2m)+O(θ²).
Thus the first term in ε L K(s) has magnitude asymptotic to
(b−1)/(m(m+1/2)² ω|θ|),
and all other terms tend to zero (e.g. εu/s=O(1/ω)). In particular liminf |ε L K(s)|>0, or for Liouville b along faster approximation ω|θ|→0, this diverges. If Var N(t)=v t+B0+o(1) then K(t)−v t tends to a finite constant (M→c), which implies ε L K(ε+iω)→0 for ANY ε→0 and |ω|→∞: after subtracting v t and constant, the bound is ε∫ e^(−εt)|o(1)|dt→0 uniformly ω. Linear and constant terms give εv/s² and εB/s→0. Contradiction. Thus ordinary renewal variance does not have a constant asymptote for any irrational two-point B; for Liouville the centered residual is unbounded, because a bounded residual would bound ε L K. This directly detects nonlattice insufficient, independently of any queue.

### B2. Sparse-idle decomposition for overloaded M/G/1
Preassign iid service times B_i and independent Poisson arrivals during each actual service A_i | B_i~Pois(λ B_i), plus independent Exp(λ) durations for idle intervals. This is a legitimate construction by Poisson strong Markov; service times are revealed at service start. After the n-th departure, empty queue requires sum_{i≤n} A_i≤n (initial count and idle-triggered arrivals only add nonnegative amounts). Since E A_i=ρ>1, ∃h>0 such that ξ=e^h E e^(−h A_i)<1. Thus P(idle begins after service n)≤ξ^n. Moreover for any fixed integer p,
E[(sum_{i≤n}B_i)^p 1_{idle after n}] ≤ e^(hn) E[(sum B_i)^p exp(−λ(1−e^(−h)) sum B_i)] ≤ C_p(n+1)^p ξ^n.
Last inequality is a product exponential tilt of B, finite every tilted moment. The calendar time T of such an idle onset is sum_{i≤n}B_i plus at most n earlier independent Exp(λ) idle durations. Therefore for all p, sum over all actual idle onsets of E[(1+J+T)^p] (counting absent onsets as zero) is finite, where J=n is common departure count at onset. This also handles possible initial idle T=J=0. Each next idle duration E is independent from event/onset past and subsequent iid service sequence, with finite every moment.

Construct D^(k)(t) which uses first k genuine idle intervals, then starts all subsequent service jobs immediately/artificially, even if queue empty. D^(0)=ordinary renewal N. D^(k) decreases pointwise to true D. Comparing k-th idle insertion and preceding process, on finite actual k-th onset T with J departures, both agree before T; after T the preceding process has J+N_k(x), x=t−T≥0, and inserted-idle process has J for 0≤x<E, then J+N_k(x−E). N_k is an ordinary renewal process with iid B, independent of onset past and E. This is valid because the two modified systems follow actual process through T before skipping/including this idle; all subsequent idle intervals are omitted in both. At fixed t, telescoping centered squares is integrable since D^(k) monotone bounded by N and total variation of squared deviations about t/m is at most 2(N+t/m)^2. For Re s>0 absolute integration follows N has finite moments bounded polynomial in t (bounded below B for counterexample; generally can use exp tail of N(t) via g(s)<1).

Let a=J−T/m. Conditional on onset and E, the difference in Laplace transforms of centered squares around calendar t/m is e^(−sT) times
(e^(−sE)−1) L K(s)
+2[e^(−sE)(a−E/m)−a] L M(s)
+[e^(−sE)(a−E/m)^2−a²]/s
+ ∫_0^E e^(−sx)(a−x/m)^2 dx.
This follows by integrating the after-gap centered square K(x−E)+2(a−E/m)M(x−E)+(a−E/m)^2, and the during-gap square (a−x/m)^2. First term collects ordinary K from both. Summing over all actual idle starts, exponential-sparsity moment bound yields absolute convergence of coefficients, all uniformly bounded for Re s≥0 except explicit 1/s and L terms. Consequently
L K_D(s) = C(s)L K(s)+R(s),
C(s)=1+E Σ_idle e^(−sT)(e^(−sE)−1),
and along the high frequencies s=ε+iω of B1, ε R(s)→0. Indeed εL M(s)→0 since M bounded converges to c, while ε/|s|→0 and ε times the gap integrals bounded by integrable polynomial moments →0. No control of variance intercept of N was assumed.

The number I of genuine idle intervals given a deterministic initial n0 is zero unless first busy period is finite (probability q^n0), then geometric with success probability 1−q (q<1 solves q=g(λ(1−q))). Thus E I=q^n0/(1−q). Pick n0 so E I<1/4. It follows |C(s)−1|≤2 E I<1/2 for all Re s≥0. Therefore liminf |ε L K_D(s)|>0 by B1, or diverges for Liouville b.

Mean bias of D tends to a constant: telescoping means for each idle insertion yields difference E N(x−E)−E N(x) when x≥E, and −EN(x) during gap, bounded in absolute value by 2 sup|M|+E/m, limit −E/m for finite onset and duration. Sum dominated by finite expected idle count and E I∞. Hence E D(t)−t/m→c−E I∞/m. If original asserted variance intercept existed, K_D−v t would converge, implying ε L K_D(s)→0, contradiction. For Liouville b the residual Var D(t)−v t is unbounded (bounded mean bias and same Abel bound). Thus even nonlattice bounded services and standard FCFS with finite deterministic initial queue refute the natural intended stronger conjecture. This is not a routine arithmetic loophole.

## C. Positive stable case (all service laws)
Suppose λm<1, EB³<∞, Q0 independent finite second moment with fresh iid initial services. Stationary workload Wπ has finite second moment and stationary queue count Qπ finite second moment by classical Pollaczek–Khinchine transforms; stationary initial regime also covered as below. Couple empty/fresh-initial and stationary FCFS on common marked Poisson arrivals (service marks sampled independently, equivalently revealed at start). Workloads coalesce at first time both empty, finite a.s. by negative drift (dominating initial workload max of both). Write W0=sum initial work independent future/past stationary construction, E W0²<∞. Delay of each post-0 job’s departure under initial workload instead of empty ≤W0 by Lindley recursion. For t≥W0,
Q(t) ≤ Q0+Qπ(t−W0)+A(t)−A(t−W0);
for t<W0 Q(t)≤Q0+A(W0). Since W0 independent stationary queue process and Poisson arrivals, this gives uniformly integrable squares (individual dominating distributions: Q0, Qπ, Poisson(λW0)). Along with finite coalescence proves E|Q(t)−Qπ(t)|²→0. Cov(Q0,Q(t))→0 since independent Q0 and stationary copy. For stationary initial queue itself use an independent stationary prior-past copy coupled on common future arrivals to prove Cov(Qπ(0),Qπ(t))→0 by same coalescence and fixed square integrability.

Use marked Poisson Mecke identity:
Cov(A(t),Q(t))=λ ∫_0^t E Δ_u Q(t)du,
where Δ_u is difference caused by inserting one new independent service-marked arrival at time u. FCFS gives Δ≥0; inserted job and all later jobs delayed by at most its work B. Both paths coincide once plus workload empties. Dominate initial workload at u by W_u^π+W0 (pathwise by reflected-workload Lipschitz bound); after inserting B, dominate clearing time by T* initialized with W_u^π+W0+B and common future. For stationary initial just omit W0. For v=t−u,
Δ_u Q(u+v) ≤ (1+A^*(T*))1_{T*>v}, where A^* counts future arrivals. This bound uses only inserted job and later arrivals (earlier job departure times unchanged). Law of dominating W_u^π+W0+B independent u, with finite second moment, since W0 independent stationary past/future. Busy clearing length initiated by work w is w plus Pois(λw) ordinary busy-period lengths, of finite second moment from EB²<∞; hence ET*² finite. Optional stopping of Poisson compensated square martingale gives E A^*(T*)² finite since ET*² finite. Therefore v↦ E[(1+A^*(T*))1_{T*>v}] integrable by Cauchy–Schwarz. Also these bounds give uniform integrability at each fixed v. Coalescence before u implies the insertion difference paths exactly coincide with stationary insertion paths for u≥coalescence, so for fixed v EΔ_{t−v}Q(t)→d(v)=E Δ_0 Qπ(v). Dominated convergence gives Cov(A(t),Q(t))→ λ J, J=∫_0∞ d(v)dv.

Identity D(t)=A(t)+Q0−Q(t) now yields
Var D(t)=λt+Var Q0+Var Qπ−2λJ+o(1).
For stationary Q0, this gives be=2Var Qπ−2λJ; for all fresh independent initial Q0 gives bθ=Var Q0−Var Qπ+be, making original Prop6/7 unconditional in stable case.

Evaluate J explicitly as derivative in λ of stationary mean L(λ)=ρ+λ² g2/[2(1−ρ)]. For an empty-start finite horizon T, marked Poisson differentiation formula gives d/dλ E Q(T)=∫_0^T EΔ_u Q(T) du (standard finite Poisson series, Q≤A(T), dominated differentiation). Integrate between two rates in compact interval below μ. Use same dominating stationary workload under maximal rate, thinning coupling and common future, to get integrable bound uniform in rate and T as previous paragraph. First let T→∞ by dominated convergence; obtains L(b)−L(a)=∫_a^b J_r dr. J_r continuous in r: couple all Poisson arrivals via thinning one max-rate stationary process, its finite busy interval containing fixed u (max-rate stable) isolates stationary paths for rates approaching r; finite number of arrival marks there (and in any fixed future v) means local equality a.s. eventually. For insertion past also rely on domination before u and finite future interval. Dominated insertion bound uniform in rate then gives continuity J_r. Thus J=L'(λ)=m+λg2/(1−ρ)+λ² m g2/[2(1−ρ)²].
Explicit bθ = Var Q0+Var Qπ−2λ L'(λ), no need derivative of busy-period transform. Stationary Qπ variance from PK as in original Eq25. For exponential service b_e=0 and b0=−ρ/(1−ρ)².

## D. Positive overload correct scope and explicit intercept
Suppose λm>1, EB³<∞, **strongly nonlattice** B (or more generally if its own ordinary renewal variance has standard intercept and nonlattice mean-bias limit). Prior ordinary renewal expansion from Smith/Daley–Mohan/DM Prop4.2:
EN(t)=t/m+c+o(1), Var N(t)=v t+b_R+o(1),
v=(g2−m²)/m³, c=g2/(2m²)−1,
b_R=5g2²/(4m⁴)−2g3/(3m³)−g2/(2m²).
Thus M_N bounded and tends c; K_N(t)−v t bounded and tends b_R+c². Use B2 decomposition for each idle at T,J, service time E; for all t≥T+E the conditional centered-square difference is
K_N(x−E)−K_N(x)+2(a−E/m)M_N(x−E)−2a M_N(x)+(a−E/m)²−a²
with x=t−T, a=J−T/m. As t→∞ this tends −v E−2c E/m−2a E/m+E²/m². Uniform absolute bound C[1+E+E²+|a|(1+E)] follows bounded M_N and K_N−v t. During gap 0≤x<E, compare deterministic (a−x/m)² to K_N(x)+2a M_N(x)+a² and obtain same bound. Before T difference zero. Sparse-idle moment bound B2 gives summable dominance; subtract squared mean bias limits from B2. Writing I∞=sum E across actual idles, S_J=sum B_i through onset J, obtain
bθ = b_R − v E I∞ − (2/m) E Σ_idle E (J−S_J/m) + Var(I∞)/m².
Derivation: term −2aE/m with a=J−(S_J+I_previous)/m, plus E² terms combine into EI∞²/m²; subtract squared bias (c−EI∞/m)² cancels c terms and yields Var I∞/m². No questionable independence of eventual last idle and future renewal used (all conditioning at actual stopping onsets).

Closed formulas:
q∈(0,1) solves q=g(λ(1−q)); let α=E q^{Q0}, β=E Q0 q^{Q0}, r=1−q, μm=E[B exp(−λrB)]/q, ρf=λq μm<1, k=(1−μm/m)/(1−ρf).
I∞=0 w.p. 1−α, else Exp(λr), so E I∞=α/(λr), Var I∞=α(2−α)/(λr)^2. Conditioning a busy period with n starting jobs on extinction tilts each individual’s service distribution by exp(−λr b)/q and conditional offspring given service b to Pois(λq b); branching explanation: each individual's offspring A has likelihood q^A/q, and Poisson tilt. The conditional tilted tree subcritical since pgf derivative at smaller root q <1. Its expected total jobs n/(1−ρf), total work n μm/(1−ρf), by geometric generation expectations; hence expected cumulative J−S_J/m increment is n k. At j-th idle, conditioned on initial N, first finite busy period and number of idles, all preceding finite busy cycles have this conditional law, yielding expected J−S_J/m=k(N+j−1). Number of idles conditional first finite is Geo(r) on {1,2,...}, independent intervening conditional finite busy histories. E for current idle independent onset; therefore
E Σ_idle E(J−S_J/m) = (k/λ) [β/r + α q/r²].
Insert in bθ:
bθ = b_R − v α/(λr) − 2k/(mλ) (β/r+α q/r²) + α(2−α)/(m² λ² r²).
For exponential rate μ and empty start, matches known −ρ/(1−ρ)² (scale m=1, q=1/λ, k=1, v=1). This supplies missing explicit noncritical overloaded formula under the correct regularity condition; no claim all merely nonlattice cases, since B provides rigorous counterexamples. All arithmetic deterministic examples already covered A. No critical-load conjecture claim.

## Companion Daley–Miyazawa conjecture

## Theorem
For any ordinary nonarithmetic renewal law supported on exactly two or three positive distinct atoms with arbitrary strictly positive probabilities, the centered expected residual life h(t)=E R(t)−E B²/(2 E B) is not in L¹(0,∞), in particular not directly Riemann integrable. All moments finite. In fact because Daley2017 established finite improper signed integral in this setting, both positive and negative parts of h have infinite integrals. A necessary condition for h∈L¹ for any nonarithmetic positive B of finite second moment is
|ω[1−E exp(−iω B)]|→∞ as |ω|→∞.
Consequently any finite atom law admitting sufficiently strong simultaneous rational approximation to its length ratios also refutes the original conjecture. No claim converse.

## Proof
Write m=E B, g(s)=E e^(−sB), C=E B²/(2m). Let S_n sums of iid B, ordinary count N_*(t)=max{n≥0:S_n≤t}, R(t)=S_{N_*(t)+1}−t. Authors’ N counts the first crossing rather than completed renewals, namely N=N_*+1; this additive 1 changes no asymptotic variance. For bounded positive laws, Wald stopped-sum identity gives E R(t)=m(EN_*+1)−t. It also holds for all positive finite mean B: stop count has finite expectation via exponential transform of B, and Wald applies. Laplace transform for Re s>0:
L h(s) = m/[s(1−g(s))]−1/s²−C/s,
using renewal mean L(EN_*)=g/[s(1−g)]. If h∈L¹, dominated convergence allows setting s=iω for all nonzero real ω at which g(iω)≠1; nonarithmetic means all ω≠0 qualify. Riemann–Lebesgue lemma then forces L h(iω)→0 as |ω|→∞. The last two terms tend to zero, proving the necessary Fourier separation stated above.

Now let B have d∈{2,3} atoms b_i>0 with p_i>0, m=sum p_i b_i. Nonarithmetic means at least one ratio b_i/b_1 irrational; by simultaneous Dirichlet approximation, there are unbounded integer Q and integers k_i (k_1=Q) such that |Q b_i/b_1−k_i|≤Q^(−1/(d−1)) for all i>1. Set ω0=2πQ/b1, e_i=ω0 b_i−2π k_i, e1=0. Shift frequency ω=ω0−(sum p_i e_i)/m, so residual phases δ_i=ω b_i−2πk_i have weighted mean exactly zero, and δ_i=O(Q^(-1/(d−1))). All δ_i cannot be zero since law nonarithmetic and ω nonzero for large Q. Taylor bound |1−exp(−ix)−ix|≤x²/2 implies
|1−g(iω)|≤(1/2) sum p_i δ_i²=O(Q^(-2/(d−1))).
As ω~ω0~Q, ω|1−g(iω)| is bounded for d≤3, tending zero for d=2. This violates necessary Fourier separation. For d=2 |L h(iω)| would even be unbounded. Thus h is not absolutely integrable nor dRi. Source Daley2017 finite improper integral and EB³ finite imply both h+ and h− integrals are infinite. In particular compactly supported example B∈{1,√2}, equal probabilities, suffices; no issue with lattice exclusion. For general d≥4 same argument applies when approximation errors are O(Q^(-1/2)) along a subsequence (e.g. simultaneous Liouville construction).
