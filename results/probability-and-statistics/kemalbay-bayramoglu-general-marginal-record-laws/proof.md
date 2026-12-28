# Joint marginal-record laws of all orders (2019)

## Exact question and scope

Gülder Kemalbay and İsmihan Bayramoğlu, *On distribution of upper marginal records in bivariate random sequences*, Turkish Journal of Mathematics 43(3) (2019), 1474–1491, [DOI 10.3906/mat-1901-54](https://doi.org/10.3906/mat-1901-54). Definition 2.1 / Eqs. (2.4)–(2.5), printed p.1476, defines separate upper marginal record times of independent identically distributed pairs. The concluding question on printed p.1491 is the joint distribution of marginal record times and values for general n,m; the authors obtained these distributions for small orders. The complete [published PDF, p.1491](https://www.researchgate.net/publication/333482022_On_distribution_of_upper_marginal_records_in_bivariate_random_sequences/fulltext/5cefd1c6299bf1fb184a9344/On-distribution-of-upper-marginal-records-in-bivariate-random-sequences.pdf#page=18) was independently inspected. We cover the original continuous strictly increasing marginal cdfs and absolutely continuous joint distribution, without independence between coordinates. The separate question about Markov properties of the marginal record vectors is not claimed.

The central observation is that the two record arrival clocks can be advanced together while both target orders remain unfinished, and frozen separately when each target is reached. Summing the geometrically distributed waiting gap to the next monitored event removes the unbounded observation-time index and leaves only a finite increasing array of states indexed by the two record counts.

## Theorem

Let (U_i,V_i)=(F_X(X_i),F_Y(Y_i)), i≥1. They are iid with uniform marginals, copula C and density c. By the probability integral transform all separate record times are unchanged a.s. under this coordinate transform; the original record value CDF is recovered by substituting F_X(x),F_Y(y). Fix arbitrary positive integers n,m. Write U^{[n]}=U_{T(n)}, V^{[m]}=V_{S(m)}. There is a nonnegative integrable function h_{n,m}(u,v;z,w), for real 0≤z,w≤1, such that

  E[z^{T(n)} w^{S(m)} 1_{U^{[n]}∈A,V^{[m]}∈B}]
  = ∫_A∫_B h_{n,m}(u,v;z,w) dv du    (1)

for all Borel A,B⊂(0,1), and it is obtained by at most nm−1 nonterminal state updates, each using at most three integral operators of dimension at most two. This yields the original complete law even when n and m differ:

  P(T(n)=i,S(m)=j) 
  = [z^i w^j] ∫_0^1∫_0^1 h_{n,m}(u,v;z,w) du dv.  (2)

  P(X_{T(n)}≤x,Y_{S(m)}≤y)
  = ∫_0^{F_X(x)}∫_0^{F_Y(y)} h_{n,m}(u,v;1,1) dv du. (3)

  f_{n,m}(x,y)=h_{n,m}(F_X(x),F_Y(y);1,1) f_X(x) f_Y(y)
  for Lebesgue-a.e. x,y.  (4)

Taking coefficients before integrating in (1) also gives the joint law of both times and both values (not just the two distributions separately). All coefficients nonnegative. For fixed i,j only finitely many gap lengths can contribute, giving finite integral expressions for the PMF with no coefficient-limit approximation. Formulae apply including target n=1 or m=1. The underlying measure-kernel form also works for singular copulas and arbitrary continuous margins; PDF assertion (4) requires the original absolute continuity.

### Explicit recursion

Use states (r,s) with 1≤r≤n and 1≤s≤m; r/s are numbers of marginal record arrivals observed up to the current monitored event, *capped* at their targets. The current u,v are the corresponding last recorded upper values (for a finished coordinate, its frozen target record). The next monitored event is the first future observation at which *at least one unfinished coordinate* exceeds its currently recorded value; update exactly those unfinished coordinates exceeding their values. If a target is reached, retain that value forever even if subsequent raw observations would create records in the finished coordinate. Until both targets are complete, define a_{r,s}=1_{r<n}, b_{r,s}=1_{s<m}, and q_{r,s}=z^{a_{r,s}}w^{b_{r,s}}, using exponent zero→1 including 0^0. The probability of no monitored record at one new observation is

  p_{r,s}(u,v)= C(u,v)  if r<n,s<m;
                u       if r<n,s=m;
                v       if r=n,s<m.

This is <1 because u,v∈(0,1). Define W_{r,s}(u,v;z,w)=q_{r,s}/(1−q_{r,s}p_{r,s}(u,v)) for nonterminal states, and use no operator from (n,m).

Maintain functions H_{r,s}, initially zero except H_{1,1}(u,v)=zw c(u,v). A state is processed once, in increasing r+s order. The following additions are made to its permitted successors; equivalently each H_{r,s} is the sum of incoming contributions, plus initial term at (1,1).

When r<n,s<m, define A(x,v)=∫_0^v c(x,t)dt and B(u,y)=∫_0^u c(t,y)dt. Then

  H_{r+1,s}(x,y) += A(x,y) ∫_0^x W_{r,s}(u,y) H_{r,s}(u,y) du;  (5a)
  H_{r,s+1}(x,y) += B(x,y) ∫_0^y W_{r,s}(x,v) H_{r,s}(x,v) dv;  (5b)
  H_{r+1,s+1}(x,y) += c(x,y) ∫_0^x∫_0^y W_{r,s}(u,v) H_{r,s}(u,v) dv du.  (5c)

When r<n,s=m, make only the addition

  H_{r+1,m}(x,y) += ∫_0^x W_{r,m}(u,y) H_{r,m}(u,y) du.  (6a)

When r=n,s<m, make only the addition

  H_{n,s+1}(x,y) += ∫_0^y W_{n,s}(x,v) H_{n,s}(x,v) dv.  (6b)

The variables z,w are held fixed in these steps and have been suppressed from H,W notation. A and B are nonnegative versions of partial derivatives of C and exist a.e.; they can equivalently be defined via the chosen density version. All identities interpreted a.e., avoiding any assignment at boundary points or at exceptional rows of c. Then h_{n,m}=H_{n,m}. In the case n=m=1 there is no update. These are explicit finite quadratures of known functions c and C; no unknown conditional distributions. There is no need to separate by the total temporal ordering of all the record times, and one shared state accounts for all histories reaching the same capped counts. Alternatively expand the update sums into paths from (1,1) to (n,m) with steps (1,0),(0,1),(1,1) and the permitted capped bounds; each path integral has at most n+m−2 transitions.

## Proof

1. Probability transform: each U_i,V_i is uniform on (0,1). Because marginal cdfs are continuous, no two observations in a given coordinate tie a.s., including after transform. The monotone transform hence preserves every strict comparison and all record events. The joint measure on the transformed pair is absolutely continuous when the original has density and the marginals are continuous: the original joint measure is absolutely continuous with respect to the product of its marginal measures (indeed f(x,y)=0 almost everywhere on {f_X(x)=0} or {f_Y(y)=0}, by Tonelli); the product of marginal measures transforms into product of uniform measures. Thus the transformed copula has a density c. For the original strict increasing marginal cdfs, use their monotone inverses and measure substitution to recover (3) and (4); more generally the transform has a.s. inverse on each marginal support. All observations lie in (0,1)^2 a.s. Future occurrence of every finite marginal record target is certain: at any finite stopping time with recorded value u<1 in an active coordinate, independent future samples exceed u after a geometrically distributed number of trials with success probability 1−u>0. Induct. This also establishes finite monitored gap almost surely.

2. Define stopping times τ_0=1 and recursively τ_{k+1} as next monitored event after τ_k, until both targets reached; if stopped, no additional event is used. At τ_0 set r=s=1 and u=U_1,v=V_1. Induction shows any unfinished stored record is the actual marginal running maximum, its count is the actual number of marginal record arrivals by that time, and a finished stored value is its target record. No new active maximum occurs between monitored epochs by definition. Every transition increases r+s by one or two, so the terminal state is reached in at most n+m−2 transitions almost surely. All τ_k are stopping times for the pair observation filtration, even with frozen coordinates and target counts, by recursion on first exceedance. Future observations after an almost surely finite stopping time are iid copies independent of the stopped past (e.g. condition on {τ=k}, sum over k); no assumption of independence within a pair.

3. At a nonterminal state, define partial clock values L_X=T(n) if r=n and τ_k otherwise; L_Y=S(m) if s=m and τ_k otherwise. Initially both equal1. A monitored gap of length g≥1 contributes exactly g to L_X if r<n just before the transition, even if X does not break its record at this event; if r=n the clock does not change. Same statement for L_Y. In particular at the final state L_X=T(n), L_Y=S(m), and the ratio of successive weights z^{L_X}w^{L_Y} is q_{r,s}^{g} (use multiplication identity without division for zero weights). The current state density always represents weight accumulated up to *entry* into that state, including initial observation. Define its measure as the expectation of the clock weight times indicator of entry and of u,v in a given Borel set. Each state visited at most once; a path can skip some states.

4. Given the stopped past, the first g−1 future samples must fall in the no-monitored-record set, and the g-th arrives in the corresponding successful region. Thus joint conditional law of gap g and last pair (x,y) is p(u,v)^{g−1} c(x,y) dx dy restricted to one of the disjoint successful regions. Every g≥1 allowed. For both coordinates active, those regions are x>u,y≤v (first only), x≤u,y>v (second only), x>u,y>v (both). For only first active, x>u with any y, and for second active, y>v with any x. Summing with weight q^g gives precisely W(u,v)=Σ_{g≥1}q^g p^{g−1}=q/(1−qp); no denominator vanishes for 0≤q≤1. This is the decisive geometric resolvent step. In region first only with both active, the new state is (x,v), and after integrating over the unrecorded coordinate, the outgoing measure is W(u,v) 1_{x>u} A(x,v)dx δ_v(dy). The second-only case similarly uses B(u,y) and δ_u(dx). For both use W(u,v) 1_{x>u,y>v} c(x,y)dxdy. When only first active, integrate c(x,y) over all y to obtain uniform marginal density1 a.e.; keep finished v. Same for other. Incorporating entering density H_{r,s} and integrating with Tonelli produces exactly (5)–(6). Base case density is zw c. Hence by induction along the count DAG all measures of state entry have those densities. The formulas use only nonnegative integrands, so no regularity or interchange subtlety. At z=w=1 the sum of outgoing mass from a state equals its entering mass because W(1−p)=1; the total terminal mass is one, by finite almost sure termination. For other z,w∈[0,1] it is at most one. All functions integrable, finite a.e. even if c unbounded. Formula (1) follows.

5. To extract coefficients rigorously, the same updates may be read as nonnegative power series in z,w (or integrate the weighted density only after expanding W into geometric series, which has nonnegative coefficients). Each nonterminal transition advances at least one active clock. Thus for coefficient z^i w^j of terminal density, only terms with each g≤max(i,j) can occur, in finitely many paths and boundedly many gap choices. By Tonelli and the exact joint conditional distribution in step4, its integrated coefficient equals the event that the terminal clocks equal i,j. Disjoint paths/gaps exhaust those histories. Equivalently analytic power series of the terminal probability generating function uniquely determines the coefficients. This proves (2); putting z=w=1 and applying probability transform yields (3),(4) without any differentiation under singular integrals.

For a singular copula, start with the actual uniform-pair measure dC at (1,1), and use the same gap multiplier W with restricted successful outgoing pair measures and map to updated coordinates, retaining the nonupdated coordinate. This gives (1) as equality of measures, (2) as coefficient of terminal total mass, and (3) as terminal rectangle mass. No density claimed in singular case. All stopping-time/clock proof remains unchanged.

## Check against exact source formulas n=m=2

Let c be the copula density and fix i,j≥2. The only paths from (1,1) to (2,2) are two single moves in either order and one diagonal move. If i<j, first gap i−1 and second gap j−i, so conditioned on (U_1,V_1)=(u,v) the probability is C(u,v)^{i−2} (v−C(u,v)) v^{j−i−1}(1−v). Integrate against c(u,v)du dv. For i>j exchange coordinates and times. If i=j, one gap i−1 with probability C(u,v)^{i−2}(1−u−v+C(u,v)). These exactly reproduce original Theorem2.2. At z=w=1 the terminal density from (5)–(6) is, writing x,y for uniformized terminal values,

  ∫_0^x∫_0^y c(u,v)/(1−C(u,v)) [
    c(x,y) + A(x,v)/(1−v) + B(u,y)/(1−u)
  ] dv du.

Indeed the first-only-then-second path integrates the original c(u,v)/(1−C(u,v)) times A(x,v), then the final active second coordinate density factor 1/(1−v); reversed path analogous; diagonal path is c(x,y). Before transform, the corresponding integrand with initial original density f(u,v), replacing C by F and the uniform marginal outgoing factors by f_Y(y), f_X(x), is precisely the printed Corollary2.13 p1489. This gives check of factors and correct frozen-coordinate rule. At independent copula C(u,v)=uv the transform necessarily factors into the two univariate record laws by independence of full sequences; pure n=m=1 gives zw c; for m=1 the single-coordinate update ignores subsequent Y correctly. No model-specific formulas or simulation required.

## Related Work

Bayramoglu's earlier [2016 paper](https://doi.org/10.1007/s00184-016-0575-y), Definition 1 and Lemmas 1–2, uses geometric waiting and conditional sampling for a record scheme that accepts a pair exceeding the most recently accepted entire vector. The stored value of an unrecorded coordinate can decrease under that scheme. Here both coordinates instead retain their own prior maxima and separate target counts. Those geometric-waiting ingredients, classical record theory (Arnold, Balakrishnan and Nagaraja's [Records](https://doi.org/10.1002/9781118150412), 1998), and the source's known small-order cases are credited. The new contribution is a finite joint recursion for arbitrary separate target orders.

The author's [institutional publication list](https://avesis.yildiz.edu.tr/kemalbay/yayinlar) contains the May 2018 abstract *The Joint Distribution of Marginal Records in Extended Bivariate Random Sequences* and the June 2019 abstract *Component-wise Records of Bivariate Random Sequences*. Their complete texts were not accessible, and the metadata do not establish an earlier general-order solution. The 2020 [North-east bivariate records](https://doi.org/10.1007/s00184-020-00766-2) addresses a distinct notion of record according to its abstract, with full text unavailable. The 2025 work [Joint space-time modelling for upper daily maximum and minimum temperature record-breaking](https://arxiv.org/abs/2505.24436v1) concerns a different binary-indicator space-time regression model. No earlier exact all-order solution was found in the accessible sources.

## AI Usage and Reviewers

OpenAI Dot developed the finite recursion, joint transform and proof. A separate OpenAI Dot mathematical research agent independently checked all formulas, exact original question and related-work scope. No human or formal proof-assistant verification is claimed.
