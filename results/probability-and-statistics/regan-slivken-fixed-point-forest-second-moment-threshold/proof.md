# Proof of the exact second-moment threshold

For the Regan–Slivken bump tree of intensity 0<α≤1, the total number D_α of vertices including the root has finite second moment if and only if α≤1−(log 3)/2. Here is the full proof, retaining both sides of the comparison and the critical estimate.

## 1. Exact ordered-pair expansion
Use the original bump rule: choose a level-zero atom at x; delete it and lower by one the level of all atoms strictly to its left. Points shifted to negative level can never be bumped, so keeping only nonnegative levels is equivalent. Almost surely all coordinates distinct across the countably many Poisson rows. For a finite set A of distinct marked atoms, sort its coordinates z_1>...>z_m; write k(z_j) for the initial row. A is the bumped set of a descendant vertex iff
  0 ≤ k(z_j) ≤ j−1 for all j.
Necessity follows because at the bump of x, its initial row must equal the number of earlier bumped atoms strictly to the right of x. Conversely, build the chronological order uniquely by descending-coordinate insertions: start with z_1; insert z_j after exactly k(z_j) of the existing j−1 points (those are all larger than z_j). Inserting smaller points does not change the required number of larger preceding points for any larger one. Hence the final order has precisely the required number for each point and is bumpable, proving sufficiency/uniqueness. This is the complete-index correspondence in Regan–Slivken Lemma 6; our proof restates it for the continuous configuration. Distinct bumpable orders are distinct abstract tree paths/vertices by the construction. Empty set corresponds to root. No independence of sibling subtrees is used.

The number D_α² counts ordered pairs (A,B) of these sets. Stratify by n=|A∪B| and read union atoms in descending coordinate order. Each atom has one of three membership types A-only, B-only, shared. At a stage with a earlier atoms in A and b in B (counts of strictly larger coordinates), the numbers of allowed initial levels for next atom are respectively
  a+1,  b+1,  min(a,b)+1.
The update of (a,b) is (+1,0),(0,+1),(+1,+1). No further compatibility restriction: the insertion-rank proof works separately for each set, even if they reuse an atom, since the rank assigned to the shared atom must satisfy both bounds and may correspond to different chronological positions in the two paths.

Let W_n be the sum over all length-n paths of products of these weights, starting a=b=0 (W_0=1). Campbell's factorial moment formula for the marked Poisson process on [0,1]×N_0, with intensity α dx times counting measure, yields exact series
  E_α[D_α²] = Σ_{n=0}∞ (α^n/n!) W_n.
Indeed for each membership sequence and fixed allowed marks, the expected number of distinct ordered coordinate tuples x_1>...>x_n satisfying those marks is α^n times the simplex volume 1/n!, including repeated row labels via the Poisson factorial measure. For each n all marks are ≤n−1, so only finitely many rows/choices matter. Tonelli for nonnegative terms justifies the full expansion and permits ∞. There is no factorial over individual a,b because the union coordinate order is unique; each ordered (A,B) appears exactly once. This refines original equations (14)–(24), which bounded the number of joint complete index patterns by binomial estimates.
For sanity W_0=1, W_1=3. After one A-only/B-only step total next weight4 each; after shared step total next weight6. Thus W_2=14; the symmetrized comparison below gives 15. All terms exactly computable by finite path-count recurrence.

## 2. Symmetrized ideal model and its exact radius
Write k=a+b+2 and d=a−b. Shared weight is (k−|d|)/2. In the ideal comparison replace it by k/2, leave weights for the two single types unchanged. Let S_n be the ideal path-weight sum. Aggregate the two single types as S whose total weight is k; common type C has weight k/2. Under S, k→k+1; under C, k→k+2. Weight sums of all future continuations depend only on k, not d. For a generic initial k≥1 define S_n(k), so S_n=S_n(2). Then
  S_0(k)=1,
  S_{n+1}(k)=k S_n(k+1)+(k/2) S_n(k+2).
The exponential generating series F_k(t)=Σ S_n(k)t^n/n! formally satisfies F'_k=k F_{k+1}+(k/2) F_{k+2}, F_k(0)=1. Let f(0)=1, f'=f²+f³/2. The formal series f(t)^k satisfies exactly this system; coefficient induction in degree (for all integer k simultaneously) proves equality of formal series. All coefficients nonnegative. For t≥0 less than the blowup time, the power series converges and equals the ordinary ODE solution: Picard polynomials f_0=1, f_{r+1}=1+∫_0^t(f_r²+f_r³/2) have nonnegative increasing coefficients stabilizing in each fixed degree, and f_r(t)≤f(t) on the existence interval. Monotone convergence and the integral equation yield f by uniqueness. Thus F_2(t)=f(t)² for 0≤t<t_* and has positive radius exactly t_* since f diverges there. Integrating the separable ODE,
  t_* = ∫_1^∞ du/(u²+u³/2) = 1 − 1/2 log3.
For all t<t_*,
  t_*-t = ∫_{f(t)}^∞ du/(u²+u³/2) ≤ 1/f(t)²,
so F_2(t)≤1/(t_*-t). In particular for n≥2 and t_n=t_*(1−1/n), positivity gives
  t_*^n S_n/n! ≤ (t_*/t_n)^n F_2(t_n) ≤4n/t_*.
Since W_n≤S_n, E D_α² finite for α<t_*. Need prove divergence α>t_* and convergence at critical α=t_*. The latter does NOT follow from same radius and is established below.

## 3. Exact change of measure on length-n histories
For a type word T=(T_1,...,T_n)∈{S,C}^n, let c_j count C among first j, k_j=2+j+c_j, j=0,...,n. Its ideal weight is
  w(T)=2^{-c_n} ∏_{j=0}^{n−1} k_j,
and Σ_T w(T)=S_n. Draw T from probability w(T)/S_n. Conditional on T, choose the recipient of each single event via probabilities (a+1)/k and (b+1)/k based on current (a,b). Both counts increment on each shared event. This exactly samples the refined ideal path according to its ideal product weight divided by S_n: aggregated k depends solely on the type word, and splitting the single weight multiplies by recipient probabilities; not an assumption about the actual source tree. The actual-to-ideal ratio on this path is
  Q_n=∏_{j:T_{j+1}=C} (1−|d_j|/k_j),  0≤Q_n≤1,
and hence exact W_n/S_n=E_ideal Q_n. Every factor positive since |d|≤k−2. Two bounds on this ratio produce the exact threshold.

## 4. Lower comparison: same exponential radius
Fix δ∈(0,1). We give a lower bound uniform in every fixed type word of length n≥M, where M will depend only on δ. In the first M events, force every single recipient to keep |d|≤1 (choose the smaller count when unequal, one chosen side at tie). Conditional probabilities of each prescribed move are at least 1/4: if |d|≤1 then the smaller weight is (k−|d|)/(2k)≥1/4. Thus forced-prefix event has probability≥4^{-M}; every common ratio in this prefix is ≥1/2, so prefix factor≥2^{-M}. After M events r=d/k has |r|≤1/k_M≤1/(M+2).

Now condition on any such prefix and the entire type word. At a single event k→k+1 and d→d+ε, where ε∈{±1} has conditional mean d/k=r. Therefore E[r'|past]=r and Var(r'|past)=(1−r²)/(k+1)²≤(k+1)^{-2}. At common event k→k+2, d unchanged, so |r| shrinks. For j=M,...,n,
  Z_j = r_j² + Σ_{s=j}^{n−1}(k_s+1)^{-2}
is a nonnegative supermartingale: the deterministic remainder removes (k_j+1)^{-2} at each step, paying for the possible increase in conditional second moment. Also
  Z_M ≤ (M+2)^{-2} + Σ_{s=M}∞(s+3)^{-2} ≤ 2/(M+1).
The maximal inequality for nonnegative supermartingales gives P(sup_{M≤j≤n}|r_j|>δ)≤2/[(M+1)δ²]. Choose M so this is at most 1/2. With conditional probability≥1/2, every subsequent shared event has ratio≥1−δ, and the total remaining product is ≥(1−δ)^n. Thus for n≥M,
  W_n/S_n ≥ (1/2)8^{-M}(1−δ)^n.
This bound holds for every type word and every forced-prefix history, so averaging with the ideal type law preserves it. If α>t_*, choose δ>0 so α(1−δ)>t_*; the positive ideal series at α(1−δ) diverges by its radius, so the exact actual series diverges. No unproved typical-imbalance approximation or exchange of asymptotic and path-dependent weighting is needed.

## 5. Upper comparison at the critical radius
We prove W_n/S_n ≤ C exp(−c n^(1/3)) for all sufficiently large n, which is enough since t_*^n S_n/n! ≤4n/t_*.

### 5.1 Ideal types have both kinds in long late intervals
For an index j in the second half (j≥ceil(n/2)), condition on all type bits other than T_j. Compare otherwise identical words with C and S at j. In the C word each subsequent k_l is +1 larger than in the S word, l=j,...,n−1; k_l before j unaffected. The ratio of their weights is
  w(C)/w(S) = (1/2)∏_{l=j}^{n−1}(1+1/k_l^{(S)}).
It lies in [1/2, e²/2], since k_l≥l+2, there are ≤n factors and each reciprocal ≤2/n. Thus the conditional probabilities of either type are at least η=1/10 (for example 1/3 lower for C, 1/(1+e²/2)>1/10 for S). By averaging over unobserved bits the same bounds hold under arbitrary partial conditioning on other types. This eliminates any iid-type assumption.

For any fixed interval of m late positions, probability of fewer than η m/2 singles is ≤exp(−c_η m), and similarly for common. To justify, reveal the positions in order; each conditional success probability at least η. Then E exp(−s count)≤(1−η+ηe^{−s})^m for s>0 by iterated expectation; choose small s for Chernoff, giving strict exponential. Take L=floor(n^{2/3}) and partition as many full blocks of length 2L as possible inside late positions. For sufficiently large n there are B≥c_0 n^{1/3} blocks. Call a type word good if in every block the first half contains ≥η L/2 single events and the second half ≥η L/2 common events. By union bound, probability of bad type word is ≤2B exp(−c_η L). (No requirement on other types in those halves.)

### 5.2 Uniform imbalance penalty for every good block
Condition on an exact good type word and arbitrary recipient history before a block. At a single event, if d≠0 the magnitude |d| increases by 1 with conditional probability (1+|d|/k)/2≥1/2 and otherwise decreases by1; at zero it necessarily increases to1. Common events preserve d. Consequently, on the clock counting singles in that block, |d| stochastically dominates the reflected simple symmetric walk R=|Z| from 0 if initial |d| even, 1 if odd. A pathwise coupling uses a common uniform variable for upward/downward decisions at each single; both magnitudes have matching parity at each stage. If equal, actual upward probability at least baseline; if unequal their difference is at least2, so one-step moves by ±1 cannot reverse order; at 0 both reflect up. The reflected baseline has the law of absolute value of a standard symmetric walk Z starting at the chosen 0 or1. This holds independent of the history and for any deterministic type word timing. The events below only concern baseline and hence can be used to bound marginal actual probabilities through this coupling.

Let q be the number of singles in first half, q∈[η L/2,L]. Uniformly in q and parity start, there exists p_0>0 for all sufficiently large L such that P(|Z_q|≥4√L)≥p_0. Indeed q→∞ uniformly in this interval, threshold standardized by √q bounded by 4√(2/η) (plus bounded initial shift); the usual CLT at a slightly larger fixed threshold gives a fixed positive lower bound. The future ≤L single increments are independent centered signs. Kolmogorov maximum inequality gives probability ≥3/4 that their maximal absolute partial sum is ≤2√L, since sum of variances ≤L. On the combined event, of probability at least 3p_0/4, |Z|≥2√L throughout the second half, including at the unchanged intermediate positions corresponding to C. By domination the same lower magnitude bound holds for the actual d. This probability lower bound is uniform for all initial actual d (even large), all good type words, and all prior history, not a stationarity claim.

Each second-half shared ratio on this event is ≤exp(−|d|/k)≤exp(−2√L/(2+2n)), because k≤2+2n. There are at least η L/2 such events. Thus their product ≤ exp[−η L^(3/2)/(2(n+1))] ≤exp(−η/8) for all sufficiently large n (L≥n^{2/3}/2). All remaining factors ≤1. So the conditional expectation of the whole block product is ≤θ=1−(3p_0/4)(1−exp(−η/8))<1 uniformly in the history. This does not claim that factors or blocks are independent. Iterate conditional expectation from the last block backward, treating preceding products as measurable nonnegative quantities; the total product in B selected blocks has expectation≤θ^B. Factors outside selected blocks only decrease it.

### 5.3 Critical finiteness
For good exact types E[Q_n|T]≤θ^B; for bad types ≤1. Therefore W_n/S_n≤θ^B+2B exp(−c_η L)≤C exp(−c n^{1/3}). Combine with the ideal coefficient bound to obtain
  t_*^n W_n/n! ≤ C' n exp(−c n^{1/3}),
a summable sequence. Critical second moment is finite (no logarithmic ambiguity). The comparison also gives absolute summability with any additional fixed polynomial n^m multiplier at t_*, hence all left derivatives of the moment series at the boundary have finite limits. We only need finiteness itself, and do not claim analytic extension: divergence immediately above t_* precludes real-analytic continuation via the same nonnegative series. No exact critical coefficient equivalent or optimal stretched-exponential exponent asserted.


The first-moment formula and the preliminary second-moment bounds are due to Regan and Slivken. Their earlier 2018 p.11 closing paragraph and revised 2019 p.13 closing paragraph pose this same location question. The exact threshold is a statement about the moment, not about almost-sure occurrence of infinite trees.
