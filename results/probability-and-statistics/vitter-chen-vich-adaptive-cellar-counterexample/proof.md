# Adaptive cellar allocation beats varied-insertion coalesced hashing (1985)

Primary [Vitter–Chen 1985, Conjecture p. 494](https://kuscholarworks.ku.edu/bitstreams/32140457-99a0-4011-a498-0be9be8ad34e/download#page=5), [publisher](https://doi.org/10.1137/0214036). See [typeset proof](note.pdf).

## Result
For M=N=200,000 address slots and a single cellar slot (table size M+1), one admissible adaptive insertion algorithm has strictly smaller expected number of probes in both successful and unsuccessful searches than VICH. Same algorithm works for both objectives, no tradeoff. In fact for large M there is an advantage of order at least log M/loglog M in the sums of probe counts, equivalently at least order log M/(M loglog M) in mean probe counts, for both metrics. This refutes the original globally optimum assertion, not the source's correctly proved cellar-first theorem.

## Model and common no-cellar reference
A chain starts at an occupied address slot, each later record occupies address (A) or cellar (C) slot and has its hash origin at an A slot weakly earlier in that same chain. All inserted records are distinct keys, independent uniform hash address, and searches exactly as in source. Denote by a the number of occupied A slots, by c∈{0,1} the number of occupied C slots, and by a_i the A-slot counts of chains. Total record count t=a+c. Let U_t be sum of unsuccessful probes over M possible hash addresses, S_t the sum of successful probes over t existing records. At final N=M dividing by M gives both expected average probe counts. 
No-cellar reference can use all M address slots, never cellar. It places each collision in a free A slot, inserted immediately after hashed address (EICH/early insertion); free hash address creates singleton. Choice of free A location arbitrary adaptive, as all future hashes independent uniform. We will compare both VICH and our policy to this same reference expectation, since its aggregate evolution is independent of choice of free A address. No-cellar reference feasible until t=M inclusive.

Every policy considered is EICH before its first/only C use, uses C only at a chain head and inserts it immediately after that head, then thereafter inserts an A immediately after hashed address except at that head (insert after its C). Thus C, if used, always lies right after the head and before all other A slots. This is precisely VICH's chain-order rule in the one-C setting (VICH chooses to use C on first collision). It is admissible also with later C use: insertion preserves all old record locations and relative chain order; after one C used all other colliders use free A slots. No extra link is used. Our protected-address decision and root hash counts can be recomputed by scanning existing keys during insertion, so no additional permanent per-slot link fields or record movements; only insertion time may increase, not an objective in original conjecture.

## Exact unsuccessful-search gain from one postponed cellar use
Put P=∑_i binom(a_i,2). Given C at head block, U=M+P+c: each unoccupied A needs 1 probe, occupied A needs suffix chain length, sum of A suffix lengths within chain is a_i(a_i+1)/2, and single C adds exactly1 (only head search crosses C). Equivalently inserting A into chain after all C adds exactly a_i to U, irrespective of placement among A; a new A singleton adds0. At no-C expansion every step increments a by1, and
E[P_next|state]=(1+2/M)P+a/M
because collision in chain i occurs with probability a_i/M, increments P by a_i, and ∑ a_i²=a+2P. 
Consider a stopped policy spending its only C at a head collision with a_i=A, at insertion number τ, followed by no additional C. Let H=N−τ subsequent insertions. Compare reference which agrees before τ, uses A at same collision, and no C after. Conditional on pre-state and current hash, reference has P larger by A immediately after insertion, its a larger by1 forever, because subsequent insertions always occupy A. Recurrence for difference gives ΔP_H=η₂^H A+(η₂^H−1)/2, η₂=1+2/M. At end actual C contributes1 to U, reference contributes0. Thus conditional gain (reference U minus actual U) is exactly
G_U(A,H) = (A+1/2) η₂^H − 3/2.
This expression does not depend on other state details. Up to the random stopping time both policies can be coupled identically. On no C use there is no gain. Taking expectations gives exact unconditional expected gain over the common no-cellar reference, via conditional expectation (no optional-stopping subtlety, finite N).

For VICH, the C is spent on the first collision, at which time all chains have a_i=1. Hence G_U≤(3/2)(η₂^M−1)<(3/2)(e²−1)<10 (e<11/4). If no collision there is zero gain. The upper bound is uniform M.

## Exact successful-search gain
In each chain, for each A slot h let d_A(h) count later A records whose successful search path traverses the cut immediately following h. In other words, among A records r whose hash position is at or before h, count those placed after h, ignoring C slots. Let Q_A=∑_{h in A} d_A(h). Let d_all count paths of all records similarly. Every C record at chain head block crosses exactly the head A cut, hence ∑_A d_all=Q_A+c. If hash h occupied, immediate insertion after h increases S by 2+d_all(h): the new record needs 2 probes and each previously stored record spanning that cut gains one probe. If C already immediately follows h=head, inserting A just after C instead has the same increase: new search costs one extra probe but exactly one prior C record does not cross the later cut. All other old paths span both or neither cut. New free-address singleton increases S by1. Thus conditional expected one-step increase, independent of which free A/C is selected under specified placement rule, equals
E[S_{t+1}−S_t | state]=((M−a)+2a+Q_A+c)/M = 1+(t+Q_A)/M.
The equality holds even at the step on which adaptive C decision is made, for every possible current hash.

For A collision in this rule new A is immediately after h in A-subsequence. It increments Q_A by d_A(h)+1, since existing spanning A-record paths gain one A cut and new record traverses head cut. C collision leaves Q_A unchanged; free A singleton leaves Q_A unchanged. In a no-more-C phase, conditional recursion is
E[Q_{A,next}|state]=η₁ Q_A+a/M, η₁=1+1/M,
and a increases deterministically by1 per insertion. For above stopped policy, the reference and actual immediate S increases are identical at τ; ΔQ_A immediately after τ is d+1, d=d_A(head). Reference exceeds actual a by1, thus after j more steps the conditional expectation difference in Q_A is (d+2)η₁^j−1. Every subsequent S increment has expectation difference equal to previous difference in Q_A divided by M (both at same total t). Sum over j=0,...,H−1 gives exact conditional gain in final S,
G_S(d,H) = (d+2)(η₁^H−1)−H/M.
For VICH spend C at first collision, d=0 (all singleton). Then G_S(0,H) increases in H because difference per unit [2η₁^H−1]/M>0, and H≤M, hence
G_S≤2(η₁^M−1)−1<2e−3<5/2.
This bound holds on all collision paths. Common no-cellar reference has aggregate expected U and S given by these same recurrences for every adaptive free A selection, so comparisons are to same exact expectations.

## Explicit adaptive algorithm and probability
Set M=N=200000, one C. Protect fixed M/4 addresses, meaning during first t0=M/10=20000 insertions every overflow A slot is chosen from complement of protected set. This is always possible: only t0 records by then, complement has 3M/4 slots. First hit to any protected hash address creates singleton chain at that address; every subsequent hit to that same address inserts an A-record immediately after its chain's head in A-subsequence. In particular any protected address with at least two hashes by t0 is a head of a distinct chain of size ≥2, and its d_A(head)≥1. Nothing can reduce either size or d_A(head) under later chain insertions, and the head remains head.

Continue to avoid C until the first hash (if any) in insertion numbers t0+1,...,M/5 hits the head of any protected chain with ≥2 records hashed to that head. Use C there, immediately after head. If no such head hit in this interval, never use C. All other collisions use A slots, before C-use earliest after hash, after C-use same placement rule as above. If want an operational exact test without recording set at t0, simply scan current chain for number of records with hash equal to the protected head and test ≥2. This only enlarges the success event relative to hitting one of the K heads already qualifying at t0. Since N=M, always enough slots even if C never used.

Let X_j be number of hashes among first t0 at protected address j, K=∑_{protected}1[X_j≥2]. Marginal X_j~Bin(t0,1/M). For M=200000, t0−1≥M/11, and Bernoulli gives (1−1/M)^{t0−2}≥9/10. Hence
P(X_j≥2)≥P(X_j=2)=binom(t0,2)M^{-2}(1−1/M)^{t0−2}≥9/2200,
μ=E K≥9M/8800>204.
Pairwise indicators have nonpositive covariance: conditional on X_j=x, X_l~Bin(t0−x,1/(M−1)), so its ≥2 probability decreases in x; covariance of increasing and decreasing functions of same scalar nonpositive (independent-copy identity). Consequently Var K≤μ. Chebyshev P(K≥μ/2)≥1−4/μ>.98, so P(K≥100)>.98. Independent next M/10 hashes miss all these heads with conditional probability (1−K/M)^{M/10}≤e^{-K/10}≤e^{-10}<1/1024. Therefore actual C-use event has probability >.97. On every C use A≥2, d≥1, H≥4M/5. 

For U: η₂^H≥sum_{j=0}^4 binom(H,j)(2/M)^j ≥∑_{j=0}^4 (1598/1000)^j/j! > 24/5 (exact elementary rational sum; H−3≥799M/1000). Thus G_U≥(5/2)(24/5)−3/2=21/2=10.5, expected gain >.97*10.5=10.185>10.
For S: use binomial first three nonconstant terms of (1+1/M)^H. Then
G_S≥2H/M+3 binom(H,2)/M²+3 binom(H,3)/M³ ≥2(4/5)+(3/2)(799/1000)²+(1/2)(799/1000)³ >14/5=2.8.
Expected gain >.97*2.8=2.716>2.5.
Both expected gains exceed VICH's respective upper bounds. Thus original conjecture false with strict advantage of SAME policy for both metrics. Numerical gains are on sums of probes; divide by M or N=M to get mean. No insertion-runtime improvement claimed.

## Larger asymptotic separation
The policy can instead require L prior hashes at head, where L=floor(log M/(2 loglog M)) for sufficiently large M (take M divisible20). Same protection, t0=M/10 and target window ending M/5. For t0−L+1≥M/11, X_j binomial probability exactly L ≥(9/10)/(11^L L!) by Bernoulli. E K≥(9/40) M/(11^L L!) grows at least M^{1/2+o(1)}, since L!≤L^L. Pairwise covariance still nonpositive via same conditional binomial monotonicity. Thus P(K≥μ/2)→1 and hit among next M/10 with probability→1. Heads then have A≥L, d≥L−1, H≥.8M. G_S≥(d+1)H/M≥.8L, G_U≥A−1≥L−1. VICH's gains bounded by above constants, hence both probe-sum improvements are Ω(log M/loglog M), probe means Ω(log M/(M loglog M)). Do not claim optimal scale or practical insertion speed.
