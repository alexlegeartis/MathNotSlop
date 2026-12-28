# Exact cycle-entry law for the random basic walk on a complete graph (White 2012)

## 1. Exact historical question and model

David White, *Traversals of Infinite Graphs with Random Local Orientations*, Wesleyan University MA thesis (May 2012), arXiv:1308.1041v1 (5 August 2013), printed p60, PDF p66, https://arxiv.org/pdf/1308.1041v1#page=66, Conjecture 5.3:
"The expected number of arcs traversed by a random basic walk on K_n is 1.8 ∗ n as n → ∞."
The source pp62–63 (PDF68–69) proposes but does not complete a coupling to a birthday problem with cyclically chosen rooms and refers to a numerical recursion by Danny Krizanc and Sunil Shende. The displayed coefficient 1.8 agrees with the exact coefficient rounded to one decimal place; we determine the exact coefficient and prove the proposed scaling law for the actual walk. Literal asymptotic equivalence to 1.8 n has a small correction (about 0.42% relative to 1.8).

Primary model (§2 printed pp7–9, PDF13–15): each vertex v has independently random uniform labeling of its outgoing arcs by {1,...,deg(v)}. If the walk moves from v under label i to w, the next label at w is (i mod deg(w))+1; the carried label is the label of the edge at its origin, not at the destination. On K_n every degree d=n−1, so port label increments globally modulo d. This is NOT a random rotation system following a destination vertex's own incoming port (which would be a different model). The walk is deterministic once labels, start and port fixed. We consider the fixed start vertex and port as in source; symmetry makes limit independent of their values. Distinct labeled arcs correspond exactly to states (vertex, outgoing port); at first repeated state the subsequent path cycles. Number of distinct arcs traversed before repetition is T, defined below; including the first repeat adds at most one.

## Theorem

Let V_t be the vertex after t steps, port_i(t) cyclic with period d=n−1, and
    T_n=min{t≥1: V_t=V_s for some 0≤s<t with t−s∈d N}.
This is the number of distinct directed arcs used prior to the first repeated arc (and ≤n(n−1)). Then for every x≥0,
    P(T_n/n>x) → S(x)=exp(−∫_0^x floor(u) du).
With k=floor(x),
    S(x)=exp(−k(k−1)/2−k(x−k)).
Moreover T_n/n is uniformly integrable (all fixed moments are possible by the same tail argument), and
    E T_n ∼ C n,
    C=1+∑_{k≥1} exp(−k(k−1)/2)(1−exp(−k))/k
     =1.807553591793614... .                              (1)

Thus Conj5.3 is rigorously resolved with the exact coefficient; positive linear scaling and rounded 1.8 correct, literal 1.8 not exact. The source's proposed cyclic-room birthday model has exactly this limit, and we justify comparison without treating trajectories as iid. The proof also yields exact limiting distribution of the cycle length on K_n (companion, not a separate count).

## 2. Deferred labels and an auxiliary depletion walk

Fix V_0. Before a repeated state, at each step from V_{t−1} the outgoing port has not been used there. Conditional on the entire explored trajectory, its destination is uniformly distributed among all as-yet unused outgoing neighbors, by independent uniform labelings. Since a permutation of labels assigns each directed arc one port, a previously used outgoing directed arc is forbidden for the new port. Thus before repetition we can generate vertices by sampling from unused outgoing arcs rather than from full iid labels.

For a rigorous comparison extending beyond the first port repetition, define Y_0=V_0 and an auxiliary walk Y_t, which chooses uniformly an unused directed arc from its current source (irrespective of port phases), until a visit-count cap. Fix L=floor(n/8). Let
    N_v(t)=#{0≤s≤t:Y_s=v},  τ=inf{t≥0: max_v N_v(t)>L}.
For t−1<τ, draw Y_t uniformly outside
    F_t = {Y_{t−1}} ∪ {Y_{i+1}:0≤i<t−1 and Y_i=Y_{t−1}}.
Every such step uses a directed edge not used before (no self-loop). On this event |F_t|≤L+1≤n/2 for large n, so draw is possible. Once τ≤t−1, draw Y_t uniformly from all n vertices, independently at each step (this fallback is only for bounding the auxiliary process; not the source walk). For every t≥1 and vertex y,
    P(Y_t=y | Y_0,...,Y_{t−1}) ≤ 2/n.                    (2)
Up to τ or the first repeated vertex-port state, whichever occurs first, this auxiliary walk couples exactly to the actual basic walk by deferred assignment of fresh port destinations. Labels not yet queried may always be completed to independent uniform permutations in the usual deferred-revelation construction.

Write
    T^Y=min{t≥1: Y_t=Y_{t-jd} for some 1≤j≤floor(t/d)}.
Then the coupled T_n and T^Y agree up to the cap: for every horizon M,
    |P(T_n>t)−P(T^Y>t)| ≤ P(τ≤M) for 0≤t≤M.             (3)
No claim about Y after τ or about actual process after its cycle is needed.

### Cap probability

Inequality (2) implies for any fixed vertex and any L distinct positive times, the probability of visits at all those times ≤(2/n)^L by iterated conditioning. If τ≤M, some vertex received at least L visits among positive times 1,...,M (the initial deterministic visit contributes at most one). Union over vertices and L-subsets gives
    P(τ≤M) ≤ n binom(M,L)(2/n)^L
             ≤ n (2e M/(nL))^L                           (4)
when M≥L; zero otherwise. In particular with M=A n log n, A>0 fixed, the right side is exp(−Ω(n log n)), uniformly for smaller horizons. It suffices far beyond the fixed linear horizon.

## 3. Fixed-horizon collision hazard

Let H_{t−1}=σ(Y_0,...,Y_{t−1}). On survival T^Y>t−1, the b_t=floor(t/d) vertices in the set
    A_t={Y_{t-jd}:1≤j≤b_t}
are all distinct, since they share the port phase and there has been no earlier repeat. Before cap, the conditional failure probability at step t is exactly
    h_t=(b_t−|A_t∩F_t|)/(n−|F_t|).
After cap, uniform fallback makes h_t=b_t/n exactly on survival. For t≤Cn and large n the b_t are bounded by C+2, and before cap,
    |h_t−b_t/n| ≤ 2b_t |F_t|/n² + 2|A_t∩F_t|/n.          (5)

We prove the expected right side, restricted to survival and pre-cap, is O_C(n^{-2}). No renewal-independence approximation is used.

First, the unconditional expectation of |F_t| on pre-cap histories is at most 1+2(t−1)/n=O_C(1): for each i<t−1 the probability of Y_i=Y_{t−1} is ≤2/n by conditioning at the latter time and (2). The bound is trivial for t=1.

Next fix one s=t−jd, j≥1 (j≤b_t). For d≥2, s<t−1. The probability Y_s=Y_{t−1} is ≤2/n. The other way Y_s∈F_t is via at least one earlier departure i<t−1 such that
    Y_i=Y_{t−1}, Y_{i+1}=Y_s.                            (6)
If i+1=s, there is just the first equality, probability ≤2/n, and such i unique if it exists. If i=s, then the second equality requires a self-loop at step i+1, forbidden before cap. If i+1=t−1, the first equality requires a self-loop at step t−1, likewise impossible on the pre-cap event. Otherwise the four indices i,t−1,i+1,s are distinct. Their two equalities have probability at most (2/n)^2: reveal vertices chronologically; at the later time of each equality the earlier value is already known and conditional mass≤2/n. The two later times are distinct, so iterate the conditional probability bounds. This argument also allows index zero, since its vertex is known. Thus by union bound over i,
    P(Y_s∈F_t, τ>t−1) ≤ 4/n+4(t−1)/n² = O_C(1/n).
Sum over b_t=O_C(1) possible s to deduce E[|A_t∩F_t|; T^Y>t−1, τ>t−1]=O_C(1/n) (set cardinality no larger than the corresponding sum of indicators). Inserting in (5),
    E[1_{T^Y>t−1}|h_t−b_t/n|] ≤ O_C(n^{-2}),            (7)
with zero deviation after cap as noted. This is the needed control of deterministic exclusions; an arbitrary iid coupling with O(1) changed vertices by itself would not suffice.

Write f_n(t)=P(T^Y>t), f_n(0)=1. Conditional survival gives
    f_n(t)=(1−b_t/n) f_n(t−1)+ε_t, |ε_t|≤O_C(n^{-2}).
Iterating and using factors in [0,1] at t≤Cn yields
    f_n(t)= ∏_{s=1}^t(1−floor(s/d)/n)+O_C(1/n).          (8)
For t=floor(nx), x fixed, the log of the product is
    −(1/n)∑_{s=1}^t floor(s/(n−1))+O_C(1/n).
The sum is a Riemann sum tending to ∫_0^x floor(u)du: d/n→1, the floor functions differ only near the finitely many integer thresholds on [0,C], which changes the sum by o(n). More explicitly one may count full blocks of d consecutive s, with at most O_C(1) boundary index changes. Formula (3) and cap bound prove the distribution limit for the actual walk.

The source's independent cyclic-room model Z has exactly a product of the form (8), using n rooms and n possible independent values in each. Our result rigorously compares its limiting survival to the actual dependent graph walk; we credit the conjectured model, not an independent discovery of the room-model idea.

## 4. A two-step estimate proves uniform integrability

A distributional limit alone is insufficient to identify the mean because T_n can be of order n². We need tails uniformly.

Consider a pre-cap, surviving history at time t≥d. The specific earlier vertex y=Y_{t+2-d} is already known and has the same next port phase as the vertex at time t+2. The ordinary depletion choices from current source Y_t forbid at most L+1 candidates for z=Y_{t+1}. Also at most L distinct sites z have previously used an arc z→y, because the number of arrivals to y is at most its visit count. Exclude these and exclude z=y. Thus there are at least n−2L−2≥n/2 possible allowed intermediate vertices z for which the directed arc z→y is unused. The choice at time t+1 is uniform among its allowed vertices, so it selects an eligible z with probability at least 1/2. If repetition or cap already occurs at t+1, the event of continued survival without cap has failed. Otherwise z remains an available source, and its arc to y is still unused: the newly used arc has source Y_t≠z. Since z≠y, y is an allowed next destination and has conditional probability at least 1/n. On choosing y at t+2, vertex and port phase coincide with the earlier t+2−d state. Hence uniformly over pre-cap surviving histories,
    P(T^Y>t+2, τ>t+2 | H_t) ≤1−1/(2n) on {T^Y>t,τ>t}. (9)
We have explicitly included the possibility of cap at the intermediate step as failure of joint survival, so no conditioned-on-no-cap lower probability is asserted improperly.

Starting at t=d and iterating over pairs (using monotonicity for odd times) gives
    P(T^Y>t,τ>t) ≤ (1−1/(2n))^{floor((t−d)/2)}
                  ≤ exp(−(t−d−2)/(4n)),   t≥d.          (10)
In the coupling this bounds the actual survival, up to P(τ≤t). Thus with M=floor(A n log n), A any fixed constant, for d≤t≤M,
    P(T_n>t) ≤ exp(−(t−d−2)/(4n))+exp(−Ω(n log n)).       (11)
For larger t, T_n≤n(n−1) deterministically and survival ≤P(T_n>M), which by (11) is O(n^{−A/4}) plus the negligible cap bound. Choose A>8 (e.g. 16). Then normalized expectation contribution beyond M is at most n P(T_n>M)→0. For the range Cn≤t≤M, divided-by-n tail sum of the exponential bound is O(exp(−(C−1)/4)) uniformly for large n, and the cap term contributes o(1). The contribution C P(T_n>Cn) is similarly small as C→∞. This proves uniform integrability of T_n/n; for any fixed higher moment one may increase A.

Therefore E T_n/n→∫_0∞S(x)dx. Integrate piecewise: interval [0,1] contributes one, and [k,k+1] contributes exp(−k(k−1)/2)(1−exp(−k))/k. This is (1).

The first three terms after the leading one have sum
    1−a/2−a³/6−a⁶/3, a=e^{−1}<3/8.
Using a<3/8 bounds this sum below by 1−3/16−(3/8)³/6−(3/8)⁶/3>0.8, so C>1.8 rigorously (not relying on decimal evaluation). The series converges rapidly: for k≥K≥1 successive upper-bound terms exp(−k(k−1)/2)/k have ratio≤exp(−K), hence the remainder is ≤exp(−K(K−1)/2)/(K(1−exp(−K))). Numerical value from the convergent expression; no simulation.

## 5. Companion: distribution of eventual cycle length on K_n

At T_n, there is a unique matching earlier port-phase state, at time T_n−J_n d, where J_n is a positive integer ≤floor(T_n/d); uniqueness follows because no previous state repeated. The deterministic continuation repeats that cycle, whose length in arcs is J_n d. The nonperiodic prefix length is T_n−J_n d. These facts apply exactly on the complete graph, not the lattice Q6.1.

At time t with survival and j≤b_t, before cap the conditional probability to hit the particular target Y_{t-jd} is 1/(n−|F_t|) if allowed and zero otherwise. Its difference in absolute value from 1/n is bounded by 2|F_t|/n²+2 1_{Y_{t-jd}∈F_t}/n. By the same estimates as (7) (now a single s), its expected difference restricted to survival is O_C(n^{-2}); after cap exact. Consequently for t≤Cn,
    P(T_n=t,J_n=j) = f_n(t−1)/n + O_C(n^{-2}) + O(P(τ≤Cn)),
for all j≤b_t, with cap coupling as before. Riemann summation and (8) show joint convergence: writing (X,J) for the limit of (T_n/n,J_n), the density for (X,J=j) on x∈(k,k+1) is S(x) dx for every integer 1≤j≤k, zero otherwise. Indeed summing over j produces k S(x)=−S'(x), the density of X. The uniform tail from (11) and J_n≤T_n/d establish tightness and convergence of expectations, so
    E[J_n d]/n → ∑_{k≥1}(k+1)/2 exp(−k(k−1)/2)(1−exp(−k))
              =1.21009548415350...,
and expected transient-prefix length/n→C−1.21009548415350...=0.59745810764011... . This is a companion refinement of the same complete-graph problem, not an extra original conjecture count. No claim for lattice/rectangular-grid Question 6.1 or maximal cycle length over all starts.

## 6. Related Work and scope

White proposes the cyclic-room birthday approximation on pp. 62–63 and credits numerical recursion to Danny Krizanc and Sunil Shende. We prove the comparison for the actual dependent complete-graph trajectory, not a new independent birthday model. The source's cited private 2012 precursor on random-basic-walk tours was unavailable in full. No claim is made for lattice tours, a maximal cycle over all starts, or absolute historical priority.

Research led by OpenAI Dot. Independent mathematical, source and scoped priority review by OpenAI Dot.
