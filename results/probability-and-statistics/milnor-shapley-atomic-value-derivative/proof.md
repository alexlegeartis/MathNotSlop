# The atomic derivative of the Milnor–Shapley value function (1957)

## Historical question and statement

J. Milnor and L. S. Shapley, *On Games of Survival*, in M. Dresher, A. W. Tucker and P. Wolfe (eds.), *Contributions to the Theory of Games*, vol. III, Annals of Mathematics Studies 39, Princeton University Press, **1957**, pp. 15–45. Original exact printed p20/PDF page31, Example 9:
https://api.pageplace.de/preview/DT0400.9781400882151_A27168849/preview-9781400882151_A27168849.pdf#page=31

The original specifies irrational a and real R, ε with
\[
0<\varepsilon<a<R-1,
\qquad
D=\begin{pmatrix}1&-a+\varepsilon\\-a&1\end{pmatrix}.
\]
At each step, the two mathematical players choose a row and a column independently according to their strategies. The state x changes to x+D_{ij} until it leaves the open interval (0,R). The payoff to the maximizing player is 0 for terminal x≤0 and 1 for x≥R; any nontermination payoff is in [0,1]. These are precisely the original (1)–(4) on pp16–17. The source establishes value existence independent of nontermination payoff for zero-free matrices (Theorem 3, pp24–27), local strategy framework and optimality (Theorem 4, pp27–32); p20 states v is strictly increasing with dense discontinuities, and asks whether its derivative is zero almost everywhere. Exact brief wording: “Whether the derivative vanishes almost everywhere in this case is an open question.”

**Theorem.** Under the stated Example 9 assumptions, the distributional derivative of the value function v extended by constants 0 on (-∞,0] and 1 on [R,∞) is a purely atomic positive measure. In particular v'(x)=0 for Lebesgue-a.e. x∈(0,R). More precisely, for each n≥0 let
\[
S_n=\{k_1-k_2 a-k_3(a-\varepsilon):\ k_i\in\mathbb{Z}_{\ge0},\ k_1+k_2+k_3\le n\},
\qquad E_n=(-S_n)\cup (R-S_n).
\]
All Stieltjes mass is on the countable set E=∪_{n≥0}E_n. There exists an integer m≥1 depending only on the parameters such that
\[
(Dv)(\mathbb R\setminus E_n)\le
2\left(2\binom{n+3}{3}+1\right)2^{-\lfloor n/m\rfloor}.
\]
The proof gives an independent elementary derivation of strict increase and existence in this precise Example 9; these two properties were already stated/proved in the original and are not separate new claims. The decisive additional ingredients are uniform geometric termination under a local optimal strategy (obtained from a squared-value conditional drift) and polynomially many partition cuts, which together force all variation to be atomic.

## 2. Finite-horizon values and a uniform interior bound

Write val(M) for the value of a real 2×2 zero-sum matrix M, with the row player maximizing and the column player minimizing. For bounded f:ℝ→[0,1] with f(x)=0 for x≤0 and f(x)=1 for x≥R, define
\[
(Tf)(x)=\begin{cases}
0,&x\le0,\\
\operatorname{val}\bigl(f(x+D_{ij})\bigr)_{i,j=1}^2,&0<x<R,\\
1,&x\ge R.
\end{cases}
\]
Set v_0(x)=1_{[R,\infty)}(x) and v_n=T^n v_0. Finite backward induction shows that v_n(x) is the value of the process stopped after at most n moves, with payoff zero at any nonterminal state when the time expires. This is the source's monotone iteration (§2, Eq. 7). Matrix value is order preserving and 1-Lipschitz in the maximum entry norm, since for fixed mixed actions expected payoff has these properties and taking a min/max preserves them. Therefore T preserves order, v_{n+1}≥v_n, every v_n is nondecreasing in x, and v_n∈[0,1]. The pointwise limit v exists and is nondecreasing, and continuity of finite matrix value under entrywise convergence gives Tv=v. At this stage we need not assume any infinite-horizon existence or strictness result from the source.

There is a constant c_0>0 such that
\[
c_0\le v(x)\le1-c_0\quad (0<x<R).
\]
Indeed, if the maximizing row player independently uses the uniform distribution at every active move, conditional probability of a diagonal increment +1 at every such move is 1/2, regardless of the other player's past-dependent strategy. From any interior state, at most N_+=\lceil R\rceil+1 consecutive +1 increments force upper absorption. The probability of this event up through absorption is at least 2^{-N_+} (after absorption count any remaining conditions as satisfied). In a finite horizon n≥N_+, this strategy thus guarantees at least 2^{-N_+}. Similarly, the minimizing column player can use uniform actions, giving probability 1/2 of an off-diagonal increment at each active move, each ≤−(a−ε). At most N_-=\lceil R/(a-\varepsilon)\rceil+1 such increments force lower absorption. In all horizons n≥N_-, this strategy bounds the value above by 1−2^{-N_-}. Passing to the limit gives the claim with c_0=\min(2^{-N_+},2^{-N_-}). This is the prior mechanism of Lemma 3, p. 23. No independence of opponent actions across time is required; the independent uniform current action gives the conditional probability after every surviving history.

## 3. Strict increase, proved rather than assumed

Let c be any value assumed by v at an interior point. Then c∈[c_0,1−c_0] and the level set C=\{x:v(x)=c\} is a nonempty interval (possibly a singleton, possibly omitting either endpoint) lying in (0,R). Set l=\inf C, u=\sup C. For r∈C the local matrix is
\[
M(r)=\begin{pmatrix}A(r)&B(r)\\F(r)&A(r)\end{pmatrix},
\quad A(r)=v(r+1),\ B(r)=v(r-a+\varepsilon),\ F(r)=v(r-a).
\]
Each entry is nondecreasing in r, A(r)≥c, B(r),F(r)≤c, and val M(r)=c by Tv=v.

Let M_- be the entrywise infimum of M(r) on C, and M_+ the entrywise supremum. Both have value c. To justify this even when l or u is not attained, if l∈C use M(l); otherwise choose a decreasing sequence r_j∈C tending to l. For each fixed entry f(r), its values on r_j converge to inf_{r∈C} f(r), since eventually r_j≤any fixed r∈C. Thus one sequence gives simultaneous entrywise infima; matrix value continuity gives val M_-=c. The analogous increasing sequence proves val M_+=c.

At s∈C sufficiently near l, both s−a+ε and s−a lie strictly below l. Their values are strictly below c: by monotonicity they cannot exceed c, and equality would contradict the definition of l. Hence B_-,F_-<c. Since A_-≥c, in fact A_->c; if A_-=c the uniform column mixture makes both row payoffs strictly less than c, contradicting val M_-=c.

Similarly A_+>c because for s∈C sufficiently near u, s+1>u. Both B_+,F_+≤c. Suppose B_+=c. Mix row 1 with probability 1−η and row 2 with probability η>0 sufficiently small. Column 1's mean A_+(1−η)+F_+η remains strictly above c, while column 2's mean c(1−η)+A_+η is strictly above c. This contradicts val M_+=c. If F_+=c the symmetric mixture near row 2 gives the same contradiction. Thus B_+,F_+<c.

Consequently, at every r∈C, the diagonal A(r)>c and both off-diagonals B(r),F(r)<c. No pure row maximizer can be optimal (the off-diagonal column defeats each), and no pure column minimizer can be optimal (the diagonal row exceeds c). Since each action set has two elements, all optimal mixtures are fully supported.

Now suppose x<y are in C. Choose an optimal mixed row p at x and optimal mixed column q at y. Matrix entries are monotone, so
\[
c\le p^{\mathsf T} M(x)q
 \le p^{\mathsf T}M(y)q\le c.
\]
The middle difference is a sum of nonnegative entrywise differences with strictly positive coefficients p_i q_j. Hence every difference is zero. In particular,
\[
v(x+d)=v(y+d)\quad(d\in\{1,-a,-a+\varepsilon\}).
\tag{*}
\]

Put h=y−x>0 and L=1+a<R. Choose a real l_0 with 0<l_0<R−L and l_0+L>R−h; this is possible because h>0 and R>L. The half-open interval J=[l_0,l_0+L) lies strictly inside (0,R). Starting at x, one can enter J without leaving (0,R): if x<l_0 add +1 repeatedly until reaching l_0 or above (the last point is in [l_0,l_0+1)); if x≥l_0+L subtract a repeatedly until below its upper endpoint (the last point is in [l_0+1,l_0+L)). If already in J do nothing.

Thereafter the operation +1 when the new point would remain in J, and −a otherwise, is the rotation by 1 modulo length L in J. Since a is irrational, 1/L is irrational; the forward orbit is dense in J. In particular, some finite sequence of these operations sends x into (R−h,R) while keeping the successive states from x strictly interior. Apply precisely the same shifts to y. By (*), whenever both states are interior and have equal v, the next pair also has equal v. If the state from x remains interior, its value is strictly between 0 and 1, so the state from y, having equal v, must remain interior as well. Iteration thus forces both states to stay interior and preserve their separation h. But when the state from x reaches (R−h,R), the state from y is strictly greater than R. Contradiction. Thus v is strictly increasing on (0,R).

This proof uses only the source assumptions, the finite-horizon fixed point, and the elementary density of an irrational rotation; it does not rely on an unproved assertion of strict increase.

## 4. A uniform gap for individual increments and uniform geometric termination

Let d_*=\min(1,a-\varepsilon)>0, the minimum absolute permitted increment. For two interior states x<y with y−x≥d_*, there is a uniform positive lower bound on v(y)−v(x), despite possible discontinuities of v. Choose an integer J_0 so large that g=R/J_0<d_*/3. For each x<y with separation at least d_*, the interval [x,y] contains two consecutive interior mesh points jg,(j+1)g (take the first such grid point at or above x). Strict increase gives
\[
v(y)-v(x)\ge \gamma_0:=\min_{1\le j\le J_0-2}\{v((j+1)g)-v(jg)\}>0,
\]
since the minimum is over finitely many strictly positive differences. At an exit to x≤0 or x≥R the absolute change from an interior state is at least c_0 by Section 2. Therefore, with γ=min(c_0,γ_0)>0,
\[
|v(x+D_{ij})-v(x)|\ge\gamma
\quad\text{for all }0<x<R,\quad i,j\in\{1,2\}.
\tag{1}
\]
This handles all near-boundary and exact-boundary moves, no continuity or derivative estimate assumed.

Choose for each interior state a local maximizing optimal row mixture in the fixed-point matrix M(x), respectively a local minimizing optimal column mixture. The choices can be taken measurable, since v is monotone and the unique fully supported mixtures for M(x) have the explicit probabilities (first row, first column respectively)
\[
\frac{A(x)-F(x)}{2A(x)-B(x)-F(x)},\qquad
\frac{A(x)-B(x)}{2A(x)-B(x)-F(x)}.
\]
The denominators are positive by Section 3, both expressions lie in (0,1), and direct balancing of the two opposite pure actions gives optimality. Equivalently, on the countable state space reachable from any fixed initial state, choose the mixtures individually.

Let X_k be the resulting state process when the maximizing player uses its local policy and the opponent uses any allowed history-dependent strategy, and T_*=inf\{k≥0:X_k\notin(0,R)\}. Keep the state fixed after absorption, and let ℱ_k contain all previous moves and the current state. Independently mixing the current actions as in the original model and using the local matrix value shows that
\[
\mathbb E[v(X_{k+1})-v(X_k)\mid\mathcal F_k]\ge0.
\]
Use the elementary identity (w+Δ)²−w²=2wΔ+Δ² with w=v(X_k)∈[0,1]. By (1),
\[
\mathbb E[v(X_{k+1})^2-v(X_k)^2\mid\mathcal F_k]
\ge\gamma^2\mathbf1_{\{T_*>k\}}.
\tag{2}
\]
Under the minimizing local policy and any maximizing strategy, exactly the same inequality holds with v replaced by 1−v: the local value inequality is then reversed before that replacement. After absorption every increment is zero, so (2) also holds when T_*≤k.

Summing (2) and using 0≤v²≤1 gives
\[
\gamma^2\mathbb E(T_*\wedge n)\le1,
\quad \mathbb E T_*\le\gamma^{-2}.
\]
This bound holds uniformly over initial states and the arbitrary opponent. More precisely, summing the conditional inequality after any history at time k and using conditional monotone convergence gives
\[
\mathbb E[(T_*-k)_+\mid\mathcal F_k]\le\gamma^{-2}\mathbf1_{\{T_*>k\}}.
\]
Put m=\lceil2\gamma^{-2}\rceil. Conditional Markov's inequality yields
\[
\mathbb P(T_*>k+m\mid\mathcal F_k)\le\tfrac12\mathbf1_{\{T_*>k\}}.
\]
Iterating over deterministic blocks establishes the uniform exponential tail
\[
\mathbb P(T_*>n)\le 2^{-\lfloor n/m\rfloor}
\tag{3}
\]
when either player uses its own local optimal mixture, against *any* strategy of the opponent. This is a strategy-uniform bound, not just a result under jointly optimal play.

As a consequence these local policies establish the infinite-horizon value: under the maximizing local policy, v(X_k) is a bounded submartingale and absorption occurs a.s. by (3), so by dominated convergence the expected terminal payoff is at least v(x). Under the minimizing policy it is at most v(x). Any nontermination payoff in [0,1] is irrelevant in either guarantee, so the original infinite game indeed has value v. This recovers the original existence result in Example 9; the source's Lemma 4, p. 25, already gives qualitative almost-sure termination under strict increase and optimal local play. For the finite horizon with continuation payoff zero, under the maximizing local policy the difference between E v(X_n) and the finite payoff is at most P(T_*>n). It follows that
\[
0\le v(x)-v_n(x)\le 2^{-\lfloor n/m\rfloor}
\quad\text{uniformly on all }x\in\mathbb R.
\tag{4}
\]
The lower inequality also follows immediately from v=lim v_n. Thus (4) is a quantitative refinement of the source's qualitative monotone approximation.

## 5. Polynomially many cuts and purely atomic variation

The finite set S_n consists of all sums of at most n permitted increments, counted with multiplicity. There are at most \(\binom{n+3}{3}\) choices of the nonnegative integer triple (k_1,k_2,k_3) with sum at most n, regardless of any arithmetic coincidences. Hence |E_n|≤2\binom{n+3}{3}, and E_n⊂E_{n+1}, with 0,R∈E_n.

We show by induction that v_n is constant on every open connected component of ℝ\E_n. At n=0, v_0 is the boundary step function and E_0={0,R}. If x,y are in the same component of ℝ\E_{n+1}, they are either both in the same fixed boundary region or both interior; for each permitted increment d, x+d and y+d lie in the same component of ℝ\E_n because E_n−d⊂E_{n+1}. By induction all corresponding entries of the local value matrices built from v_n are equal. Their matrix values are therefore equal, exactly establishing the claim at n+1. Endpoint values may differ; no continuity or right-continuous convention is required.

Let μ=Dv denote the finite positive distributional derivative measure of the bounded nondecreasing v; equivalently the Lebesgue–Stieltjes measure obtained from its right-continuous representative. This extension has total mass 1. On any component I of ℝ\E_n the approximant v_n is constant. By (4), for any x,y∈I,
\[
|v(y)-v(x)|\le2\,2^{-\lfloor n/m\rfloor}.
\]
For an open interval I, μ(I) is at most the oscillation of v on I (take the limiting values at its endpoints from within I); this also applies to the two unbounded components since v is constant off [0,R]. Thus μ(I) is at most the displayed bound. There are at most |E_n|+1 components, giving
\[
\mu(\mathbb R\setminus E_n)
\le2\left(2\binom{n+3}{3}+1\right)2^{-\lfloor n/m\rfloor}\longrightarrow0.
\]
As E_n are increasing, continuity of measure along their complements proves μ(ℝ\E)=0. The set E is countable, so the derivative measure is purely atomic (possibly with infinitely many dense atoms, in agreement with the original's strict monotonicity and dense jumps). Lebesgue's differentiation theorem for monotone functions now gives v'(x)=0 almost everywhere, because the a.e. derivative equals the Radon–Nikodym density of the absolutely continuous part of Dv. This answers exactly the original Example 9 question affirmatively and gives the stronger atomicity and support assertion.


## Relation to earlier work

Milnor and Shapley established existence, qualitative finite-horizon approximation and optimal local strategies. Lemma 3 (p. 23) gives the interior bound and Lemma 4 (p. 25) gives qualitative termination under strict monotonicity. Example 9 states the strict increase and dense discontinuities. The new result is the uniform geometric error estimate and pure atomicity from the polynomial cut count, not these earlier results. Orkin's [1972 approximation theorem](https://drmikeorkin.com/wp-content/uploads/2025/08/approximation-theorem-for-infinite-games.pdf#page=5), Corollaries 2–3, gives qualitative finite-game approximation rather than this uniform rate. Romanovskii's [Game-Type Random Walks (1961)](https://doi.org/10.1137/1106051) concerns random increments with continuity or absolute continuity under suitable density hypotheses, different from these fixed three translations.

The earliest exact formulation inspected is the [1957 chapter](https://api.pageplace.de/preview/DT0400.9781400882151_A27168849/preview-9781400882151_A27168849.pdf#page=31). Earlier RAND report P-622 (1955/56) and the [1991 same-author chapter](https://doi.org/10.1007/978-94-011-3760-7_19) listed in the publisher's *Ancestral Papers* were not available in full. No earlier exact resolution was found in the sources checked, without asserting absolute priority.

## AI Usage and Reviewers

OpenAI Dot developed the proof and manuscript. A separate OpenAI Dot mathematical research agent independently checked the full proof, exact original and related work. No formal proof-assistant verification or human review is claimed.
