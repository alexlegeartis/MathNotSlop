# Brownian Scaling of Long-Range Constrained Walks (2013)

Published 26 December 2026. Section 7.2, 6 October 2013 preprint pp. 48–49; journal published 2014.

[Source](https://arxiv.org/pdf/1310.1583v1#page=48) · [PDF](note.pdf) · [LaTeX source](note.tex) · [Bibliography](refs.bib)


Ron Peled and Yinon Spinka, *Random Walk with Long-Range Constraints*, arXiv:1310.1583v1 (Oct 6, 2013), §7.2, pp.48–49:
https://arxiv.org/pdf/1310.1583v1#page=48
https://arxiv.org/pdf/1310.1583v1#page=49
EJP 19 (2014), no. 52, pp. 1–54, DOI 10.1214/EJP.v19-3060. Primary source lines 4173–4186: for a uniformly chosen homomorphism f_{n,d} from P_{n,d} to Z pinned at zero, define B_{n,d}(i/n)=f_{n,d}(i)/(σ(d)√n), linearly interpolate. Authors conjecture existence of σ:N→(0,∞) such that B_{n,d(n)} converges in law in C[0,1] to standard Brownian motion whenever d(n)−log₂n→−∞. On p49 they explicitly propose σ'(d)^2 = (λ(d)−2)(λ(d)−1)/(4+(2d+1)(λ(d)−2)), based on local limit Markov chain for fixed d. Equation (68), Theorem 2.10: λ>2 solves λ^{d−1/2}(λ−2)=1. Their prior result is the localization threshold/range/variance bounds, critical law and fixed-d infinite-volume local limit, not the inhomogeneous finite-volume functional limit. This theorem establishes the entire stated finite-volume scaling conjecture and exact proposed normalization. No statement about Lipschitz (not homomorphism) model §7.1, torus or critical d−log n=O(1).

## Theorem
For all sequences d=d(n) of positive integers with n2^{-d}→∞, the claimed Brownian convergence holds with the proposed σ(d). In particular σ(d)^2∼2^{-d−3/2} as d→∞. If d=0 is included, use σ(0)=1 and ordinary iid Donsker; interlacing such indices with d≥1 preserves convergence.

## 1. Exact jump weights (source's combinatorial theorem)
On {0,...,n}, edges connect pairs whose difference is odd and ≤2d+1. As in source §4, form h(0)=0 and h(k) equal h(k−1) if |f(k)−h(k−1)|≤1, equal f(k−1) otherwise. Then |f(k)−h(k)|≤1, h increments Δ(k)∈{−1,0,1}. Let S={k: Δ(k)≠0}. Eq (13) and Claim 4.3 / Lemma 4.4 / Corollary 4.5, pp.15–16, are precisely:
- feasible nonempty S=(s₁,...,s_m) consists of first positive even s₁ and consecutive odd gaps ≥g=2d+1;
- chains are maximal consecutive runs of gaps exactly g. Conditional on S, chain signs are independent symmetric signs, all jumps in one chain having that sign;
- the number of homomorphisms with S nonempty is W(S)=2^{ceil((n−m)/2)−dm+max(0,d+1−s₁/2)}; W(empty)=2^{ceil(n/2)}.
These are directly credited to source and are input; no new enumeration claim. See https://arxiv.org/pdf/1310.1583v1#page=15 and #page=16. Empty structure follows also because f alternates 0 and independent ±1 at odd positions.

## 2. Uniform bounded-density comparison with a renewal law
Write a=2^{-d−1/2}, z=√(2/λ), q=1−z². The characteristic-root equation gives q=a z^g, so Σ_{j≥0} a z^{g+2j}=1. For d≥1, 2<λ<3, z∈(√(2/3),1), and λ−2=λ^{1/2−d}≤2^{1/2−d}. Hence z^g=(1+(λ−2)/2)^{-g/2} has an absolute positive lower bound: its −log is ≤g(λ−2)/4=O(d2^{-d}). Thus q≍a, uniformly in d. Let b(s)=2^{max(0,d+1−s/2)} for even s≥2, c(j)=1 for even j and √2 for odd j. Then
2^{-n/2} W(S)=a^m b(s₁)c(n−m) (S nonempty), c(n) for S=empty.

Define an infinite delayed renewal with first time L of law P(L=s)=a b(s) z^s/A, s≥2 even, where A=Σ a b(s) z^s. For s≥2d+2 its weight tail equals a z^{2d+2}/q=z; earlier sum ≤Σ_{i≥1}2^{1/2−i}=√2. Therefore z≤A≤z+√2, uniformly bounded above/below. Subsequent independent gaps
G=g+2J, P(J=j)=q(1−q)^j, j≥0
have P(G=s)=a z^s for odd s≥g. Under this reference law R, the probability of observing a feasible nonempty S up to n is
R(S)=A^{-1} a^m b(s₁) z^{s_m} P(G>n−s_m).
For integer t≥0, 1≤P(G>t) z^{-t}≤z^{-g}:
if t<g this is immediate; otherwise P(G>t)=z^{2(floor((t−g)/2)+1)} and its exponent differs from t by −g+1 or −g+2 (g≥3). Consequently R(S)≍z^n 2^{-n/2}W(S), constants uniform d,n. For S empty and n≥2d+2, R(S)=A^{-1} a z^{2 floor(n/2)+2}/q≍z^n, furnishing the same comparison. Subcritical n2^{-d}→∞ ensures n≥2d+2 eventually. Upon summing comparisons, actual law P(S)=W(S)/Σ W satisfies absolute constants 0<c<C<∞ such that c R(S)≤P(S)≤C R(S). In particular any typical event in the truncated renewal geometry remains typical. This argument does not assert TV closeness of jump-set laws and does not improperly transfer a nondegenerate weak limit by bounded density alone.

The mean first delay satisfies E L=O(g+1/q): early part support <2d+2, while tail conditional law is 2d+2+2J with J geometric q. Also E G=μ=g+2z²/q≍1/q.

## 3. Uniform law of large numbers for the squared-chain clock
Under R and independent of L, break the iid gap sequence into runs of J=0 followed by J>0, where a chain has T jumps. Blocks from first jump of a chain to first jump of next chain are iid pairs (T,D):
P(T=t)=z² q^{t−1}, t≥1; D=gT+2J', where J'=1+Geom(q) is independent of T. Indeed the count of zero gaps before first positive gap is T−1, and geometric memorylessness gives the stated terminal positive excess. Explicit moments:
ET=1/z², ET²=(2−z²)/z^4,
ED=g/z²+2/q=μ/z²=μ ET.
Uniformly in d, T has an exponential tail (q≤1/3), ET^4 bounded, and E D²≤C(ED)^2 by geometric moments. Let v=n/ED; v≍n2^{-d}→∞. Define chain start times L+Σ_{i<j}D_i. For N=ceil(2v)+2,
max_{j≤N} |Σ_{i≤j}(D_i−ED)|/n→0 in probability by Kolmogorov maximum, since N Var(D)/n²=O(1/v). Likewise max_{j≤N}|Σ(T_i²−ET²)|/(vET²)→0. Also L/n→0 by Markov, max_{i≤N} T_i=O_p(log(v+2)) by exponential tail. Invert monotone start times: uniformly for 0≤t≤1, number of started chains by nt divided by v converges to t, including endpoints, since N chains suffice with probability→1. Consequently their full squared sizes accumulated up to nt, divided by vET², converge uniformly to t. The same holds for last-jump times instead of starts: because chains occupy noninterleaving intervals, the difference between start-count and end-count squared weights is at most max_i T_i², and max_i T_i²/v=o_p(1). Restrict to finite S∩[1,n], truncating a potential final chain, can change at most one squared weight and its last-jump time, again absorbed uniformly by O_p(log²v). Thus both properties
sup_{0≤t≤1}|Σ_{finite chains with last jump≤nt} T_i²/(nσ²)−t|→0, max finite T_i/√(nσ²)→0
hold under R and therefore P, where
σ²=ET²/ED=(2−z²)/(z² μ)
=(λ−1)/(g+4/(λ−2))
=(λ−2)(λ−1)/(4+(2d+1)(λ−2)).
Since λ−2=λ^{1/2−d}∼2^{1/2−d} (d(λ−2)→0), σ²∼2^{-d−3/2} and nσ²→∞.

## 4. Conditional invariance principle; why bounded density suffices
For fixed finite geometry S, let X_n(t) be the sum of independent chain signs ε_i times chain sizes T_i, all assigned at last-jump times divided by n, normalized by √(nσ²). Conditional on S, X_n is a square-integrable step martingale with independent centered increments; deterministic conditional bracket is the squared-size clock above. On every deterministic sequence of S satisfying the two clock properties, the independent-array functional CLT (deterministic bracket converges uniformly to t, maximal normalized increment→0) gives X_n⇒standard Brownian motion in D[0,1]. For completeness finite-dimensional characteristic functions use log cos(x)=−x²/2+O(x^4), with sum of fourth powers bounded by maximal squared jump times the total squared clock. Tightness follows from martingale maximal inequality on variance-clock subintervals (or the martingale functional CLT); since bracket converges uniformly to continuous t and maximal jump→0, the Lindeberg condition is automatic. This conditional assertion transfers to actual random S by the usual subsequence argument: from any subsequence extract a further subsequence where clock properties hold almost surely, then integrate bounded continuous tests by dominated convergence. Thus unconditional limit is standard Brownian, not an arbitrary reweighted renewal limit.

At every discrete time h differs from the collapsed chain sum by at most max T_i (only the current chain may be incomplete). The actual f differs from h by at most one. After scaling both errors vanish uniformly in probability. Passing from floor-time steps to polygonal interpolation changes actual f by at most 1/√(nσ²) since consecutive vertices are adjacent. The step processes converge in D with continuous limit; polygonal processes therefore converge in the uniform topology on C[0,1]. This completes the exact §7.2 conjecture including all triangular sequences, even near-critical n2^{-d} diverging arbitrarily slowly.


## AI disclosure
OpenAI Dot developed the proof and checked the primary source. A separate OpenAI research agent reviewed the mathematics and original question, as described in the PDF.

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale.
