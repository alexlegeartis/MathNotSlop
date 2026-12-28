# Distinct least common multiples in natural exact covering systems (2017), complete Problem 2

Source: I. P. Goulden, Andrew Granville, L. Bruce Richmond, Jeffrey Shallit, *Natural exact covering systems and the reversion of the Möbius series*, arXiv:1711.04109 (corrected NECS version v3, 12 Dec 2017, v4 21 May 2018), Ramanujan J. 50 (2019), 211–235, DOI 10.1007/s11139-018-0030-y. Primary author accepted manuscript https://discovery.ucl.ac.uk/id/eprint/10060048/1/natural-exact-covering-2.pdf#page=18, visually verified §8 Problem2 printed p18. It explicitly asks for a formula and asymptotics of t(k), the number of distinct LCM values occurring among NECS of size k. The early v1 confused arbitrary ECS with natural ECS; v2 withdrew that version, and v3 restated the corrected NECS question. OEIS A294496 also describes the more general arbitrary ECS interpretation, not claimed here. The printed k=1..12 values are 1,1,2,3,6,8,15,18,31,35,56,62, independently matched by the prime tree recurrence below.

## Exact theorem and proof

A natural exact covering system (NECS) is built from 0 mod 1 by replacing a class a mod d by its r subclasses a+jd mod rd for j=0,...,r−1 and an integer r≥2. Write w(m)=Σ_{p} (p−1)v_p(m). Let F_1(z)=z and, for m>1,
F_m(z)=z+Σ_{p|m}F_{m/p}(z)^p,
the sum over distinct primes. Define E_m(z)=Σ_{d|m} μ(m/d)F_d(z), where μ is the Möbius function. Then the exact finite formula is
 t(k)=Σ_{m: w(m)≤k−1} 1{ [z^k]E_m(z)>0 }.
The sums are finite: any p|m has p≤k and v_p(m)≤(k−1)/(p−1), and m≤2^{k−1} since p≤2^{p−1}. The polynomials have nonnegative integer coefficients after inversion. They can be evaluated by divisor recursion; truncating each at degree k preserves the required coefficients.

A composite r-split can be replaced by successive prime splits at all its children (e.g. split by p, then by r/p within each p-class recursively). This preserves the final residue classes exactly, so the set of allowable LCMs is unchanged if all branching factors are prime. Prime-branching ordered rooted trees encode the splitting history, each leaf representing a residue class whose modulus is the product of prime branching factors along its path. Every such tree gives an NECS, though distinct trees can give the same one; only existence, not counting systems with multiplicity, is needed. The LCM of the leaves divides m iff all path products divide m. Root either is a leaf or makes a p-split for p|m, yielding p independently chosen trees with path products dividing m/p. Hence F_m counts these trees by leaves. Every such tree has at most m leaves, either from the disjoint residue class densities or induction on m. Divisor Möbius inversion gives E_m as the tree polynomial for exact LCM m, proving the positive coefficient formula once the weight bound is established.

For a tree with k leaves, k−1 equals the sum of p−1 over internal prime branching nodes: start at one leaf and each split adds p−1. For each p, the exponent v_p(m) of the LCM is the maximum number of p-nodes along a single root-to-leaf path, at most the total number of p-nodes. Thus w(m)≤k−1. Conversely take a single distinguished branch and make the multiset of all prime splits of m along it, leaving all other children as leaves. This comb attains m with exactly 1+w(m) leaves.

Define A(N)=#{m≥1:w(m)≤N} for N≥0. Then
 A(k−1−L) ≤ t(k) ≤ A(k−1),   L=ceil(log_2 k),
for k large enough that the lower argument is nonnegative. The upper bound follows from the cost. For the lower bound inject m↦2^L m. Its cost is at most k−1 and a=v_2(2^L m)≥L. Build the comb with all odd-prime splits first, then all a binary splits on the distinguished leaf of odd modulus M=m/2^{v_2(m)}. Retain the last full path (already attaining M2^a). The binary subtree has a+1 leaves initially; successively split any remaining leaf of depth less than a until the complete binary depth-a tree is obtained. Each split adds exactly one leaf and no modulus exceeds M2^a divisibility; the LCM remains M2^a. The total count eventually is w(M)+2^a≥k, so stops at exactly k. This includes M=1, and proves the injection.

## Full asymptotic equivalent

The answer is not just exponential order: an explicit one-dimensional saddle formula provides a multiplicative equivalent. Define
 Z(s)=(1−e^{-s})^{-1}∏_{p prime}(1−e^{-s(p−1)})^{-1}, s>0.
Put H(s)=log Z(s), μ_s=−H'(s), V_s=H''(s), and determine s_N uniquely from μ_{s_N}=N for N>0. Then
 t(k) ∼ A(k−1) ∼ exp(H(s_N)+N s_N)/sqrt(2π V_{s_N}),    N=k−1.
In particular
 log t(k) ∼ (2π/√3) sqrt(k/log k).
All products and derivatives converge absolutely for s>0; the saddle exists uniquely since μ_s strictly decreases from infinity to zero.

Indeed, unique prime factorization and one slack part give
 Σ_{N≥0} A(N)e^{-sN}=Z(s).
Consider independent geometric variables G_w over the nonnegative integers with P(G_w=j)=(1−e^{-sw})e^{-swj}, weights w=p−1 plus a separate slack weight 1, so that weight 1 has multiplicity two. T_s=Σ_w wG_w is finite almost surely by finite expectation, with mean μ_s and variance V_s. The exact probability identity is P(T_s=N)= A(N)e^{-sN}/Z(s).

We record precise PNT estimates as s↓0, writing ell=log(1/s), C=ζ(2)=π²/6:
 H(s)∼ C/(s ell),  μ_s∼ C/(s² ell),  V_s∼2C/(s³ ell),
 Σ_w E|wG_w−E(wG_w)|³ = O(s^{-4}/ell).
For detail, the shifted prime count #{p:p−1≤x}∼x/log x and the prime number theorem imply, for each fixed 0<a<b, the weak Riemann-sum limit s ell Σ_{p:a≤s(p−1)≤b} f(s(p−1))→∫_a^b f(u)du for continuous f. Extend to (0,∞) for f_0(u)=−log(1−e^{-u}), f_1(u)=u/(e^u−1), f_2(u)=u² e^u/(e^u−1)^2, and the bound f_3(u)=u³ e^{-u}/(1−e^{-u})³. These are bounded near zero except f_0=O(1+|log u|), and decay exponentially times a polynomial at infinity. For u<sqrt(s), count O(s^{-1/2}) terms each O(1+ell), negligible after s ell. For sqrt(s)≤u≤a, dyadic blocks u∈(2^{-j-1}a,2^{-j}a] have counts O(2^{-j}a/(s ell)) by π(x)≪x/log x since p up to a/s but above s^{-1/2}; sum of normalized f_0 bounds O(a(1+|log a|)), others O(a). For u≥b, unit-length intervals have normalized counts O(u+1), giving summable exponentially small tails. The independent slack weight contributes O(ell), O(s^{-1}), O(s^{-2}), O(s^{-3}), respectively, negligible or within stated bound. The geometric third centered moment is ≤C_0 w³ e^{-sw}/(1−e^{-sw})³ by E G³ and (EG)³. Integrating f_0,f_1 gives ζ(2) via geometric series (termwise nonnegative); f_2 integral is 2ζ(2), by expansion Σ_{r≥1}r e^{-ru}. Thus all asserted estimates hold.

We prove the lattice local central limit theorem at the saddle:
 P(T_s=μ_s)∼(2π V_s)^{-1/2} whenever μ_s integer and s↓0.
Let φ_s(θ)=E exp(iθ(T_s−μ_s)). For each weight w its modulus factor equals (1+2q_w(1−cos(wθ))/(1−q_w)^2)^(-1/2), q_w=e^{-sw}. The sum of centered third moments divided by V_s^{3/2} tends to zero, since O(s^{1/2}sqrt(ell)). Thus by Lyapunov's CLT (valid for countable arrays by truncating the tail in L² and L³), φ_s(u/sqrt(V_s))→exp(−u²/2) for fixed u. For completeness, the usual Taylor bound |E e^{itY}−1+t²E Y²/2|≤|t|³E|Y|³/6 for centered Y gives the product limit directly: Σ remainders=o(1), the maximal variance proportion tends to zero by the third moment bound and Hölder, and the sum of the variances normalized by V_s is one. Hence no reliance on a local limit theorem as an unverified external input.

For the Fourier integral we now prove the necessary global domination. For |θ|≤s, restrict the modulus product to w∈[1/(2s),1/s]. There are asymptotically 1/(2s ell) such primes; q_w bounded above and below in (0,1), and |wθ|≤1 implies 1−cos(wθ)≥c_1 w²θ². Since the logarithm of each factor is ≤−c_2 (θ/s)², one gets |φ_s(θ)|≤exp(−c_3 θ²/(s³ ell))≤exp(−c_4 V_s θ²). Thus after scaling by sqrt(V_s) this region has integrable Gaussian domination and expands to the entire real line.

For s≤|θ|≤s^{1/4}, choose instead w∈[1/(2|θ|),1/|θ|]; its cardinality is uniformly ≫1/(|θ|log(1/|θ|)) by PNT. Here q_w≥e^{-1}, |wθ|∈[1/2,1], so each modulus factor is at most a fixed ρ<1. The entire middle-arc integral is O(exp(−c_5 s^{-1/4}/ell)), negligible compared to V_s^{-1/2}. Finally for s^{1/4}≤|θ|≤π, the two weight-1 factors alone give |φ_s(θ)|≤C_6 s²/θ², because |sin(θ/2)|≥|θ|/π. Their integral is O(s^{7/4})=o(V_s^{-1/2}). Therefore Fourier inversion for integer μ_s and dominated convergence prove the stated local CLT, with constant (2π)^(-1/2), and the saddle equivalent for A(N) follows.

To turn the two-sided cost comparison into the full equivalent, let L=ceil(log_2 k), N=k−1. The estimates for μ imply s_{N−L}/s_N→1 and V_{s_{N−L}}/V_{s_N}→1 (monotonicity and regular variation of μ suffice: for every fixed ε>0 the ratios μ((1±ε)s_N)/N tend to (1±ε)^(-2)). For real N>0 define J(N)=H(s_N)+Ns_N. Differentiate using H'(s_N)=−N to obtain J'(N)=s_N. Thus |J(N)−J(N−L)|≤L s_{N−L}=o(1), since s_N∼sqrt(2ζ(2)/(N log N)). The two saddle equivalents yield A(N−L)/A(N)→1, proving t(k)∼A(k−1). Finally log A(N)=H(s_N)+Ns_N−(1/2)log(2πV_{s_N})+o(1). Since log(1/s_N)∼(1/2)log N, both first two terms are ∼sqrt(2ζ(2)N/log N), whereas log V_s=O(log N); this proves the displayed logarithmic asymptotic.

## Related Work and scope and priority

The cost bound w(m)≤k−1 is a special case of Korec's 1974 theorem for arbitrary ECS (Mycielski function), p42 Theorem1 Eq7, DOI10.4064/fm-85-1-41-48, https://matwbn.icm.edu.pl/ksiazki/fm/fm85/fm8516.pdf#page=2. Znám's nested example provides sharpness. Our fixed-size spectrum and asymptotic support padding are distinct.

This is full NECS Problem 2, formula and multiplicative equivalent; not an asymptotic for exact covers not obtained by splitting, nor Problems 1 or 3. The original paper's §3 Proposition1 already gives tree correspondence for arbitrary branching degrees, and §5 Proposition6 enumerates by leaf count/gcd/lcm; prime-tree existence recurrence and weighted-partition asymptotics are distinct. Classical PNT and lattice Fourier inversion credited; no firstness guarantee. Source's A294496 describes arbitrary ECS but has identical values through 12 (source explicitly states first non-natural occurs at 13). Independent significance review verified source, mathematical proof and scoped priority. No absolute firstness, human certification, Lean, or prize is claimed.

## AI Usage
OpenAI Dot developed the proof.

## AI Reviewers
Independent significance referee verified the exact original scope, proof and scoped priority; no Lean or human certification.
