# General closed determinant formulas for 321-avoiding comb extensions

Independent discrete lane 2026-12-26; independent root mathematical and source review PASS, no Git/prize. The closed-form issue is answered by finite sums of explicit binomial determinants, for both alpha and beta combs at arbitrary s,t; additionally the exact alpha two-row exponential growth is 27/4. The latter is not a claimed resolution of the separate growth-rate question for all fixed t.

## Primary source and exact whole question

Colin Defant, “Poset pattern-avoidance problems posed by Yakoubov,” J. Combin. 9(2) (2018), 233–257 (2016 preprint https://arxiv.org/pdf/1608.03951#page=17), Section 4 concluding remarks, printed p.255 / preprint p.17: asks whether there is a reasonably nice closed formula for \(A_{321}(K^\alpha_{s,t})\) or \(A_{321}(K^\beta_{s,t})\) for general s,t. He also asks about the growth \(\lim_{s\to\infty} A_{321}(K^\alpha_{s,t})^{1/s}\) for fixed t≥2; we resolve that auxiliary rate only at t=2. Original Sophia Yakoubov, “Pattern avoidance in extensions of comb-like posets,” J. Combin. 6 (2015), 249–272, https://arxiv.org/abs/1310.2979 . Her earlier double-pattern 231/321 conjecture is already solved by Defant Theorem 3.7 / Corollary 3.1; not counted here.

Comb poset has spine of s elements and s ordered teeth each of t elements including its spine root. In alpha labeling the jth tooth-level, j=1,...,t, is assigned \((j-1)s+1,\ldots,js\) in order; spine is labels 1,...,s. In beta labeling tooth i has labels \((i-1)t+1,\ldots,it\). Cover edges are tooth steps and successive spine roots. Defant Theorem 3.3 gives an exact subset/position characterization of alpha t=2, only sufficient for general t; Theorem 3.5 gives a nested recursive formula for beta all s,t. The explicit nonrecursive formula below gives each subset's exact contribution for arbitrary t and both labelings. Defant's proof in Theorem 3.4 establishes \(4^{t-2}(3+2\sqrt2)\le g_t\le (2t-1)^{2t-1}/[(t-1)^{t-1}t^t]\), \(g_t=\lim_{s\to\infty}A_{321}(K^\alpha_{s,t})^{1/s}\). In particular g2 is between 3+sqrt8 and 27/4. OEIS A234282 (current page https://oeis.org/A234282, last modified July 2026) still records those bounds and says no formula known. A234283 (alpha t3) likewise no formula known.

## Exact general formula

Let P be any naturally labeled poset on [N], so \(a<_P b\) implies a<b. For b write \(\operatorname{Par}(b)\) for its lower covers (parents). Define for a subset \(W=\{w_1<\cdots<w_k\}\subseteq[N]\):
\[
\begin{split}
u_j&=w_j-1-j,\\
b_j&=\max\bigl(\{0\}\cup\{a-|W\cap[a]|:a\in\operatorname{Par}(w_j)\setminus W\}\bigr),\\
\ell_j&=\max_{1\le h\le j}b_h .
\end{split}
\]
If any \(\ell_j>u_j\), set \(D_P(W)=0\); otherwise let
\[
D_P(W)=\det_{1\le i,j\le k}\binom{u_i-\ell_j+1}{j-i+1}.
\]
The usual counting convention gives zero when the bottom is negative or exceeds the nonnegative top, and for negative top with positive bottom zero as well. If the bottom is zero, the relevant subdiagonal top is nonnegative because \(\ell\) and u are nondecreasing and \(\ell_i\le u_i\). Take the empty determinant as 1.

Then the exact number of 321-avoiding linear extensions is the nonrecursive finite formula
\[
A_{321}(P)=\sum_{W\subseteq[N]}D_P(W).
\]
In alpha combs restrict the sum to \(W\subseteq\{s+1,\ldots,st\}\); in beta at least exclude 1. In fact for P a rooted naturally labeled tree, each nonroot has only one lower cover. Thus both comb formulas use only one parent computation per selected label:
\[
p_\alpha(b)=\begin{cases}b-1&2\le b\le s\\b-s&b>s,\end{cases}
\qquad
p_\beta(b)=\begin{cases}b-t&b>1,\ b\equiv1\pmod t\\b-1&\text{otherwise},\ b>1.\end{cases}
\]
Root 1 has no parent. In these formulas b_j is zero when parent absent or in W, and otherwise parent label minus the number of W labels at most that parent. This is a closed subset sum of binomial determinants of order at most st, with no unspecified recursive quantities. It does not claim a hypergeometric product or a polynomial-time algorithm for arbitrary combs. For beta prior recursive formula may be faster. The improvement is exact closed form and uniform natural-poset extension, not general computational superiority.

### Proof

For any 321-avoiding permutation \(\pi\), let W be the values which are not right-to-left minima. They appear in increasing order: if two were in decreasing order, the second has a smaller value later, forming 321. The complement values also occur in increasing order (right-to-left minima). If a nonminimum value w had a larger value preceding it, this larger value, w and its later smaller value would form 321. Thus all earlier values are smaller than w, and at least one smaller value lies later, so its position i satisfies i<w. Conversely a value at position i<w necessarily has a smaller value later by pigeonhole. Hence W exactly the values at strict excedance positions.

For a fixed W and strictly increasing positions \(I=\{i_1<\cdots<i_k\}\), fill value w_j at i_j, and fill the remaining positions with the complementary values in increasing order. The resulting permutation is a union of two increasing subsequences, hence avoids 321. If all \(i_j<w_j\), each W value is nonminimum. No complement value can be nonminimum: if a smaller later value is in the complement this contradicts its increasing order, while if it is in W then its own later smaller value makes 321. Thus this construction is in exact bijection with 321-avoiding permutations of specified W.

For each cover \(a<_P b\), necessarily a<b. Both values in W or both outside W occur in increasing order and satisfy the cover. If \(a\in W,b\notin W\), the cover holds automatically: otherwise b has the smaller a later and would be in W. The only possible offending case is \(a\notin W,b=w_j\in W\). Before position i_j there are exactly \(i_j-j\) non-W values, and they are the smallest such values in increasing order. Thus this cover is satisfied iff \(i_j-j\ge a-|W\cap[a]|\). Satisfying all covers suffices for the poset. Put \(x_j=i_j-j\), a nondecreasing sequence of nonnegative integers. The excedance condition gives \(x_j\le w_j-1-j=u_j\). The cover lower bounds are \(x_j\ge b_j\); monotonicity makes these equivalent to \(x_j\ge\ell_j\). Both \(\ell_j,u_j\) are nondecreasing. All positions are automatically in [N], since \(i_j<w_j\le N\). Kreweras's classical path determinant counts the nondecreasing bounded sequences \(x_j\) as \(D_P(W)\): see Krattenthaler, “Lattice path enumeration,” Theorem 10.7.1, Eq. (10.41), https://www.mat.univie.ac.at/~kratt/artikel/encylatt.pdf#page=26 . This applies exactly to the monotone upper and lower boundaries; infeasibility gives zero. Summing over W is a disjoint count. In alpha combs the spine values cannot be excedance values, since b≤s requires all smaller labels before b. The parent formulas follow directly from the labeling. QED.

In alpha t=2, parents w−s are always outside W, so \(\ell_j=w_j-s\). The lower position condition becomes \(w_j-s+j\le i_j\le w_j-1\), exactly Defant Theorem 3.3, which is independently credited. For general alpha t the correction is that parent rank is reduced by the number of W labels before it, and if parent lies in W its constraint is already automatic. This is the exact step missing from the prior sufficient injection. We use the known Kreweras determinant, not a novelty claim for path determinants or the two-increasing-sequences encoding.

## Exact growth for alpha two-row combs

Write \(a_s=A_{321}(K^\alpha_{s,2})\). We prove
\[
\lim_{s\to\infty}a_s^{1/s}=27/4.
\]
Upper bound: ignoring all restrictions on positions except equal cardinality gives \(\sum_k\binom{s}{k}\binom{2s}{k}=\binom{3s}{s}\) by Vandermonde, so \(\limsup a_s^{1/s}\le27/4\). This is the known Defant upper bound.

Lower bound: exploit the exact t=2 characterization. Write \(w_j=s+v_j\) for \(1\le v_1<\cdots<v_k\le s\). The conditions are
\[
v_j+j\le i_j\le s+v_j-1.
\]
Fix a rational \(0<\epsilon<1/4\) and an integer \(B>3/\epsilon\). For all sufficiently large s, put \(m=3B\lfloor(1-2\epsilon)s/(3B)\rfloor\), \(L=m/B\), \(q=\lceil\epsilon s\rceil\). Then L is divisible by 3, \(m/s\to1-2\epsilon\), \(L<\epsilon s/3\), and \(q+2m\le2s\). Partition [m] into B consecutive L-element blocks, and [2m] into B corresponding 2L-element blocks. Independently choose exactly 2L/3 distinct v-values from each L-block, and exactly 2L/3 distinct unshifted positions from each 2L-block, shifting the latter by q to form I. Each W/I pair has k=2m/3 elements. For index j in block h=0,...,B−1,
\[
hL+1\le v_j\le(h+1)L,\quad
q+2hL+1\le i_j\le q+2(h+1)L,\quad
2hL/3+1\le j\le2(h+1)L/3.
\]
Consequently \(i_j-v_j-j\ge q+(h/3-5/3)L+1>0\), and \(s+v_j-1-i_j\ge s-q-(h+2)L\ge s-q-m-L>0\) for all large s. Thus every independent choice is admissible, with no overlap/double count by the canonical W/I encoding. We obtain the exact finite lower bound
\[
a_s\ge\left[\binom{L}{2L/3}\binom{2L}{2L/3}\right]^B.
\]
Stirling for fixed B and s→∞ gives \(\liminf s^{-1}\log a_s\ge(1-2\epsilon)[H(2/3)+2H(1/3)]=(1-2\epsilon)\log(27/4)\), with natural-log entropy H. Let epsilon decrease to zero; upper bound matches. This resolves the original open numerical rate at t=2, the first nontrivial case. For t>2 Defant's general rate question remains outside our proof; we do not claim its complete resolution. The block quota argument uses exponentially many choices with uniform deterministic slack instead of guessing typical order statistics.

## Diagnostics

Independent exact finite test implemented determinant evaluation using Fraction elimination, and permutation enumeration with direct parent constraints and 321 pattern triple checks, for all s,t in ranges s≤5, t≤4, st≤8 (26 alpha/beta cases; all agree, including chains). Additional determinant values (st≤12) agree with known t=2 sequences. Table:
(s,t) = (2,2): (alpha,beta)=(3,3); (2,3)=(10,10); (2,4)=(35,35); (3,2)=(13,12); (3,3)=(161,127); (3,4)=(1982,1222); (4,2)=(67,55); (4,3)=(3196,1866); (5,2)=(378,273). The higher cases were evaluated by the formula only, not claimed independent brute verification. No computational data substitute for proof.

## Related Work and Scope

Original source Defant §4 explicitly seeks reasonably nice closed formulas for both general comb types. Our answer is a nonrecursive explicit sum of binomial determinants, with stronger family of all natural labeled posets; not a claim that this is a closed product or that no other representation is possible. Closest primary prior Defant Theorems 3.3,3.4,3.5: t2 W/I characterization exact, general alpha sufficient condition, beta recursive exact enumeration, and two general growth bounds. The known double-pattern conjecture is prior. Kreweras 1965 determinant credited through exact Krattenthaler Theorem 10.7.1. OEIS A234282 and A234283 reflect unresolved relevant exact formulas.

Current MathNotSlop main blob 3f08c6d71c15fe6958b8af801d6ccb1aa5403594 no Yakoubov/comb-like matching. Direct LTS 92097 rows no exact match. Direct TrueTuring /research and /conjectures, aiXiv, EulerSolve, Hexagon exact searches no relevant matches. Direct ProbXiv "Yakoubov" found two different problems, the double-pattern and 231 ones already covered by Defant, not 321-only closed formula or rate. DataCite timed out; indexed archives no exact. No absolute novelty claim. No prize found. AI usage: independently derived cover correction, determinant substitution and block quota lower bound, source and prior screening and exact finite diagnostics by OpenAI Dot subagent, independent root mathematical and source audit PASS (canonical W/I decomposition, cover constraints, classical determinant and entropy bound verified). No human or Lean verification.

Chronology: inspected source and modern prior before substantive attack; derived generalized exact W/I characterization, then found standard barrier determinant (prior credited, no claim of novelty there). Derived t2 lower-bound mechanism independently after seeing Defant's exact t2 characterization and upper/lower bounds. No equivalent prior proof found. Prior screens during this task separated in ledger: Biane/Gustafson implied noncrossing matching automorphism, Fernandes–Di Vizio–Mishna 2023 exact 1423 non-D-finite, ProbXiv Aug2026 same independent Fishel t-EKR star counting mechanism (actual derivation before exact comment lookup, no novel claim).
