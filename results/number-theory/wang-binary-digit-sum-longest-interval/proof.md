# Longest consecutive interval in a binary digit-sum set (Wang, 1992)

Original WCN92:16, Yang Wang, Western Number Theory Problems 1992, p15, https://westcoastnumbertheory.org/wp-content/uploads/2018/02/wcnt-problems-1992.pdf#page=15. Exact primary: with 0∈S, gcd(S)=1 and T_{S,N}={sum_{i=0}^N a_i 2^i : a_i∈S}, how many consecutive integers can T_{S,N} contain? Finite integer digit set is the meaningful finite-cardinality setting. We solve every such S, including negative digits by translation. Example S={0,p,2q} is included whenever gcd(p,2q)=1.

**Theorem.** For every finite integer set S containing 0 with gcd(S)=1, define A_k=∑_{i=0}^{k-1}2^i S and R_k as the maximum number of consecutive integers in A_k. Then there is a positive, effectively computable rational constant λ(S) such that
R_k=λ(S)2^k+O_S(1).
Moreover R_k can be computed exactly via a finite-state dynamic program using O_S(k) integer arithmetic operations and O_S(1) integers of O(k) bits. One obtains R_{N+1} for Wang's notation, including the precise leading coefficient, without listing exponentially many elements.

If the set is not assumed finite, any infinite set with gcd1 contains a finite gcd1 subset, so the exponential lower bound survives but no general finite upper bound is possible (take S=Z). The exact algorithm and asymptotic with finite λ concern finite digit sets.

## 1. Carry sets and a uniform absorption bound
Translating digits by −min S translates A_k by −min S (2^k−1), leaving run lengths unchanged; the translated set still has gcd1 because 0 belonged to the original. Thus assume min S=0, M=max S≥1, and 0,M∈S. Then A_k⊂[0,M(2^k−1)], and C={0,...,M−1} is the carry universe. Define
F_b(C')={(c+s−b)/2 : c∈C', s∈S, c+s≡b mod2}, b∈{0,1}.
Each F_b maps subsets of C into subsets of C. Since S contains 0 and some odd number by gcd1, every nonempty carry set stays nonempty. Starting from {0} and reading low k bits of r∈[0,2^k−1] in increasing place order, the resulting carry set equals {q∈C : r+2^k q∈A_k}. This follows by the standard identity c+s=b+2c_next at each place, or by telescoping the k identities to give r+2^k c_final=Σ2^i s_i.

For a nonempty proper C'⊂C,
|F_0(C')|+|F_1(C')|=|C'+S|≥2|C'|+1.
Indeed C' and C'+M are disjoint subsets of C'+S. If equality |C'+S|=2|C'| held, then C'+s⊂C'∪(C'+M) for each s, so C'+s mod M⊂C' mod M. Translation preserves cardinality, hence C' mod M invariant under every s, and under their generated group, all Z/MZ by gcd1. A nonempty invariant subset must be full, contradiction.
Consequently at least one transition increases cardinality strictly and the full set is reachable from any nonempty state by at most M−1 chosen bits. The full state is absorbing because C+{0,M}=[0,2M−1], and F_b(C)=C for both b.

For a uniformly selected r (iid fair bits), within any block of M−1 bits, conditional on any nonfull state, the probability of hitting full is at least 2^{−(M−1)} (pad shorter paths using absorption). Thus for M≥2
Pr(Carry_k(r)≠C)≤(1−2^{−(M−1)})^{floor(k/(M−1))}.
For M=1, S={0,1} directly R_k=2^k. In each fixed high quotient band [q2^k,(q+1)2^k−1], q∈C, the fraction missing from A_k is at most the right-hand side. With at most B missing points in a band of length 2^k, its longest occupied run is at least (2^k−B)/(B+1). The bound thus tends to infinity uniformly in q. (Indeed it grows exponentially with some fixed positive rate.)

If [a,a+R_k−1]⊂A_k, then 2[a,a+R_k−1]+{0,d}⊂A_{k+1}=2 A_k+S for any odd d∈S. This union of even and odd progressions contains the interval from 2a+d−1 to 2a+2R_k−1 whenever R_k≥(d+1)/2; otherwise 2R_k−M≤0 or the same lower bound is trivial. Hence
R_{k+1}≥2R_k−M
for all k. As R_k is eventually >M, it follows that R_k=Θ_S(2^k) and R_k/2^k−M/2^k is a nondecreasing bounded sequence (upper bound R_k≤M(2^k−1)+1). In particular R_k/2^k has a positive limit. This part is independent of the exact algorithm below.

## 2. Exact finite-state recurrence
Use the reverse, deterministic carry automaton. Its state is a subset Q⊂C, and reading b moves to
G_b(Q)={c∈C : F_b({c})∩Q≠∅}.
For a high quotient q∈C, start at Q={q} and read the lower k bits of r in **decreasing** place order. Accept exactly when 0 belongs to the final subset. This is path reversal of the forward carry identity. Thus the lexicographically ordered accepted length-k binary words starting from {q} describe exactly the occupied points in the q-th band. Leading zero bits are read and count, so exactly k digits of the input are processed.

For each Q and integer k≥0 define the binary indicator string W_k(Q) of length 2^k, in lexicographic order, with a 1 for accepted words. It obeys
W_{k+1}(Q)= W_k(G_0(Q)) W_k(G_1(Q))
(concatenation), W_0(Q)=[1_{0∈Q}].
Maintain four integers a,p,s,l for each Q: a is the flag that every entry is 1, p and s are lengths of longest all-one prefix/suffix, l is the longest run. At k=0 all equal 1_{0∈Q}. Write a_i,p_i,s_i,l_i for the two child states at level k. Then
a'=a_0 a_1;
p'=p_0 if a_0=0, and 2^k+p_1 otherwise;
s'=s_1 if a_1=0, and 2^k+s_0 otherwise;
l'=max(l_0,l_1,s_0+p_1).
These are the exact concatenation rules. Finally concatenate W_k({0}),...,W_k({M−1}) with the same rules (each of size 2^k). The resulting longest-run value is R_k, because all of A_k lies in those bands. There are at most 2^M states. Precompute transitions by checking S, then O(2^M k) arithmetic operations and O(2^M) stored integers, each O(k+log M) bits, suffice. The bit-operation complexity with naive integer additions/comparisons is O_S(k²), not O_S(k) bits.

## 3. Rational limiting coefficient and O(1) error
The vector of boolean flags a_k is updated by a deterministic map on a finite set and hence is eventually periodic, with effectively computable period P. Divide p_k,s_k,l_k by 2^k, obtaining normalized variables. Once flags are periodic, normalized prefix and suffix updates are either (1+child)/2 or child/2, in each row. Over a full period their common update is affine rational and a contraction in supremum norm with factor 2^{−P}. There is a unique periodic cycle, rational because the fixed-point linear system has rational coefficients and an invertible matrix. Each normalized prefix/suffix differs from its phase's limit by O_S(2^{−k}).

Normalized run update is max(l_child0/2,l_child1/2,(s_child0+p_child1)/2). Replace the prefix/suffix inputs by their periodic limit values. This is a contraction of factor 1/2 in run variables, so has a unique periodic cycle. This cycle is rational: for each phase and state select any branch attaining its maximum at the periodic solution. Each selected equation either fixes a rational constant (cross branch) or is one-half of another variable at the previous phase. In a finite directed dependency graph, a path either reaches a rational constant or enters a cycle of multiplications by one-half, whose only solution is zero. Thus all cycle entries rational. They are effectively computable by enumerating the finitely many branch selections, solving these equations, and checking the max conditions. With actual prefix/suffix inputs, whose errors are O_S(2^{−k}), the normalized run error E_{k+1} satisfies E_{k+1}≤max(E_k/2,C_S 2^{−k}), so E_k=O_S(2^{−k}).

In the final concatenation of the M bands, the normalized longest run is the maximum of the individual normalized run values and, for q<r with all intermediate bands full, suffix(q)+prefix(r)+(r−q−1) (suffix/prefix here normalized). Therefore along each eventual period phase it has a rational limiting value and O_S(2^{−k}) error. But Section 1 proves R_k/2^k converges as an ordinary sequence, hence all these rational phase limits coincide in λ(S)>0. Multiplying the error by 2^k gives the claimed O_S(1) remainder. The algorithm for λ is finite and exact; it is not asserted to be efficient in M.

## Scope and related work
Finite sets with gcd one: this gives exact run lengths and a positive rational leading coefficient. Infinite sets retain the lower bound but need not have finite longest intervals. Standard carry automata credited; related Lagarias–Wang geometric tiles and Ferudun fixed-alphabet APs have different scope. Searches of the contemporary literature and public archives found no earlier matching result, not a guarantee of priority.

AI Usage: Research led by OpenAI Dot; independent OpenAI Dot mathematical/source review passed. No human peer review or Lean formalization claimed.
