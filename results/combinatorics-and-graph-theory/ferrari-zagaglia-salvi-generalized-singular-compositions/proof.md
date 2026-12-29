# Generalized singular compositions with two distinct parts (2017)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

A two-valued aperiodic composition admits a generalized singular merge for a specified nonzero rotation precisely when exactly one rotation orbit consists of a single run of each value and all other orbits are constant. The merge positions are uniquely determined by the two transitions, and aperiodicity is automatic under this orbit condition. The classification gives explicit counts for a fixed rotation and for a fixed multiplicity of either value, answering the question of Ferrari and Zagaglia Salvi from 2017.

Exact original: Margherita Maria Ferrari and Norma Zagaglia Salvi, “Aperiodic Compositions and Classical Integer Sequences”, Journal of Integer Sequences 20 (2017), Article 17.8.8, published September 5 2017, §5 Conclusion, printed pp.10–11, Eq. (12) and explicit final question p.11. https://cs.uwaterloo.ca/journals/JIS/VOL20/Salvi/salvi3.pdf#page=11. Source first treats adjacent pair merging (1), including Theorems4 and11 and Proposition2, then explicitly asks for necessary and sufficient conditions for a given two-valued aperiodic composition to satisfy the generalized (h,i,j)-singularity condition allowing nonadjacent pairs. We give exactly this full classification.

## Normal form

Fix length $k\ge2$, two distinct positive integers $a,b$, and a composition $x=(x_1,\ldots,x_k)$ taking both these values. All subscripts are modulo $k$. A word is aperiodic if it is not a proper power of a shorter word, equivalently no rotation by a nonzero residue fixes it. For $1\le i<j\le k$, let $M_{i,j}(x)$ mean the length-$(k-1)$ word obtained by adding $x_j$ to $x_i$ and deleting the j-th entry, with all other positions in their existing order. Write $R_hx=(x_{1+h},\ldots,x_{k+h})$ for the rotation by $h$ entries, $1\le h<k$. The source Eq.(12) is precisely


$$
M_{i,j}(x)=M_{i,j}(R_hx).
$$


Fix a nonzero h and put $d=\gcd(k,h)$ and $L=k/d$. Under $u\mapsto u+h$ the cyclic index set splits into d disjoint orbits of length L, namely residue classes modulo d. On each orbit use the circular order given by repeatedly adding h.

**Theorem.** A two-valued aperiodic composition admits a pair $i,j$ satisfying Eq.(12) for the specified h if and only if all but exactly one of these d orbits are constant, and on the unique nonconstant orbit the entries equal to a form one nonempty proper circular interval (a single run), so the remaining entries constitute one nonempty run of b. All words of this form are automatically aperiodic. The pair $i,j$ is uniquely determined: its indices are the two $u$ at which $x_u\ne x_{u+h}$, ordered increasingly as ordinary indices. In particular they lie in the same residue class modulo d.

This describes every allowable h as well as both merge locations; to test whether a given composition is generalized singular for some h, apply the displayed orbit rule over the finitely many h from 1 to k−1. It is not necessary to guess the pair of positions or to test merged word equality.

## Proof

Comparing the words in Eq.(12) shows


$$
x_u=x_{u+h}\quad(u\notin\{i,j\}),\qquad x_i+x_j=x_{i+h}+x_{j+h}.
$$


Conversely these equalities imply Eq.(12), since the words compare coordinate-by-coordinate after the same deletion j. In fact the second equality follows from the first, because $R_hx$ permutes all k entries and hence preserves their total.

Aperiodicity rules out zero mismatches; exactly one mismatch is impossible by preservation of the multiset of entries under rotation (or simply total sum). Thus Eq.(12) holds for a pair exactly when the shift has two mismatch indices, and the pair is unique.

In the circular order on each h-orbit, a mismatch is precisely a change from a to b or from b to a across one step. Each orbit has an even number of changes, equal to twice its number of a-runs if it contains both symbols. Therefore two changes in total imply that precisely one orbit is nonconstant and that this orbit has exactly one a-run and one b-run. Conversely such a configuration has two changes, so exactly the displayed pair gives Eq.(12).

For completeness, every configuration constructed by this rule is indeed aperiodic. If rotation by t fixed the word, it would permute the h-orbits and preserve whether each orbit is constant. The unique nonconstant orbit would be mapped to itself, hence d divides t. Since h/d is invertible modulo L, translation by t acts on this orbit as translation by some number q of h-steps. But the nonconstant orbit contains exactly one change a→b, which must be fixed by such a translation. Thus q=0 modulo L, so t=0 modulo k. No nonidentity rotation fixes the word.

The original adjacent case has the extra constraint that the two change indices are consecutive (cyclically or linearly as specified in the source). Since they lie on the same h-orbit, adjacent distinct indices force d=1. Thus the original Proposition2 exclusion of noncoprime h is recovered, while it no longer holds for nonadjacent merging. For example $k=6,h=2$, word $(a,a,b,a,b,a)$ has exactly the two mismatch indices 1 and 5, so is (2,1,5)-singular and is aperiodic despite d=2. Source example (1,1,2,2,2) with h=4 has mismatches at 1 and 3, recovered by the rule.

## Exact enumeration companion

For specified h, k, fixed ordered values a and b (not identifying the symbols) and labeled positions, the number of such compositions counted across all total sums is exactly


$$
d L(L-1)2^{d-1}.
$$


Choose the unique mixed orbit in d ways, its first a in L ways (the position whose predecessor in the h-order carries b), its a-run length in $1,\ldots,L-1$, and the independent constant labels of the other d−1 orbits. This parametrization is unique. Since every such word is aperiodic, the number of cyclic rotation classes for this fixed h is $(L-1)2^{d-1}$, dividing by k; the fixed h condition is preserved by rotations. We do not add these counts over h, because a word can have more than one eligible shift.

Moreover for fixed number m of occurrences of a, write $m=uL+r$ with $0\le r<L$. The count is zero for r=0, whereas for $1\le r<L$ it is


$$
dL\binom{d-1}{u},
$$


with binomial zero if u is outside 0,…,d−1. Necessarily the unique mixed orbit has a-run length r and exactly u other orbits are entirely a, which proves the formula. Thus for prescribed total sum n the answer is obtained by the unique possible integer $m=(n-kb)/(a-b)$, provided $0<m<k$; otherwise no two-valued composition has that total. The enumeration is a companion consequence of the classification, not a separately posed historical question. The proof is entirely structural.

## Related work and scope

The original adjacent case, Proposition 2 and Theorem 11, already employs rotation-cycle decomposition. The 2018 companion [Cyclic compositions and cycles of the hypercube](https://doi.org/10.1007/s00010-018-0554-7) specifies cyclically consecutive merges in its accessible abstract. The [January 2017 thesis](https://hdl.handle.net/10589/131182) discusses cyclic compositions and hypercube paths and cycles in its abstract; the full thesis and the full later article were not publicly accessible. The new criterion for arbitrary nonadjacent pairs, automatic aperiodicity and fixed-rotation counts answer one original question only.

## AI Usage
OpenAI Dot developed the orbit criterion and counts.

## AI Reviewers
A separate OpenAI Dot agent independently checked the source, full mathematics and related work.
