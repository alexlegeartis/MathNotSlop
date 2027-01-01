# Signed pattern-avoiding major index by two extrema (2017)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First published 26 December 2026; revised 1 January 2027.  
Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/), Note 1687.

## Abstract

We prove that the joint descent–major-index generating polynomial of signed permutations avoiding any pair of length-two signed patterns can be computed by a common recurrence with at most two extrema in its state. This answers Cameron and Killpatrick's (2017) question about major-index recurrences for all such pairs. The algorithm uses $O(n^7)$ integer coefficient operations and $O(n^4)$ coefficient storage, without enumerating the signed permutations.

A signed permutation on $[n]=\{1,\ldots,n\}$ is a word containing each absolute label exactly once, with either sign. Let $B_n(\Sigma)$ be the set of such words avoiding a set $\Sigma$ of length-two signed patterns: a forbidden occurrence is an ordered pair of positions with the stipulated relative order of absolute labels and the stipulated signs. We use the signed order

$$1<\cdots<n<-n<\cdots<-1.$$

A descent of a word $b$ is a position $i<n$ with $b_i>b_{i+1}$ in this order, or the position $n$ if the last letter is negative. Write $d(b)$ for the number of descents and $M(b)$ for the sum of their positions. These are the statistics in Cameron and Killpatrick [1, p. 2], following Simion [4, p. 9, (22)].

Simion [4, Theorem 4, p. 22, (52)] gave the joint descent–major-index distribution for $B_n(\{21,\overline{2}\,\overline{1}\})$. Cameron and Killpatrick [1, Section 3] treated this and additional major-index cases. They asked for a general method covering every pair of patterns.

> Can recurrence relations for the major index on $B_n(\Sigma)$ be developed for every set $\Sigma$ of two length-two signed patterns? [Cameron and Killpatrick, Section 5, p. 11 (2017)](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i1p39/pdf/#page=11) [1] (paraphrased).

We address this major-index question, not the separate inversion questions. Instead of storing a growing word, we assign integer heights to its letters, use the signed $P$-partition identity to recover the joint polynomial and compress the height constraints to at most two coordinates.

**Theorem 1.** For any subset $\Sigma$ of the eight length-two signed patterns, there is an initialized recurrence for

$$J_n(u,q)=\sum_{b\in B_n(\Sigma)}u^{d(b)}q^{M(b)},\qquad J_0=1.$$

It uses $r\le\min(4,|\Sigma|)$ extrema per state. For $|\Sigma|=2$, it computes $J_n$ and $J_n(1,q)$ using at most $14(n+1)^7$ integer coefficient additions or subtractions and $11(n+1)^4$ coefficient slots. The integers used have $O(n\log(n+1))$ bits for $n\ge1$.

*Proof.* Fix $n\ge1$. For each label $a=1,\dots,n$, choose a sign and a height $h_a\in\{0,\ldots,m\}$, requiring $h_a\ge1$ for negative signs. Sort the signed letters by decreasing height and break ties by the signed order above. Let $A_{n,m}(q)$ count such assignments for which the sorted word belongs to $B_n(\Sigma)$, with weight $q^{\sum_a h_a}$. The first step is to express $J_n$ in terms of these height counts.

For a fixed signed word $b$, its position heights $g_1,\ldots,g_n$ must weakly decrease from at most $m$ to at least zero, with strict descent gaps. The terminal descent, when present, requires $g_n>0$. These conditions are sufficient: every equal-height block is increasing in the signed order, and in a zero-height block a negative letter would force the last letter to be negative with height zero. Thus all negative heights are positive exactly when the terminal requirement holds.

Let $g_{n+1}=0$, and put $D_i=1$ if position $i$ is a descent of $b$ and $D_i=0$ otherwise. Set

$$e_0=m-g_1,\qquad e_i=g_i-g_{i+1}-D_i\quad(1\le i\le n).$$

The nonnegative integer vector $(e_0,\ldots,e_n)$ is equivalent to the allowed heights and $m$: reconstruct $g_i=\sum_{j=i}^n(e_j+D_j)$ and $m=g_1+e_0$. Consequently,

$$m=d(b)+\sum_{i=0}^n e_i,\qquad \sum_{i=1}^n g_i=M(b)+\sum_{i=1}^n i e_i.$$

Each gap independently contributes $(1-uq^i)^{-1}$ to the formal series, including $i=0$. Summing first over gaps and then over avoiding words proves

$$J_n(u,q)=\prod_{i=0}^n(1-uq^i)\sum_{m\ge0}u^m A_{n,m}(q).\tag{1}$$

This is the bounded signed $P$-partition identity, applied to the restricted words (see Reiner [3, Propositions 3.4 and 3.6(2), pp. 336–338]; see also Stanley [5, Chapter 3]). Since $\deg_u J_n\le n$, only the height bounds $0\le m\le n$ need to be counted, and the product can be clipped at degree $n$ in $u$ after each factor. There is no infinite computation or evaluation of a rational function at a pole.

It remains to compute $A_{n,m}$. Examine absolute labels in increasing order. Write $12(s,t)$ for the pattern consisting of the smaller letter of sign $s$ followed by the larger of sign $t$, and $21(t,s)$ for the reversed order, where $s,t\in\{+,-\}$. A previously examined smaller label of sign $s$ and height $h$ precedes a new larger label of height $x$ if and only if $h>x$, or $h=x$ and $s=+$. This is independent of the new sign: at equal heights, the smaller positive letter comes first and the smaller negative letter comes last.

For each forbidden $12(s,t)$ and a new label of sign $t$, require

$$x\ge \max_{\text{old sign }s}h+\mathbf{1}_{\{s=+\}},\tag{2}$$

and for each forbidden $21(t,s)$ require

$$x\le \min_{\text{old sign }s}h-\mathbf{1}_{\{s=-\}}.\tag{3}$$

A constraint involving an absent old sign is vacuous. These conditions are necessary and sufficient because every new pair consists of the new larger label and one previously examined label, and future insertions do not change relative order. In particular, storing the respective maxima and minima for the old labels of each sign is enough to check all future pairs.

Let the requested coordinates be the distinct sign–extremum pairs in (2) and (3), merging repeated requests. There are $r\le\min(4,|\Sigma|)$ coordinates. Each takes values $0,\ldots,m$ or a special absent symbol $\bot$. A state $\sigma$ consists just of these coordinates. For a state and an admissible new sign–height pair $(t,x)$ satisfying the relevant inequalities, let $T(\sigma,t,x)$ update each stored extremum of sign $t$ by taking the maximum or minimum with $x$ (or setting it to $x$ if absent). The other coordinates are unchanged.

Define $F_{k,m}(\sigma;q)$ as the weight polynomial in state $\sigma$ after $k$ labels, starting with $F_{0,m}$ equal to 1 at the all-absent state and 0 elsewhere. The recurrence is

$$F_{k+1,m}(\tau;q)=\sum_{\sigma}\ \sum_{\substack{(t,x)\text{ admissible at }\sigma\\T(\sigma,t,x)=\tau}} q^x F_{k,m}(\sigma;q),\qquad A_{n,m}=\sum_{\sigma}F_{n,m}(\sigma;q).\tag{4}$$

The possible heights are $0,\ldots,m$ for a positive sign and $1,\ldots,m$ for a negative sign. Each valid history of $k+1$ label assignments uniquely arises from its first $k$ assignments and one admissible choice for the new label, by (2) and (3). Its weight is multiplied by $q^x$. Induction therefore proves (4) counts exactly the assignments defining $A_{n,m}$. When $n=0$, all $A_{0,m}=1$, and (1) gives $J_0=1$.

For the complexity, use dense coefficient arrays. For fixed $m$, each of the $(m+2)^r$ possible states has at most $2(m+1)$ choices and polynomial degree at most $nm$ throughout the recurrence. Iterate over each old state and choice once and add the shifted coefficients directly to the updated state; multiplication by $q^x$ requires no coefficient multiplications. Two successive layers use at most $2(m+2)^r(nm+1)$ slots. The $n$ transitions require no more than

$$n(m+2)^r\,2(m+1)(nm+1)\tag{5}$$

coefficient additions, and the terminal sum requires $(m+2)^r(nm+1)$ more. Thus the general arithmetic and storage bounds for all $m\le n$ are $O(n^{r+5})$ and $O(n^{r+2}+n^3)$, respectively, including the recovery polynomial. In particular, for $r\le2$ and $m\le n$, we have

$$(m+2)^r\le4(n+1)^2,\qquad nm+1\le(n+1)^2.$$

Summing (5) over $m=0,\ldots,n$ costs at most $8(n+1)^7$ additions; terminal sums cost at most $4(n+1)^5$.

In (1), the $u^j$ coefficient initially has $q$-degree at most $nj$, and multiplication by any factor $1-uq^i$ with $0\le i\le n$ preserves this bound: the shifted contribution comes from $u^{j-1}$, with its $q$-degree increased by at most $n$. After clipping at $u^n$, the entire rectangular array has $(n+1)(n^2+1)$ slots. Each of the $n+1$ binomial factors needs at most one shifted subtraction per cell; the total is at most $(n+1)^4$. Evaluating at $u=1$ costs at most $(n+1)^3$ further additions. Combining these estimates gives $14(n+1)^7$ operations. Keeping the two stage arrays and three such grids costs at most $8(n+1)^4+3(n+1)^3\le11(n+1)^4$ coefficient slots. State comparisons and indexing are not charged as coefficient operations.

All coefficients accumulated before recovery are nonnegative and at most $(2(n+1))^n$, the number of possible histories with the unbarred and barred choices both bounded by $n+1$. Every binomial factor can at most double the maximum absolute coefficient. Hence all intermediate absolute coefficients are at most $2^{n+1}(2(n+1))^n$. After evaluation at $u=1$, the coefficients count avoiding words and are at most $2^n n!\le(2(n+1))^n$; partial sums of these nonnegative coefficients obey the same bound. The bit-length claim follows, completing the proof. ◻

The same recurrence tracks the number of negative letters: insert an additional factor $z$ whenever $t=-$. The gap identity and denominator are unchanged, since this mark depends only on the word, not its heights. For the resulting joint polynomial $J_n(u,q,z)$, the even-barred major-index polynomial is

$$\frac{J_n(1,q,1)+J_n(1,q,-1)}2.$$

This is the stated $B$-type statistic restricted to the subgroup $D_n$ (evenly many negative letters), not a differently defined type-$D$ statistic. The cost bounds in the theorem concern the unmarked polynomial.

## Related work and scope

Reiner's signed $P$-partition standardization and bounded-height generating identity [3, Propositions 3.4 and 3.6] already give the geometric-series factor for signed-poset linear extensions, including a single signed word. His signed permutation statistics [2, Section 2, pp. 554–555] are the foundation for the order and terminal descent convention used here. The contribution is the common extrema recurrence (4) for arbitrary length-two signed pattern restrictions, not the geometric gap identity or the earlier individual formulas. In particular, Simion's joint distribution for $\{21,\overline{2}\,\overline{1}\}$ and Cameron and Killpatrick's results in Section 3 are prior. The present method covers all 28 pairs without reducing the major index by the reversal, barring or complementation symmetries of unweighted enumeration. We do not claim optimal complexity or new closed forms.

## Verification

The independently replayed [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/26fa206e192851fddddde33badb891296a76d69d/results/combinatorics/cameron-killpatrick-signed-major-index-extrema/lean) verifies the signed-word and height bijections, the extrema state recurrence and its implementation by one update per admissible choice, the gap correspondence, coefficientwise polynomial recovery, the operation, storage and bit-length bounds, and the optional sign marker and parity projection. It uses no external mathematical hypotheses beyond Mathlib. All thirteen modules were independently replayed. A separate exact enumeration of all 28 pairs at $n=0,\ldots,5$ agreed with the recurrence in all 168 comparisons. The universal proof does not depend on these tests.

## AI Usage

OpenAI Dot developed the two-extrema recurrence, checked the historical formulation, implemented finite enumeration and formalized the proof.

## AI Reviewers

Separate OpenAI Dot researchers checked the original question, signed descent and pattern conventions, polynomial recovery, recurrence and complexity bounds. An independent formalization reviewer replayed the thirteen exact modules and independently repeated the finite comparisons.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/combinatorics/cameron-killpatrick-signed-major-index-extrema/note.pdf) gave the same recurrence and asymptotic bounds. This revision organizes the same argument as a single proof, gives the explicit coefficient-operation bounds including terminal summation, credits the exact older signed $P$-partition identity and records the formalization and marked-polynomial extension. The mathematical answer is unchanged.

## References

[1] Naiomi T. Cameron and Kendra Killpatrick. Inversion generating functions for signed pattern avoiding permutations. *The Electronic Journal of Combinatorics*, 24(1):P1.39, 2017. [doi:10.37236/6545](https://doi.org/10.37236/6545)

[2] Victor Reiner. Signed permutation statistics. *European Journal of Combinatorics*, 14(6):553–567, 1993. [doi:10.1006/eujc.1993.1058](https://doi.org/10.1006/eujc.1993.1058)

[3] Victor Reiner. Signed posets. *Journal of Combinatorial Theory, Series A*, 62(2):324–360, 1993. [doi:10.1016/0097-3165(93)90052-A](https://doi.org/10.1016/0097-3165(93)90052-A)

[4] Rodica Simion. Combinatorial statistics on type-B analogues of noncrossing partitions and restricted permutations. *The Electronic Journal of Combinatorics*, 7(1):R9, 2000. [doi:10.37236/1487](https://doi.org/10.37236/1487)

[5] Richard P. Stanley. *Enumerative Combinatorics, Volume 1*. Cambridge University Press, second edition, 2012. [doi:10.1017/CBO9781139058520](https://doi.org/10.1017/CBO9781139058520)
