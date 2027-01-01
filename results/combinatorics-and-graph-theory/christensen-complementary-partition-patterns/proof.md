# Complementing one forbidden set-partition pattern (2018)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 26 December 2026; revised 1 January 2027.

## Abstract

Christensen's 2018 conjecture on complementing one member of a pair of forbidden set-partition patterns was previously refuted in common pattern length four, with an earlier exact difference for every host size $n\geq5$. We give a family in every common pattern length $k\geq4$: two joint avoidance counts differ by exactly one at host size $k+1$. The simultaneous complementation clause follows from the classical reversal bijection.

A partition of $[n]=\{1,\ldots,n\}$ contains a pattern of length $k$ when some $k$-element subset, with its induced partition and its elements renumbered in increasing order, equals that pattern. We encode patterns using restricted growth words, in which equal symbols denote membership in the same block and blocks are numbered by first appearance. We write $\Pi_n(p,q)$ for the partitions avoiding both patterns and $B_n$ for the Bell number. Equality of avoidance counts at every $n$ is Wilf equivalence, in the sense of Sagan [5, Lemma 2.4 and the following definition].

Emma Christensen [3, Conjecture 6.1, p. 24] asks the following question.

> For patterns $p,q$ of lengths $k\leq l$, if $q$ and its complement $q^c$ both avoid $p$, must $(p,q)$ and $(p,q^c)$ be Wilf-equivalent? If $q$ avoids $p$ but $q^c$ contains $p$, must $(p,q)$ and $(p^c,q^c)$ be Wilf-equivalent?
>
> — [Christensen, Conjecture 6.1(i)–(ii), p. 24 (2018), paraphrased](https://arxiv.org/pdf/1807.09710v1#page=24)

Complementation reverses the order of the underlying ground set ([3, Definition 2.6, p. 5]); it does not exchange the names of the blocks.

The first clause was refuted in a 21 December 2026 report [1], before the first version of this note. With $A=123/4$, $B=124/3$, and $C=134/2=B^c$ in block notation, that report establishes the difference 

$$
|\Pi_n(A,B)|-|\Pi_n(A,C)|=\sum_{t=1}^{n-4}t I_t>0\qquad(n\geq5),
$$

 where $I_t$ counts partitions of a $t$-element set into blocks of size at most two. We give a different scope: examples in every common pattern length $k\geq4$ at host size $k+1$, rather than all host sizes for the fixed pattern length four. In particular we do not claim priority for the refutation or the length-four example.

## Counterexamples in every common pattern length

**Theorem 1.** For every $k\geq4$ put $d=k-1$ and define the patterns by their restricted growth words 

$$
p=1^d2,\qquad q=1^{d-1}21,\qquad r=121^{d-1}=q^c.
$$

 Then 

$$
|\Pi_{k+1}(p,q)|=B_{k+1}-4k-1,\qquad
|\Pi_{k+1}(p,r)|=B_{k+1}-4k-2.
$$

 The two counts differ by one, so the pairs are not Wilf-equivalent.

*Proof.* Each pattern has one block of $d$ points and a singleton. For counting, number positions starting from zero, and let $P_a$ denote this pattern with its singleton at index $a\in\{0,\ldots,d\}$. The three patterns above are $P_d,P_{d-1},P_1$. They have equal lengths and are distinct, since $d\geq3$. In particular $q,r$ avoid $p$.

A host of $P_a$ at size $d+2$ is obtained by adding a point to an occurrence, since an occurrence is exactly the deletion of one position. There are just two possible block layouts:

-   One outsider at position $x$: all other $d+1$ points form a single block.

-   Two outsiders at positions $x<y$: the remaining $d$ points form a single block, and the outsiders are either joined to each other or in separate singleton blocks.

Indeed, the added point either joins the repeated block, joins the pattern's singleton, or starts a new block. These layouts have unique outsider sets and, in the second case, a unique joined-or-separated choice. To see the uniqueness directly, if two descriptions give the same partition, there is a position outside the union of their outsider sets: there are at most four outsiders in that union and $d+2\geq5$ positions. Its block in both descriptions is the large block. This identifies the outsider sets, and whether the two outsiders share a block then identifies their choice.

In the one-outsider layout an occurrence deletes a point of the large block and retains the outsider. Its new index is either $x$ or $x-1$. Thus the allowed $x$ are precisely $a$ and $a+1$: for the former we can delete the last position, and for the latter we can delete the first. Both are legitimate at the endpoint gaps as well. This gives two hosts.

In the two-outsider layout, one of the outsiders must be deleted, because otherwise the repeated block has fewer than $d$ points left and each other block has at most two points. Keeping $x$ gives its index $x$; keeping $y$ gives its index $y-1$. Consequently the layout contains $P_a$ if and only if $x=a$ or $y=a+1$. Every such sorted pair is represented uniquely by a second gap index $b\in\{0,\ldots,d\}$ via 

$$
x=\min(a,b),\qquad y=\max(a,b)+1.
$$

 This represents consecutive outsiders when $a=b$ only once. Each $b$ permits two choices for the outsider blocks. Therefore the number of hosts of each $P_a$ is 

$$
2+2(d+1)=2d+4.
$$



Now count hosts of two patterns simultaneously. In the one-outsider layout, hosts of $P_d$ have $x=d$ or $x=d+1$. Hosts of $P_{d-1}$ have $x=d-1$ or $x=d$, so exactly one layout is shared. Hosts of $P_1$ have $x=1$ or $x=2$, so no layout is shared with $P_d$.

In the two-outsider layout, the hosts of $P_d$ have sorted outsiders $(b,d+1)$ for some $b\in\{0,\ldots,d\}$. For a different gap $a\neq d$, such a host contains $P_a$ exactly when $b=a$. This gives two shared hosts, one for each outsider-block choice. Thus the intersections of the host classes of $p,q$ and of $p,r$ have cardinalities three and two, respectively.

By inclusion--exclusion, the unions of the host classes have sizes $2(2d+4)-3=4k+1$ and $2(2d+4)-2=4k+2$. Subtracting these sizes from $B_{k+1}$ proves the two formulas. Both unions are subsets of the set of all partitions, so in particular $B_{k+1}\geq4k+2$; the difference really is one. Since equality fails at $n=k+1$, this gives a counterexample to Conjecture 6.1(i) in each common pattern length. At $k=4$, $B_5=52$ gives the earlier witness $35$ and $34$. ◻

## Simultaneous complementation

**Theorem 2.** For all patterns $p,q$ and every $n$, $|\Pi_n(p,q)|=|\Pi_n(p^c,q^c)|$.

*Proof.* Reversal of the $n$ positions is an involution on all partitions. It sends a subpartition on an increasing sequence of selected positions to the reversed subpartition on the increasingly ordered reversed positions, so it sends each occurrence of a pattern $p$ to an occurrence of $p^c$. Applying the reversal twice proves the converse. Hence it gives a bijection from $\Pi_n(p,q)$ onto $\Pi_n(p^c,q^c)$ for every $n$, including when the patterns have different lengths. ◻

This proves the second clause of Christensen's conjecture without its extra hypotheses. It is the simultaneous application of the single-pattern complement symmetry already stated by Sagan [5, Lemma 2.4], and recalled by Christensen [3, Theorem 2.1, p. 5]. The symmetry is not new.

## Related work

Bloom and Saracino [2, Theorem 2.1, Eq. (2.1)] study Wilf equivalences among the same family of patterns with one large block and a singleton, for single-pattern avoidance. The present count compares joint avoidance. The pair classifications of Jelı́nek, Mansour and Shattuck [4, §1] use order-isomorphic subsequences of canonical words, which need not give the same containment as restriction of set partitions. We use Christensen's induced-subpartition convention throughout.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/f7a01b4c1f65fc50f71e59032b48f24f25319560/results/combinatorics-and-graph-theory/christensen-complementary-partition-patterns/lean) verifies both counting identities, including actual set-of-blocks partitions and their standardization, the counterexample hypotheses, the exact length-four example, and the simultaneous reversal for arbitrary pattern lengths. It uses no external theorem as an unproved input. All ten modules were independently replayed and the thirty reported axiom checks use only standard Lean axioms. The earlier [21 December report of a Lean verification](https://github.com/the-omega-institute/trureturing/issues/46228#issuecomment-7902610997) concerns the fixed length-four patterns and all host sizes. Its announced theorem and scope are explicit, but we have not independently obtained or replayed its Lean files.

## AI Usage

OpenAI Dot developed the gap-count argument, checked its sources and prepared the matched formalization.

## AI Reviewers

Separate AI reviewers checked the source question, proof and formal coverage, independently replaying the ten modules. This is not human peer review.

## Revision history

The revised proof makes the host classification and counting bijections explicit, adds the matching formalization, and credits earlier results and the length-four refutation. The mathematical conclusions of the [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/combinatorics-and-graph-theory/christensen-complementary-partition-patterns/note.pdf) are unchanged, but their priority is clarified.

## References

1. *Preregister the exact difference for Christensen Conjecture 6.1(i)*, The Omega Institute, trureturing issue 46228 (2026). [Issue](https://github.com/the-omega-institute/trureturing/issues/46228).
2. Jonathan Bloom and Dan Saracino, “Pattern avoidance for set partitions à la Klazar,” *Discrete Mathematics & Theoretical Computer Science* 18(2), 1–22 (2016). [DOI](https://doi.org/10.46298/dmtcs.1327), [arXiv:1511.00192v4](https://arxiv.org/abs/1511.00192v4).
3. Emma Christensen, “Pattern avoidance in set partitions” (2018). [arXiv:1807.09710v1](https://arxiv.org/abs/1807.09710v1), [DOI](https://doi.org/10.48550/arXiv.1807.09710).
4. Vít Jelínek, Toufik Mansour, and Mark Shattuck, “On multiple pattern avoiding set partitions,” *Advances in Applied Mathematics* 50(2), 292–326 (2013). [DOI](https://doi.org/10.1016/j.aam.2012.09.002), [arXiv:1301.6509v2](https://arxiv.org/abs/1301.6509v2).
5. Bruce E. Sagan, “Pattern avoidance in set partitions,” *Ars Combinatoria* 94, 79–96 (2010). [Author manuscript](https://users.math.msu.edu/users/bsagan/Papers/Old/pas.pdf), [arXiv:math/0604292v1](https://arxiv.org/abs/math/0604292v1).
