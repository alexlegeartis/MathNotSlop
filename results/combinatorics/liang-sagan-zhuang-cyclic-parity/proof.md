# An adjacent-pair proof of cyclic shuffle parity (2022)

Alexey Kravatskiy

Research led by OpenAI Dot

First published 23 December 2026; revised 1 January 2027

## Abstract
We prove by an adjacent-pair involution that the odd-length permutation sign, extended by zero at even lengths, is cyclic shuffle-compatible. He (2026) had already given this counterexample to Liang, Sagan and Zhuang's (2022) Question 6.4 using a different sign-reversing bijection. We also show that every cyclic shuffle-compatible statistic is a cyclic descent statistic through length four, and give witnesses to failure at every odd length from five onward.

A cyclic permutation $[w]$ is the rotation class of a finite word $w$ of distinct positive integers, with the empty word allowed. A cyclic permutation statistic is invariant under increasing relabeling as well as rotation. A cyclic shuffle of two disjoint cyclic permutations is a cyclic permutation on their union whose restrictions to the two sets of labels belong to the two input rotation classes. Equivalently, a representative is a linear shuffle of rotated representatives of the inputs. Each distinct cyclic output is counted once.

For a nonempty word $w=w_1\cdots w_n$, its cyclic descent positions are
$$
 D(w)=\{i\in\{1,\ldots,n\}:w_i>w_{i+1}\},
 \qquad w_{n+1}=w_1.
$$
For the empty word the set is empty. The cyclic descent statistic $\operatorname{cDes}[w]$ in Liang, Sagan and Zhuang [3, Section 1.1] is the multiset of these sets over all rotations of $w$. For fixed length, equality of these multisets is equivalent to equality of the rotation classes of the positions: a rotation of one representative's positions produces a rotation of the entire multiset, and any member of the multiset determines its rotation class. This preserves all multiplicities, even when a descent pattern is periodic. A cyclic descent statistic depends only on length and $\operatorname{cDes}$.

A statistic is cyclic shuffle-compatible if the multiset of its values over the cyclic shuffles depends only on the lengths and the statistic values of the inputs. Liang, Sagan and Zhuang ask:
> Is every cyclic shuffle-compatible statistic a cyclic descent statistic? [Liang, Sagan and Zhuang, Question 6.4, p. 33 (2022)](https://arxiv.org/pdf/2212.14522v1#page=33) [3].

He [1, Proposition 1 and Theorem 2] ([version 1](https://worldresearchstate.com/research/papers/WRS-P006436/v/1/)) gave a negative answer on 10 December 2026, using precisely the statistic and length-five witnesses below. His sign-reversing bijection rotates the *labels* of the even-length input by one step in their cyclic order. Here we retain the same counterexample but use an adjacent-pair involution of the interleavings. We also determine the first possible failure length for arbitrary compatible statistics.

**Theorem 1.** Define
$$
 s([w])=
 \begin{cases}
  (-1)^{\operatorname{inv}(w)},& |w|\text{ odd},\\
  0,& |w|\text{ even},
 \end{cases}
$$
where $\operatorname{inv}(w)$ counts ordinary inversions of the one-line word. This statistic is cyclic shuffle-compatible and is not a cyclic descent statistic. There are equal-length witnesses at every odd length $n\ge5$. Conversely, for *every* cyclic shuffle-compatible statistic, equal cyclic descent multisets of words of equal length at most four imply equal statistic values. Thus five is the sharp first possible failure length.

**Proof.** A one-place rotation is the product of $|w|-1$ adjacent transpositions. Hence odd-length sign is invariant under choice of representative. The inversion parity is also invariant under increasing relabeling, and the even-length value is constant. This is the ordinary relative-order sign of a representative, not the sign of the abstract cycle.

For nonempty inputs of lengths $a,b$, fix one letter of the first input as the first letter of every output representative. Choose the other $a-1$ positions of the first input among the remaining $a+b-1$ positions. Its circular order and distinguished first letter determine how to fill these positions. Independently choose one of the $b$ rotations of the second input to fill the rest. The two choices are recovered from the output, proving the exact count
$$
                         N=b\binom{a+b-1}{a-1}.
$$
If $a+b$ is even, all $N$ outputs have value zero.

If $a+b$ is odd, name the inputs so that the first has positive even length. Fix one of its letters at the start as before. The suffix contains an odd number of letters from each input, and has even length. Partition this suffix into consecutive pairs at positions $(2,3),(4,5),\ldots$. Some pair has one letter from each input, since otherwise both counts would be even. In the first such pair exchange the two letters. The restricted orders are unchanged, the first mixed pair stays in place, and the distinguished letter remains first. The operation is therefore an involution on the distinct anchored representatives. An adjacent transposition reverses the ordinary sign, so exactly $N/2$ outputs have each sign. This is a different proof of the complete shuffle law in He [1, Theorem 2]. In contrast to his successor relabeling, the first mixed pair is exchanged without changing either alphabet's linear restricted order.

An empty input is the shuffle identity, including when both inputs are empty. Thus the whole multiset of output values depends only on input lengths and values.

At every odd length $n\ge5$, consider the two words
$$
                         12435\,6\cdots n,\qquad
                         13425\,6\cdots n.
$$
They have the same cyclic descent positions, $\{3,n\}$, so their cyclic descent multisets agree. The first has one inversion and the second two, or equivalently they differ by exchanging $2$ and $3$. Their signs are different. The length-five pair is the one in He [1, Proposition 1]; appending the increasing tail preserves the two properties.

It remains to show that length five is first, a statement about *all* compatible statistics. Standardization reduces each length to permutations on $\{1,\ldots,n\}$, and for nonempty words we use the representative starting at $1$. There is only one at lengths one and two, and at length three the two representatives $123$ and $132$ have different numbers of cyclic descents. The empty word is unique. At length four the complete list of representatives and cyclic descent positions is
$$
\begin{array}{c|c@{\qquad}c|c}
 1234&\{4\}&1243&\{3,4\}\\
 1324&\{2,4\}&1342&\{3,4\}\\
 1423&\{2,4\}&1432&\{2,3,4\}.
\end{array}
$$
Thus the only nontrivial descent fibres are $\{1243,1342\}$ and $\{1324,1423\}$: two adjacent descents and two alternating descents have distinct rotation classes.

Let $T$ be an arbitrary cyclic shuffle-compatible statistic. For $j=1,2,3$ shuffle the singleton $j$ with the increasing $3$-cycle on the other labels. The three output sets, represented starting at $1$, are
$$
\begin{array}{c|l}
 j&\text{cyclic shuffles}\\ \hline
 1&1234,\ 1342,\ 1423\\
 2&1234,\ 1342,\ 1324\\
 3&1234,\ 1243,\ 1324.
\end{array}
$$
All three singleton inputs have equal statistic values by increasing relabeling, and the three increasing cycles have equal statistic values for the same reason. Compatibility requires equality of the three multisets of $T$-values. Cancelling the common entries of the first two gives $T([1423])=T([1324])$; cancelling the common entries of the last two gives $T([1342])=T([1243])$. Therefore $T$ cannot separate either descent fibre at length four. Together with the length-five witnesses, this proves sharpness.
□

## Related work and scope

Kantarcı Oğuz [2, Definition 3 and Theorem 5] gave a counterexample to the earlier *linear* shuffle-compatibility conjecture (preprint 2018). Her Proposition 2 uses a similar multiset-cancellation argument to rule out shorter linear counterexamples. The rotation-multiset lift of her statistic is not a cyclic counterexample: He [1, Section 3, Table 1] points out that at length four every rotation multiset has two values of each sign and at other lengths it depends only on length. Under the definition in Liang, Sagan and Zhuang [3, Section 5], that lift is therefore actually cyclic shuffle-compatible but cannot distinguish a cyclic descent fibre, contrary to the compatibility assertion following their Question 6.4. This correction is He's.

The odd-length sign statistic, its shuffle law and its length-five witness are prior results of He. The distinction here is the adjacent-pair proof and the universal exclusion of failures at lengths below five. We make no claim to a first resolution of Question 6.4, nor to the separate questions on joint compatibility or the lifting lemma.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/184fde0b4048723d5901bc26f8f36eaf4e84ec7a/results/combinatorics/liang-sagan-zhuang-cyclic-parity/lean) verifies the full source definitions, including positive distinct labels, rotations, standardization invariance, distinct cyclic outputs, and exact multisets of cyclic descents and statistic values. It proves the sign counterexample, witnesses at all odd lengths $n\ge5$, and universal descent dependence at $n\le4$. Its sign cancellation is expressed recursively by examining the first adjacent pair, and its finite enumeration checks all normalized rotation classes through length four. These are formal proofs without additional theorem hypotheses, not a check of only finitely many larger lengths. The eleven modules were independently replayed using Lean 4.33.1 and Mathlib. The separate prior comparison with He and the description of Kantarcı Oğuz's lift are literature attribution, not part of the formal statement.

## AI Usage
OpenAI Dot selected the question, developed the adjacent-pair argument and checked the small-length obstruction. The proof was subsequently formalized and the prior-work comparison updated.

## AI Reviewers
Separate AI review checked the source correspondence, the full shuffle law, sharpness and the eleven-module Lean replay. This is not human peer review.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/combinatorics/liang-sagan-zhuang-cyclic-parity/note.pdf) did not credit He's earlier counterexample. This revision identifies it and his correction concerning the rotation-multiset lift, makes the cyclic descent convention explicit, and records the formalization of the alternative proof and the sharp length bound. The mathematical conclusions are unchanged.

## References

[1] Zixuan He. A cyclic shuffle-compatible statistic outside the descent fibres. World Research State, [WRS-P006436-v1](https://worldresearchstate.com/research/papers/WRS-P006436/v/1/), 2026. [doi:10.5281/zenodo.25038619](https://doi.org/10.5281/zenodo.25038619).

[2] Ezgi Kantarcı Oğuz. A counterexample to the shuffle compatiblity conjecture. *The Electronic Journal of Combinatorics*, 29(3):P3.51, 2022. [doi:10.37236/10957](https://doi.org/10.37236/10957), [arXiv:1807.01398v1](https://arxiv.org/abs/1807.01398v1).

[3] Jinting Liang, Bruce E. Sagan, and Yan Zhuang. Cyclic shuffle-compatibility via cyclic shuffle algebras. *Annals of Combinatorics*, 28(2):615–654, 2024. [doi:10.1007/s00026-023-00669-9](https://doi.org/10.1007/s00026-023-00669-9), [arXiv:2212.14522v1](https://arxiv.org/abs/2212.14522v1).
