# Original question

A cyclic permutation $[w]$ is the rotation class of a word $w$ of distinct ordered labels. A cyclic shuffle of disjoint cyclic permutations is a cyclic permutation on their union whose restrictions to the two sets of labels give the two inputs. The cyclic descent set is the rotation class of $\{i:w_i>w_{i+1}\}$, with indices taken cyclically. A statistic is cyclic shuffle-compatible if the multiset of its values over the cyclic shuffles depends only on the lengths and the statistic values of the inputs. A cyclic descent statistic depends only on length and the cyclic descent set.

Liang, Sagan and Zhuang asked (Liang, Sagan, and Zhuang 2024, Question 6.4, p. 33 of the preprint):

> Is every cyclic shuffle-compatible statistic a cyclic descent statistic?

# The parity statistic

Put $s([w])=0$ at even lengths and $s([w])=\operatorname{sgn}(w)$ at odd lengths, where $\operatorname{sgn}(w)$ is the sign of the relative-order permutation written in one-line notation, not the sign of an abstract cycle. A one-place rotation is the product of $|w|-1$ adjacent transpositions, so the sign is independent of the chosen representative when $|w|$ is odd.

For two nonempty inputs of lengths $a,b$, fix one letter from the first input as the first letter of each output representative. Choose the other $a-1$ positions of the first input and one of the $b$ rotations of the second input. These choices give a bijection, so the total number of cyclic shuffles is $b\binom{a+b-1}{a-1}$. If $a+b$ is even, all of their $s$-values are zero.

If $a+b$ is odd, name the inputs so that the first has even length, and again fix one of its letters at the start. The suffix contains an odd number of letters from each input. Partition it into adjacent pairs at positions $(2,3),(4,5),\ldots$. Some pair contains one letter from each input, since otherwise both counts would be even. Exchange the letters of the first such pair. The two restricted orders are unchanged, the first mixed pair stays in place, and the sign changes. Thus this exchange pairs all positive outputs with negative outputs, independently of the inputs. An empty input, if allowed, is the shuffle identity. This proves cyclic shuffle compatibility.

At every odd length $n\geq5$, the words $12435\,6\cdots n$ and $13425\,6\cdots n$ both have cyclic descents at the displayed positions $3$ and $n$, while exchanging the labels $2$ and $3$ changes the sign.

# Why length five is first

Up to increasing relabeling, the cyclic descent set already determines the cyclic permutation at lengths at most three. At length four use representatives starting at $1$. The only cyclic descent classes with multiple elements are $\{1243,1342\}$ and $\{1324,1423\}$. For $j=1,2,3$, shuffle the singleton $j$ with the increasing 3-cycle on the other labels. The outputs in the three cases are

- $j=1$: $\{1234,1342,1423\}$.

- $j=2$: $\{1234,1342,1324\}$.

- $j=3$: $\{1234,1243,1324\}$.

Both input values are independent of $j$ for any cyclic permutation statistic. Thus the three multisets of output values must be equal for a compatible statistic. Comparing consecutive rows and cancelling the common entries gives equality within each displayed cyclic descent class.

# Related work and scope

Kantarcı Oğuz (Oğuz 2022) gave a counterexample to the earlier, linear shuffle-compatibility conjecture (preprint in 2018). Liang, Sagan and Zhuang observe that the cyclic statistic induced from that example is not cyclic shuffle-compatible. The parity construction is different and gives witnesses at arbitrarily large odd lengths. It answers Question 6.4, not the preceding questions on joint compatibility or the lifting lemma.

# AI Usage

OpenAI Dot selected and screened the question, formulated the odd-length parity statistic and the adjacent-pair sign-reversing involution, and checked the length-four obstruction by enumerating the three displayed shuffle sets.

# AI Reviewers

A separate OpenAI research agent checked representative independence, shuffle counting, the involution and the sharp minimum length.





Liang, Jinting, Bruce E. Sagan, and Yan Zhuang. 2024. “Cyclic Shuffle-Compatibility via Cyclic Shuffle Algebras.” *Annals of Combinatorics* 28: 615–54. <https://doi.org/10.1007/s00026-023-00669-9>.





Oğuz, Ezgi Kantarcı. 2022. “A Counterexample to the Shuffle Compatibility Conjecture.” *The Electronic Journal of Combinatorics* 29 (3): Paper P3.51. <https://doi.org/10.37236/10957>.




