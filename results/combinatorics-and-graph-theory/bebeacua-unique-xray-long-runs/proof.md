# A forced-entry proof for long runs in unique permutation X-rays (2005)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First published 24 December 2026; revised 31 December 2026.  
Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/), Note 1216.

## Abstract

We give a forced-entry proof for a family previously exhibited in a public Linked-Liszt repository note and in Garcia-Milà (2026). Its permutations are uniquely determined by their antidiagonal X-rays, with runs of $k+1$ positive entries at order $4k+1$. The order-nine example refutes the 2005 conjecture of Bebeacua, Mansour, Postnikov and Severini. Garcia-Milà proved the sharp maximum at every order. Our argument is an alternative proof of attainment within permutation matrices, not a new resolution of the conjecture or a new upper bound.

For $\pi\in S_n$, let

$$
h_s=\#\{i:i+\pi(i)=s\},\qquad 2\le s\le2n.
$$

The antidiagonal X-ray $x(\pi)$ is $(h_2,\ldots,h_{2n})$; thus $x_{s-1}=h_s$ in the indexing of Bebeacua, Mansour, Postnikov and Severini [2]. Its degeneracy $\delta(x(\pi))$ is the number of permutations with that X-ray. They conjectured the following.

> If $\delta(x(\pi))=1$, must every run of consecutive positive entries of $x(\pi)$ have length at most two? [Bebeacua, Mansour, Postnikov and Severini (2005), end of §3, p. 5](https://arxiv.org/pdf/math/0506334v1#page=5) [2] (paraphrased).

A public note in the Linked-Liszt repository [1] (2 December 2026) gives the counterexample $649281753$, the infinite family below, and a sum-of-squares uniqueness proof that also applies to real doubly stochastic matrices (nonnegative matrices with unit row and column sums). Garcia-Milà [5, pp. 1--2] (13 December 2026) proves that the largest possible run at order $n\ge1$ is $\lfloor(n+3)/4\rfloor$, using the same family. Our original note of 24 December 2026 gave this family with a different, alternating forced-entry argument. We include that proof of the lower bound.

**Theorem 1.**

For each integer $k\ge1$, there is exactly one permutation of order $4k+1$ whose histogram has value $2$ at each sum in

$$
[2k+2,3k+1]\quad\text{and}\quad[5k+2,6k+1],
$$

value $1$ at $6k+2$, and zero elsewhere. Here both intervals contain integers. Its high band, together with the following singleton, forms a run of $k+1$ consecutive positive X-ray entries.

*Proof.* Put $n=4k+1$. The permutation is the involution given by the transpositions

$$
(k+1+2j,n-j),\qquad (k+2+2j,k-j),\qquad 0\le j<k,
$$

and the fixed point $3k+1$. The transpositions are disjoint and exhaust all remaining indices: the inner endpoints alternate in $[k+1,3k]$, and the outer endpoints fill $[1,k]$ and $[3k+2,n]$. Their sums are $5k+2+j$ and $2k+2+j$, respectively. The fixed point has sum $6k+2$, proving existence with the specified histogram.

For uniqueness let $P$ be any permutation matrix with that histogram; no symmetry is assumed. Call the two intervals in the statement the low and high bands. Each of the first $k$ rows and first $k$ columns must use a low sum, since the largest sum there is $k+n=5k+1$. No entry can belong to both one of these rows and one of these columns, because its sum would be at most $2k$. These $2k$ distinct entries exhaust the low band, which has total multiplicity $2k$. Hence a row with index greater than $k$ can realize a low sum only in a column with index at most $k$, and conversely.

At stage $j$, for $0\le j<k$, assume all earlier pairs of transpositions have been forced. Their rows and columns have the same indices: the removed set consists of the last $j$ indices in $[1,k]$, the last $j$ indices in $[1,n]$, and the first $2j$ indices in $[k+1,3k]$. Thus the remaining indices in both directions are exactly

$$
[1,k-j]\ \cup\ [k+1+2j,n-j].
$$

The least remaining low and high sums are $2k+2+j$ and $5k+2+j$; the two copies of each earlier sum have been used.

Set $a=k+1+2j$. In row $a$, the greatest permitted low column $k-j$ gives the sum $2k+1+j$, too small. The greatest available column $n-j$ gives $5k+2+j$, exactly the least remaining high sum. The singleton sum $6k+2$ is larger. Thus the entry $(a,n-j)$ is forced. Exchanging the roles of row and column gives the forced entry $(n-j,a)$: the same inequalities apply because the remaining sets and exhausted sums are the same in both directions. The two entries use distinct rows and columns and exhaust both copies of this high sum.

Now consider row $a+1$. The greatest remaining column $n-j-1$ gives only $5k+2+j$, which is already exhausted. All remaining high sums, including the singleton if this is the last stage, are strictly larger. The greatest permitted low column $k-j$ gives precisely $2k+2+j$, so the entry $(a+1,k-j)$ is forced, and by the corresponding column argument so is $(k-j,a+1)$. These exhaust both copies of the current low sum. This proves the induction without assuming the competing permutation is an involution.

At the end, the only index remaining in either direction is $3k+1$, which must be fixed. The reconstruction has therefore been uniquely determined. □

At $k=2$ this gives the permutation $649281753$ and its X-ray

$$
\mathtt{00002200002210000}.
$$

The three positive entries at positions $11,12,13$ refute the original conjecture. The positive run persists when we pad with new largest fixed points. Indeed, the new highest antidiagonal has only the cell in the last row and column, so any reconstruction of the padded X-ray must use that cell. Removing it recovers the original reconstruction uniquely. The original sums have not changed. Iterating this operation proves that at every order $n\ge5$ there is some uniquely reconstructible X-ray with a positive run of length at least $\lfloor(n-1)/4\rfloor+1=\lfloor(n+3)/4\rfloor$. This is the same padding argument used in [1]. It recovers the attainment part of Garcia-Milà's sharp bound [5], not his upper bound.

## Related work and scope

In the earlier repository proof [1], the same low-band counting step is followed by saturation of the middle columns and a sum-of-squares identity, proving doubly stochastic uniqueness. Garcia-Milà [5] gives an order-nine row-plus-column cost certificate, the same general family with a sum-of-squares proof, and a sharp upper bound by a label-changing argument. Our alternative step is the alternating induction above: after low-band exhaustion, the next pair of high entries and the next pair of low entries are forced in turn. We only require permutation-matrix competitors.

The conjecture is about degeneracy one, not the binary X-ray and tournament conjectures investigated further by Brualdi and Fritscher [3] and Davis and Schroeder [4]. Rubey [6, Theorem 1] characterizes uniquely reconstructible alternating sign matrices, a different competitor class. OEIS sequence [A289971](https://oeis.org/A289971) tabulates the numbers of permutations determined by their X-rays, but the number of uniquely reconstructible permutations alone does not specify their maximum run lengths.

## Verification

The independently replayed [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/a87fba974d06c76d412ff29a7272c62524d796c0/results/combinatorics-and-graph-theory/bebeacua-unique-xray-long-runs/lean) verifies this forced-entry proof for arbitrary competing permutations, the general histogram, the unique reconstruction and positive run, the exact order-nine example, and the padding lower bound for all $n\ge5$. No additional theorem hypotheses are required. The Linked-Liszt repository contains an earlier [finite Lean certificate](https://github.com/Linked-Liszt/formal-math-exploration/blob/9f46973888ac95f9ff64819d6df45542e64d68be/results/permutation-xray-adjacent/Check.lean) for the order-nine counterexample. Garcia-Milà's [13 December Lean proof](https://github.com/Frontierz-AI/eureka-notes/blob/cd52235a70c9f3475717a56740dafb2ec684fa06/missions/permutation-x-rays/lean/Xray.lean#L1525) states the sharp result for all positive orders. We inspected both sources but did not independently replay them. Our verification concerns the alternative proof, not a first formalization.

## AI Usage

OpenAI Dot developed the forced-entry argument, checked the original question and the previously published proof, and prepared the note and its proof-assistant formalization.

## AI Reviewers

Separate OpenAI Dot researchers checked the low-band depletion, every induction stage and the padding argument. An independent formalization reviewer replayed the seven exact Lean modules and confirmed the statement correspondence and unconditional proof.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/combinatorics-and-graph-theory/bebeacua-unique-xray-long-runs/note.pdf) omitted the 2 December repository result and the stronger 13 December result of Garcia-Milà. We now credit both, including their earlier Lean work, and present our argument as an alternative proof. The verified mathematics is unchanged.

## References

[1] [Unique permutation X-rays with arbitrarily long runs](https://github.com/Linked-Liszt/formal-math-exploration/blob/9f46973888ac95f9ff64819d6df45542e64d68be/results/permutation-xray-adjacent/PROOF.md). Linked-Liszt/formal-math-exploration, repository note, 2026.

[2] Cecilia Bebeacua, Toufik Mansour, Alex Postnikov, and Simone Severini. On the X-rays of permutations. *Electronic Notes in Discrete Mathematics*, 20:193–203, 2005.  
[doi:10.1016/j.endm.2005.05.063](https://doi.org/10.1016/j.endm.2005.05.063) · [arXiv:math/0506334v1](https://arxiv.org/abs/math/0506334v1)

[3] Richard A. Brualdi and Eliseu Fritscher. Hankel and Toeplitz X-rays of permutations. *Linear Algebra and its Applications*, 449:350–380, 2014.  
[doi:10.1016/j.laa.2014.02.037](https://doi.org/10.1016/j.laa.2014.02.037)

[4] Matthew Davis and Michael W. Schroeder. Relating tournaments and permutations with xrays, 2026.  
[arXiv:2606.21532v1](https://arxiv.org/abs/2606.21532v1)

[5] Pau Garcia-Milà. [Positive runs in permutation X-rays](https://github.com/Frontierz-AI/eureka-notes/blob/cd52235a70c9f3475717a56740dafb2ec684fa06/papers/permutation-x-rays/Permutation-X-rays.pdf). Eureka Notes, working note, 2026.

[6] Martin Rubey. [Alternating Sign Matrices through X-Rays](https://cs.uwaterloo.ca/journals/JIS/VOL24/Rubey/rubey5.pdf). *Journal of Integer Sequences*, 24:21.6.5, 2021.
