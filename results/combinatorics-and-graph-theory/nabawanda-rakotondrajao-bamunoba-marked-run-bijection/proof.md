# A marked-run bijection for flattened partitions (2020)

Alexey Kravatskiy

Research led by OpenAI Dot

Research led by OpenAI Dot

## Abstract

We give a direct combinatorial proof of Corollary 11 of Nabawanda, Rakotondrajao and Bamunoba for flattened partitions with a prescribed number of increasing runs. A distinguished first run is removed as an increasing prefix; a distinguished later run corresponds to a nonsingleton block in the authors' known set-partition bijection. The resulting two constructions partition the objects on the right-hand side of the recurrence and are invertible. The recurrence itself is known; the proof answers the authors' request in the intended range $2\le k<n$.

## Original question

The authors explicitly ask for a direct combinatorial proof of their algebraic recurrence in the [July 2020 preprint, Corollary 11, pp. 6–7](https://arxiv.org/pdf/2007.03821v1#page=6) and the [published version, p. 7](https://cs.uwaterloo.ca/journals/JIS/VOL23/Nabawanda/naba5.pdf#page=7).

For $n\ge1$, a flattened partition of $[n]=\{1,\ldots,n\}$ is the distinct permutation resulting from erasing separators of an ordinary set partition displayed with elements of each block increasing and blocks in increasing order of their minima. Equivalently, it is a permutation whose successive maximal increasing consecutive runs have increasing first entries: erasing separators gives this condition, and taking the runs as the blocks gives the converse. In particular every flattened partition starts with 1. Let $\mathcal F_{n,k}$ be the set of these permutations having exactly $k$ runs and $f_{n,k}=|\mathcal F_{n,k}|$.

The authors' Corollary 11 prints, for $1\le k<n$,


$$
k f_{n,k}=\sum_{m=1}^{n-2}\left(\binom n m-1\right) f_{m,k-1};\tag{C}
$$


The text immediately below explains it follows algebraically from Eqs(1),(2) and that a direct combinatorial proof is missing. The identity is false at the printed boundary $k=1$: $f_{n,1}=1$ for $n\ge1$ and $f_{m,0}=0$ for $m\ge1$, so the two sides are 1 and 0, even for $n=2$ when the sum is empty. Theorem 1, which supplies the preceding equation (1), assumes $2\le k<n$. We prove the identity in its intended valid range $n\ge3,\ 2\le k<n$. Equivalently, for the printed range $1\le k<n$ the identity holds after adding $\mathbf1_{\{k=1\}}$ to the right. 

## Direct bijection

Fix $n\ge3,\ 2\le k<n$. Let $L_{n,k}$ consist of a flattened partition of $[n]$ with $k$ runs together with one distinguished run. Let $R_{n,k}$ consist of pairs $(S,\tau)$, where $m=|S|$ ranges from 1 to $n-2$, $S\subset[n]$ has size $m$ but is not the subset of the largest $m$ labels, and $\tau\in\mathcal F_{m,k-1}$. Counting $L_{n,k}$ and $R_{n,k}$ gives respectively the left and right sides of (C). Here we construct an explicit bijection by splitting the marked object in $L_{n,k}$ into the case where the first run is marked and the case where a later run is marked. In $R_{n,k}$ these cases are recognized by whether $1\notin S$ or $1\in S$.

### The case where the first run is marked

Let $S$ be the set of entries in the suffix after the first run, $m=|S|$, and let $\tau$ be the standardization of that suffix (replace the entries of $S$ by $1,\ldots,m$ in order of their values). Since every nonfinal run in a flattened partition has at least two entries (a singleton followed by a descent would have a greater run start than the next one), $1\le m\le n-2$. The smallest label 1 is in the first run, so $1\notin S$. The suffix is a flattened partition after standardization, with exactly $k-1$ runs. Also $S$ cannot be the largest $m$ labels: otherwise the concatenation of the increasing complement $[n]\setminus S$ and that suffix would have an ascent at the purported first descent. Thus the image belongs to $R_{n,k}$.

Conversely, given such a pair with $1\notin S$, place the complement of $S$ in increasing order, then concatenate the permutation on $S$ obtained from $\tau$ by increasing relabeling, and mark the first run. The first entry of the suffix is $\min S$ because $\tau$ is flattened. The last entry of the initial complement is greater than $\min S$, precisely because $S$ is not the largest $m$ labels. This guarantees a genuine intervening descent; the subsequent run starts increase, and all are greater than 1. The constructed word is a flattened partition with exactly $k$ runs, and the two operations are inverse.

### The case where a later run is marked

We use the authors' known correspondence in Section 4, Proposition 16 and Theorem 19 (pp. 11–12 of the published paper). It identifies flattened partitions of $[n]$ with $k$ runs with ordinary set partitions of $[n-1]$ having $k-1$ nonsingleton blocks. Explicitly, arrange each block of the ordinary partition with its minimum last and its other elements increasing; arrange blocks by increasing minimum, erase separators, increase every label by one, and prepend 1. The starts of the noninitial runs are exactly the shifted minima of the nonsingleton blocks, so a marked noninitial run singles out a unique marked nonsingleton block. The inverse marks separators after all right-to-left minima, deletes the initial 1, subtracts one from the other entries, and treats each recovered segment as a block. This is precisely the source bijection; the source's verbal description of the inverse implicitly standardizes the labels after deleting 1.

To see the inverse directly, every run start is a right-to-left minimum: elements later in its run are larger, as are all subsequent run starts and all later entries. The segment ending at each consecutive right-to-left minimum has all earlier entries greater than its last one, with those earlier entries increasing. Otherwise an intervening descent would start a run at another right-to-left minimum before the segment ends, or an earlier smaller entry would give an earlier suffix minimum. Hence this is exactly the rotated-block structure described above.

Apply this bijection to the given flattened partition and mark the nonsingleton block $B$ corresponding to its distinguished noninitial run start. Delete $B$, which has size $r\ge2$, from the set partition of $[n-1]$. Put


$$
m=n-r,\qquad S=\{1\}\cup\{x+1:x\in[n-1]\setminus B\}.
$$


Thus $1\in S$, $|S|=m$ and $1\le m\le n-2$. The remaining ordinary partition, after increasing standardization of its $m-1$ labels, has exactly $k-2$ nonsingleton blocks, so the same known bijection gives $\tau\in\mathcal F_{m,k-1}$. Because $S$ contains 1 and $m<n$, it is not the largest $m$ labels. This defines the required pair in $R_{n,k}$.

Conversely, given any $(S,\tau)\in R_{n,k}$ with $1\in S$, use the inverse source bijection to turn $\tau$ into an ordinary partition $P_0$ of $[m-1]$ with $k-2$ nonsingleton blocks. Relabel its ground set increasingly to $\{s-1:s\in S\setminus\{1\}\}$. Add the complementary block $B=\{x-1:x\in[n]\setminus S\}$ of size $n-m\ge2$, marking that block. The result is a partition of $[n-1]$ with $k-1$ nonsingleton blocks. Apply the forward source bijection and mark the noninitial run beginning at the shifted minimum of $B$. This inverts the construction. We use the convention $[0]=\varnothing$. When $m=1$, $P_0$ is the empty partition and its image is the word 1, so the procedure has no exceptional case.

The two disjoint constructions exhaust $L_{n,k}$ and $R_{n,k}$ and are inverse. This proves (C) in its entire valid range directly, not by substitution or rearrangement of the earlier recurrences. If a number of runs in that range is infeasible, the same bijection implies both sets are empty. 

## Related work

The original paper's Theorem 1 provides the first-run decomposition, and its Proposition 16 and Theorem 19 provide the correspondence with nonsingleton blocks. The new proof combines these ingredients into a single bijection for Corollary 11. Beyene and Mantaci's preprint Theorem 3.1 (published Theorem 25) gives a combinatorial proof of the distinct recurrence in the original paper's Theorem 10. Alexandersson and Nabawanda's Theorem 5 refines the block correspondence, and their generating-function results address a separate question. The nonsingleton-block enumeration is also recorded in OEIS A124324. Nabawanda's doctoral thesis was issued in November 2021 and made available as a repository item in February 2022; its abstract describes related enumeration and combinatorial work but does not identify a proof of Corollary 11, and the repository item provides no downloadable thesis file. We therefore do not assert absolute priority. See [Beyene–Mantaci (2022)](https://cs.uwaterloo.ca/journals/JIS/VOL25/Beyene/beyene10.pdf#page=8), [Alexandersson–Nabawanda (2021)](https://arxiv.org/abs/2104.04220v2), [OEIS A124324](https://oeis.org/A124324), and [Nabawanda's thesis](https://hdl.handle.net/10570/9380).

## AI Usage

OpenAI Dot identified the source question, developed the marked-run construction and prepared this note.

## AI Reviewers

A separate OpenAI Dot mathematical research agent independently checked the original question, the complete bijection including boundary cases, and the scoped priority evidence.
