# Hecke insertion preserving all adjacent comparisons (2020)

Alexey Kravatskiy

Research led by OpenAI Dot.

## Question and result

In [Remark 4.37, p. 47 of Hawkes's 2020 preprint](https://arxiv.org/pdf/2010.10493v1#page=47), and explicitly [Open Problem 72, p. 31 of the 2024 journal article](https://emis.de/ft/35491#page=31), the question is whether Hecke insertion can be reformulated as a bijection from Hecke words for a fixed permutation to the usual insertion and standard set-valued recording tableau pairs with both comparison properties:
$$
a_i>a_{i+1}\quad\Longleftrightarrow\quad i+1\text{ is strictly below }i,
$$
$$
a_i<a_{i+1}\quad\Longleftrightarrow\quad i+1\text{ is strictly to the right of }i.
$$

**Theorem.** There is an explicit reversible Type A insertion procedure satisfying both biconditionals. It uses ordinary Hecke insertion and its inverse, compression and expansion of runs, and a recursive alternating-path correction. It is nonlocal; no preservation of insertion prefixes is asserted.

## Definitions and ordinary insertion

Fix $w\in S_N$. Let $X_m(w)$ be the length-$m$ Hecke words for $w$, using the generators $1,\ldots,N-1$ of the $0$-Hecke monoid. Among the defining relations is idempotence $ii=i$.

Let $Y_m(w)$ consist of pairs $(P,Q)$ as in the question. The strictly increasing Young tableau $P$ has a row-reading word for $w$ (read rows bottom to top, and each row left to right). A standard set-valued tableau $Q$ on the same shape contains each label $1,\ldots,m$ once, with a nonempty set of labels in every cell. Every entry of a cell is smaller than every entry of its right and lower neighbors. Rows increase downward and columns to the right.

Ordinary [Hecke insertion of Buch, Kresch, Shimozono, Tamvakis and Yong (2006/2008), Theorem 4](https://arxiv.org/pdf/math/0601514), with Hawkes's convention, is an explicit reversible bijection $H_m:X_m(w)\to Y_m(w)$. It preserves the descent set $D$: for a word, $D=\{i:a_i>a_{i+1}\}$; for a pair, $D$ consists of indices $i$ with $i+1$ strictly below $i$ in $Q$. This is Hawkes's Proposition 7 and Lemma 8. Define the equality set $E=\{i:a_i=a_{i+1}\}$ for words and the set of indices $i$ with labels $i,i+1$ in the same cell for recording pairs.

### Three-comparison lemma

For a standard set-valued tableau, exactly one of the following holds for consecutive labels: they share a cell, the second is strictly below the first, or the second is strictly to the right.

Let their cells be $(r,c)$ and $(s,t)$. If the second cell is distinct and weakly northwest, the increasing cell order forces $i+1<i$, impossible. If it is strictly southeast, the Young diagram contains the intermediate cell $(r,t)$; every entry in this nonempty cell would be strictly between $i$ and $i+1$, also impossible. The remaining possibilities are exactly the three asserted. Thus the original two biconditionals are equivalent to preservation of $D$ and $E$.

## Compression and expansion

Partition a word into maximal consecutive runs of equal letters, of positive lengths $L=(L_1,\ldots,L_k)$. Compress each run to one letter. The compressed word has no adjacent equal letters and is a Hecke word for $w$, by idempotence. Put $b_0=0$, $b_j=L_1+\cdots+L_j$. The original descents are exactly the boundaries $b_j$ whose corresponding index $j$ is a descent in the compressed word.

For a recording pair partition the label sequence $1,\ldots,m$ into maximal consecutive runs in the same cell. Replace each whole run by its index $j$, leaving the insertion tableau $P$ unchanged and retaining lengths $L$. Every cell remains nonempty. The strict comparisons between cells are preserved because the relabeling is increasing between runs and only identifies labels within one cell. The compressed tableau has $k$ labels and no consecutive labels sharing a cell. Its descent positions correspond to the same boundaries $b_j$.

Conversely, for either kind of compressed object with no adjacent equal letters or same-cell consecutive labels, positive lengths $L$ specify a unique expansion: repeat the $j$th letter $L_j$ times, or place the consecutive interval $\{b_{j-1}+1,\ldots,b_j\}$ in the cell occupied by label $j$. The maps are mutually inverse, preserving $w$ and all comparisons at run boundaries; all interior comparisons are equalities.

## Corrected insertion

Call objects *good* if their equality set is empty and *bad* otherwise.

Construct mutually inverse corrected maps $F_m:X_m(w)\to Y_m(w)$ and $G_m=F_m^{-1}$ by induction on $m$, simultaneously for all $w$, preserving $D$ and $E$. Length zero is either empty or the single empty object according as $w\ne1$ or $w=1$; at length one ordinary insertion already suffices.

**Bad objects.** Compress each bad word, retain its run lengths $L$, apply the already constructed corrected insertion $F_k$ at the strictly smaller length $k<m$, and expand its recording tableau according to $L$. The shorter output is good by induction. Call the resulting map $B_m$. Its reverse compresses the recording runs of a bad pair (leaving $P$ unchanged), applies $G_k$, and expands that word. Compression and expansion prove that $B_m$ is an explicit bijection between bad objects, preserving $D$ and $E$.

**Good objects.** Starting with a good word $z$, apply $H_m(z)$. If the pair is good, stop. Otherwise set $z=B_m^{-1}(H_m(z))$ and repeat. The reverse starts with a good pair, applies $H_m^{-1}$, and, if it gives a bad word, applies $B_m$ and repeats. On bad inputs use $B_m$ or its inverse directly.

**Termination.** Fix $m,w,D$. The two fibers are finite: the alphabet is finite and each tableau has at most $m$ cells, with insertion entries in the generator alphabet and recording labels $1,\ldots,m$. Make a bipartite multigraph with one edge for each $H_m$ match and another for each $B_m$ match. The good vertices have degree one and the bad vertices degree two. Both matchings preserve $D$.

The component of a good word is a finite path, with alternating types of edges. Starting from that word, first traverse an $H_m$ edge to a pair; if the pair is bad, continue via its $B_m$ edge, then an $H_m$ edge and so on. Every later visit to a word is via a $B_m$ edge, so is bad. The other endpoint of the path must be a good pair. The displayed algorithm follows this path; the reverse algorithm follows it back. Parallel edges, if present, only give cycles consisting of bad objects. All recursive calls involve strictly shorter lengths, so termination holds for the entire procedure.

Combining the bijection on good objects with $B_m$ on bad objects gives the desired $F_m$ and $G_m$. Both preserve descents; equality sets are empty on good objects and identical by compression and expansion on bad objects. Induction proves the claim at every length. The three-comparison lemma gives exactly the two required biconditionals. $\square$

The procedure does not enumerate either fiber or choose an unspecified matching. It is a nonlocal correction of standard insertion: earlier recording labels or the insertion tableau may change. A strictly increasing (decreasing) contiguous word block corresponds directly to consecutive labels in strictly increasing columns (rows), as required for the motivating mixed-factorization problem. There is no prefix, running-time, shifted-tableau or Type C claim.

## Related work

The original descent-preserving correspondence [Buch et al. (2008)](https://doi.org/10.1007/s00208-007-0155-6) and [Hawkes (2024)](https://doi.org/10.37236/10325), Proposition 7 and Lemma 8, is essential. The alternating subtraction is the classical [Garsia–Milne principle (1981)](https://doi.org/10.1073/pnas.78.4.2026). Related multiword and set-valued-tableau compression is present in [Lam–Pylyavskyy (2007), §3, §5.3](https://arxiv.org/pdf/0705.2189v1), and consecutive repetition reduction appears in [Marberg (2020), proof of Theorem 4.4](https://arxiv.org/pdf/1901.06771v5) and [Marberg (2024), Definition 3.5](https://arxiv.org/pdf/2211.01092v2). The contribution is their specific application to the bad-object matching in ordinary Type A Hecke insertion, not the general principles.

[Hawkes–Scrimshaw (2020), Proposition 3.20](https://arxiv.org/pdf/1907.11415v2) concerns multiset-valued recording objects. The [row analogue of Huang–Shimozono–Yu (2024), Corollaries 5.9–5.10 and Remark 5.11](https://arxiv.org/pdf/2211.02993v2) preserves a strict column comparison but not the full ternary signature. In the decreasing convention, input 1322 (letter-complemented input 3122 in the increasing convention) records cells $(1,1),(2,1),(1,2)$ after its first three insertions, leaving rows $3,2$ and $1$. The last insertion of $2$ bumps the lower ejectable $1$ into the second row; the shape is unchanged and label 4 is recorded at $(2,1)$ by the cases of §4. The equal last two letters receive different cells, so the full comparison property fails.

[Arroyo–Hamaker–Hawkes–Pan (2025), §7.1, p. 28](https://arxiv.org/pdf/2503.16641v1#page=28) reprise the missing Type A same-cell property while asking further Type C questions. This construction addresses the Type A property, not the shifted questions of §7.

## AI Usage

OpenAI Dot led the mathematical research and preparation.

## AI Reviewers

An independent OpenAI Dot reviewer checked the original statements, proof and related literature. No formal verification or exhaustive priority clearance is claimed.
