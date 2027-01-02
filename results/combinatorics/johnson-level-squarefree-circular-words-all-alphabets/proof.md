Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 2084

# Level square-free circular words on every alphabet (2020)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First version dated 28 December 2026; revised 2 January 2027.

## Abstract

We prove Johnson’s Conjecture 5.0.2 (2020): on every finite alphabet of size $k\ge3$, a level square-free circular word exists at each length $n>18$. The proof also includes $n=18$. A gap-insertion lemma preserves every old letter count and realizes prescribed counts of new letters while excluding squares across the cyclic seam. The construction uses the known level ternary existence theorem of Currie and Johnson and one explicit four-letter core.

Johnson's 2020 thesis [3], [Conjecture 5.0.2, p. 43](https://dspace.library.uvic.ca/server/api/core/bitstreams/9ba85973-ad0c-494f-babe-987c31816795/content#page=51), asks whether every finite alphabet of size $k\ge3$ admits a level square-free circular word of every length $n>18$. We include the endpoint $n=18$ as well. The separately printed Question 5.0.2 concerns extremal letter frequencies, not this conjecture.

Recall that a word $w$ is level if its letter counts differ pairwise by at most one, including counts of zero for absent letters. Its circular word $[w]$ consists of all linear words obtained by cutting $w=ab$ and rejoining $ba$. A circular factor is an ordinary contiguous factor of one such rotation, hence has length at most $|w|$. Square-freeness means that none is $uu$ with $u$ nonempty. We start with a short square-free circular core and allocate the remaining required multiplicities in its gaps. The old letters detect any square crossing those gaps.

**Theorem.** For every finite alphabet $\Sigma$ of cardinality $k\ge3$ and every integer $n\ge18$, there exists a word of length $n$ on $\Sigma$ whose circular word is square-free and level. In particular the multiplicities are $\lfloor n/k\rfloor$ and $\lceil n/k\rceil$, with absent symbols counted when $n<k$.

**Proof.**

### Gap insertion

Let $[v]$ be a nonempty square-free circular word of length $m$ over alphabet $B$. Let $D$ be disjoint, with prescribed counts $0\le c_d\le m$ for each $d\in D$.

There are exactly $m$ gaps, one after each old letter, including the closing gap. Number them $0,\ldots,m-1$. Insert the letter $d$ once into each of the first $c_d$ gaps, using any fixed order for the letters within each gap. Erasing all new letters yields $v$; the old counts are unchanged, and each new letter has the required count. Every gap contains distinct letters.

Suppose the new circular word contains a square $uu$. In some linearization, write it as a contiguous factor, and erase all new letters from that complete linearization. This leaves a rotation of $v$, because erasing letters from the two parts of a cut commutes with rejoining them in reversed order. If $u$ contains an old letter, its projection is a nonempty word; the projection of $uu$ is therefore a nonempty square factor of that rotation of $v$, a contradiction. This projected factor is within one rotation and has length at most $m$. If $u$ consists only of new letters, its square lies entirely in one gap, since an old letter separates every two gaps. Such a factor has no repeated letter. This also covers a square crossing the displayed cyclic seam: concatenate the constructed word with a second copy, so that every rotated factor lies in the resulting doubled word. The closing gap of the first copy is followed by the first original letter of the second, and every new-only factor in this doubled word is contained in a single gap. Thus the supposed nonempty square is impossible in both cases.

Consequently any simultaneous prescribed counts at most $m$ can be realized without changing the square-free circular core. This argument uses a feature specific to squares: a repeated word with a surviving old letter projects to another nonempty repeated word. It does not claim that arbitrary patterns remain avoidable when their variable images may disappear.

### Choosing the core

We use Currie and Johnson [1], Main Theorem, p. 2 and §8 p. 22 of [arXiv:2005.06235v4](https://arxiv.org/pdf/2005.06235v4#page=2). It guarantees a level ternary circular square-free word at every positive integer length except $5,7,9,10,14,17$. We will need only that existence assertion.

One additional core of length 12 on four letters is
$$
[0123\;0231\;0312].
$$
Each letter appears three times. Any square with no zero must lie within one of $123,231,312$, whose letters are distinct. If a square contains a zero, its second half contains a zero at the same offset as in the first. The zeros are four positions apart around the circle, so the positive half-length must be a multiple of four; as the whole square has length at most twelve, the half-length must be four. Every nonzero position of a block changes when shifted forward four places, including the last-to-first block transition. Any four consecutive positions have a nonzero position, so a four-letter factor cannot equal its shift by four places. This excludes every square and verifies the core.

Let $k\ge3$, $n\ge18$. Write $n=kq+r$, $0\le r<k$. We must arrange counts $q$ and $q+1$, exactly $r$ letters having the higher multiplicity. If $q=0$, take $n$ distinct letters, with the unused letters appearing zero times. If $k=3$, apply Currie–Johnson directly. Hence suppose $q\ge1$, $k\ge4$.

A ternary core of length $m=3q+s$, where $0\le s\le3$, has counts in $\{q,q+1\}$, exactly $s$ of them equal to $q+1$. Indeed if one count were below $q$, all counts would be at most $q$ and at least one strictly smaller, giving total below $3q$. If one count exceeded $q+1$, all would be at least $q+1$ and one strictly larger, giving total above $3q+3$. The total then determines the number of larger counts. We need
$$
0\le s\le3,\qquad s\le r,\qquad r-s\le k-3.
$$
These inequalities allow us to assign $q+1$ to $r-s$ remaining letters and $q$ to the others; there is no need to specify which letters of the core have the larger count. The total is
$$
(3q+s)+(k-3)q+(r-s)=kq+r.
$$
Moreover every assigned new count is at most $q+1\le3q\le m$, as the insertion lemma requires. Thus it suffices to find one allowed $s$ for which $m$ is not exceptional.

The selection is as follows. If $q=3$ and $r\le k-4$, use the four-letter core instead: it has counts 3, and among the remaining $k-4$ letters put four copies of $r$ of them and three copies of the others. The target length is $12+3(k-4)+r=3k+r$; counts at most four fit in twelve gaps. For $q=3$, $n\ge18$ implies $k\ge5$. In all other cases use a ternary core:

- If $q\ne3$ and $r\le k-3$, take $s=0$. Here $3q$ is admissible (3,6,12,15 or at least 18).
- Otherwise, if $q=2$ or $q=3$, take $s=2$, giving respectively 8 or 11. In the first case $r\ge k-2\ge2$, and in the second $r\ge k-3\ge2$. Since $r<k$, also $r-2\le k-3$.
- Otherwise $q\notin\{2,3\}$. If $r\le k-2$, take $s=1$; the preceding exclusions force $r=k-2$. The possible lengths $3q+1$ here are 4,13,16 or at least 19.
- In the remaining case take $s=3$, since $r=k-1\ge3$. The lengths $3q+3$ are 6,15,18 or at least 21.

These choices exhaust the remainder range. Every chosen ternary length is positive and avoids the six exceptions, so its existence follows from the cited theorem, and the gap construction completes the required counts. The resulting circular word has length exactly $n$, lies on an alphabet of size $k$, and is both level and square-free. Relabeling the disjoint core and added alphabets by the given $k$ symbols preserves the conclusion. This proves Johnson's conjecture, including the stronger endpoint $n=18$. □

## Related work and scope

Related alphabet-enlargement constructions appear in Johnson [3], Lemma 4.3.2, proof p. 38, and in Currie and Johnson [2], §3 p. 6 of the preprint, immediately after Theorem 4. Theorem 4 restates level ternary existence. They replace selected occurrences of an old letter by a fourth letter, retaining the length and changing old counts before applying a Fraenkel–Simpson morphism. Our gap construction instead preserves every old count and inserts prescribed counts of several new letters, increasing length. We make no firstness claim for alphabet enlargement itself. The adjacent Conjecture 5.0.3 on arbitrary patterns and the frequency questions in the thesis are not addressed.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/3fe0eba9953adb5c1bfcb2df5a2115bf75e0c0d2/results/combinatorics/johnson-level-squarefree-circular-words-all-alphabets/lean) uses actual finite lists, all rotations and repeated nonempty factors, and counts of all alphabet symbols. It verifies gap insertion, exact multiplicities, the cyclic-seam safety, the four-letter core (a finite kernel decision covering all twelve rotations), all arithmetic choices, and transport to any finite alphabet. The only explicit external theorem is Currie and Johnson’s level ternary existence theorem [1] (grade B); its exact statement is assumed, not its proof formalized. All ten accepted modules were independently replayed. All 59 audited declarations use only standard Lean axioms or none.

## AI Usage

OpenAI Dot developed the gap construction and arithmetic reduction, revised the proof and formalized the results.

## AI Reviewers

A separate OpenAI Dot review checked the proof, the source, the prior theorem and alphabet-enlargement method, and independently replayed all ten modules.

## Revision history

The proof retains gap insertion and the four-letter core, explicitly handles the cyclic seam, and groups the arithmetic selection by quotient and remainder. Source terminology, spelling and theorem locators are corrected. The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/combinatorics/johnson-level-squarefree-circular-words-all-alphabets/note.pdf) remains available.

## References
[1] James D. Currie and Jesse T. Johnson. There are level ternary circular square-free words of length $n$ for $n\ne5,7,9,10,14,17$. Preprint, 2020.
[arXiv:2005.06235v4](https://arxiv.org/abs/2005.06235v4)

[2] James D. Currie and Jesse T. Johnson. Characterization of the lengths of binary circular words containing no squares other than 00, 11, and 0101. *Theoretical Computer Science*, 850:30–39, 2021.
[doi:10.1016/j.tcs.2020.10.029](https://doi.org/10.1016/j.tcs.2020.10.029)  [arXiv:2005.09742v1](https://arxiv.org/abs/2005.09742v1)

[3] Jesse T. Johnson. [New and Existing Results on Circular Words](https://dspace.library.uvic.ca/server/api/core/bitstreams/9ba85973-ad0c-494f-babe-987c31816795/content). MSc thesis, University of Victoria, 2020.
