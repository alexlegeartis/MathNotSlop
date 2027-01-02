Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 1988

# Three-term asymptotics for nonsimple blockwise simple permutations (2023)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First published 27 December 2026; revised 2 January 2027.

## Abstract

We prove a three-term expansion for the proportion of blockwise simple permutations that are not simple: $e^{-2}(2n^{-2}+6n^{-3}+34n^{-4})+O(n^{-5})$. The zero-limit assertion in Conjecture 7.1 of Bagno, Eisenberg, Reches and Sigron (2023) already follows from the earlier interval estimates of Albert, Atkinson and Klazar (2003) or Bouvel, Chauve, Mishna and Rossin (2009, 2011). We distinguish the third-order refinement from this prior implication and from a subsequent two-term proof.

Let $W_n$ and $\mathrm{Simp}_n$ denote the blockwise simple and simple permutations of length $n$, respectively, and put $R_n=|W_n\setminus\mathrm{Simp}_n|/n!$. In Conjecture 7.1 of their [2023 preprint, Section 7, p. 16](https://arxiv.org/pdf/2303.13115v1#page=16), Bagno, Eisenberg, Reches and Sigron [2] ask whether $R_n$ tends to zero. The earlier interval bounds already imply the limit, as shown below. The precise expansion, not a new resolution of the original question, is our claim.

**Theorem 1.** For the blockwise simple class of [2],

$$
R_n=e^{-2}\left(\frac{2}{n^2}+\frac{6}{n^3}+\frac{34}{n^4}\right)+O(n^{-5}).
$$

In particular $R_n\to0$.

**Proof.**

### Ordered root blocks

An interval of a permutation is a consecutive set of positions whose values are consecutive. A permutation of length $n$ is simple if it has no interval of size $2$ through $n-1$, and blockwise simple if none of its intervals, including the whole permutation, splits into two nonempty consecutive pieces with all values of the first smaller than, or all larger than, the values of the second. Bagno et al. [2, Definition 1.1 and Theorem 3.2, pp. 1, 4] identify this with recursive inflations of simple permutations of arity at least four, starting from the singleton. Their Theorem 2.9 (p. 4) makes the simple outer permutation and its ordered children unique. In an inflation a child occupies consecutive positions and consecutive values, and the relative ordering of the value intervals is given by the simple outer permutation. We use these established facts and Remark 3.7 (p. 6), which excludes internal child sizes two and three. The introductory table (p. 2) lists two blockwise simple permutations of length two, in conflict with the stated recursive and no-split definitions. We use those definitions, not the table entry; our argument for $n\ge4$ is unaffected. In particular, the value offsets are ordered by the rank in the outer permutation, as in their Example 2.8.

Thus for $n\ge4$, a permutation in $W_n$ has a unique simple root with arity $k\ge4$, and ordered positive sizes $l_1,\ldots,l_k$ summing to $n$, each equal to one or at least four. For this range, every simple permutation belongs to $W_n$, as the inflation by all singleton children. Conversely, an inflation with all singleton children is simple. If a root child has size at least four it is a proper interval, since at least three other children have positive size. Every nonsimple member of $W_n$ therefore has a root child of size in $[4,n-3]$. This observation gives two prior implications. Choose an inclusion-minimal nonsingleton interval inside a nonsingleton root child: it too is a proper interval of the original permutation, has length at least four (lengths two and three are impossible), and has length at most $n-3$. Albert, Atkinson and Klazar [1, Lemma 7, p. 12], with $c=2$, bounds the sum of probabilities of minimal blocks of lengths $4$ through $n-2$ by $O(n^{-2})$. Alternatively, the same conclusion follows without passing to a minimal interval from the interval estimate of Bouvel, Chauve, Mishna and Rossin [3, Lemma 11, 2012 journal-version preprint, p. 7], already in their [2009 preprint, Lemma 1, p. 5](https://arxiv.org/pdf/0901.2847v1#page=5). The later paper explicitly credits the earlier AAK calculation. Both already imply $R_n=O(n^{-2})$; neither purports to state the 2023 conjecture.

Put $s_n=|\mathrm{Simp}_n|$, $w_n=|W_n|$. A nonsimple member requires $n\ge7$, hence $w_i=s_i$ for $i=4,5,6$. The simple counts from Albert, Atkinson and Klazar [1, p. 2] are $s_4=2,s_5=6,s_6=46$.

### Six retained configurations

For all sufficiently large $n$, retain the following six root types: exactly one nonsingleton child of size 4, 5 or 6; exactly two nonsingleton children both of size 4; or exactly one nonsingleton child of size $n-3$ or $n-4$. All others are singleton. Their respective arities are $n-3,n-4,n-5,n-6,4,5$, which are distinct for $n\ge20$.

For a root of arity $k$, with $d$ marked slots having the common length $j$ and singleton children elsewhere, there are exactly

$$
\binom{k}{d}s_k w_j^d
$$

inflations, provided $k+d(j-1)=n$. Choose the set of slots, the simple root, and independent blockwise simple children in the marked slots. Existence and uniqueness of the inflation make this a bijective count, without any restriction on deeper internal intervals.

The six types are therefore disjoint and their total size is

$$
\begin{split}
 T_n={}&2(n-3)s_{n-3}+6(n-4)s_{n-4}+46(n-5)s_{n-5}\\
 &+4\binom{n-6}{2}s_{n-6}+8w_{n-3}+30w_{n-4}.
\end{split}
$$

Every such inflation is nonsimple. We next show

$$
0\le w_n-s_n-T_n=O(n!\,n^{-5}).
$$

### Bounding the discarded root types

For a fixed collection of $d$ pairwise disjoint position intervals, of lengths $l_1,\ldots,l_d$, prescribe the corresponding value intervals. The number of permutations mapping each prescribed position set onto its prescribed value set is at most

$$
\left(\prod_i l_i!\right)(n-\textstyle\sum_i l_i)!.
$$

Indeed, if there are any such permutations, restriction to each position interval gives a bijection onto the corresponding value interval, and restriction to the complement gives a bijection of the complements. These restrictions determine the permutation. When the specified value intervals overlap there are none. Each length has $n-l_i+1$ possible starts in either positions or values. Summing over starts (an upper bound even if witnesses are nonunique), the fraction of permutations admitting these disjoint intervals is thus at most

$$
\prod_i(n-l_i+1)^2\ \frac{(\prod_i l_i!)(n-\sum_i l_i)!}{n!}.
$$

In particular the fraction with an interval of size $j$ is at most $(n-j+1)^2/\binom nj$.

The probability of some interval with $7\le j\le n-5$ is $O(n^{-5})$. Split the sum of these last bounds into $j=7$, the middle $8\le j\le n-8$, and the three values $n-7,n-6,n-5$. The first has numerator at most $n^2$ and denominator of order $n^7$. The middle has at most $n$ terms, each numerator at most $n^2$ and denominator at least $\binom n8$ by symmetry and unimodality. The last three have bounded numerators and denominators at least $\binom n5$.

If a root contains a child of size $n-3$ or $n-4$, all other children must be singleton: there are at least three other children, while a second nonsingleton would require at least six more positions in total. These cases are retained. For a root with none of the middle or giant sizes, every nonsingleton child has size 4, 5 or 6. If it has just one nonsingleton, or two both of size 4, it is retained. Otherwise either it has two disjoint children of lengths in $\{4,5,6\}$ with sum at least nine, or three disjoint children each of size four. This is exhaustive: for two or more children, a length at least five gives the first alternative; if all lengths are four, there must be at least three.

For any of the finitely many ordered pairs with total length $r\ge9$, the prescribed-interval estimate bounds their proportion by $O(n^4 n^{-r})=O(n^{-5})$. For three length-four intervals it gives $O(n^6 n^{-12})=O(n^{-6})$. Here all lengths are bounded, so the factorial ratio $(n-r)!/n!\le(2/n)^r$ for $r\le12$, $n\ge24$. Root children give the required disjoint actual position intervals. The union of the middle, pair and triple witness events bounds every discarded permutation, establishing the error above. No asymptotic assumption about $W_n$ is used.

### Evaluation of the six terms

Write $S_m=s_m/m!$, $W_m'=w_m/m!$, and $c=e^{-2}$. Dividing $T_n$ by $n!$, elementary factorial cancellation expresses it as

$$
a_1(t)S_{n-3}+a_2(t)S_{n-4}+a_3(t)S_{n-5}+a_4(t)S_{n-6}
   +a_5(t)W'_{n-3}+a_6(t)W'_{n-4},\qquad t=1/n,
$$

where

$$
\begin{array}{ll}
a_1=2t^2(1-3t)/D_2,&a_2=6t^3(1-4t)/D_3,\\
a_3=46t^4(1-5t)/D_4,&a_4=2t^4(1-6t)(1-7t)/D_5,\\
a_5=8t^3/D_2,&a_6=30t^4/D_3,
\end{array}
\quad D_j=\prod_{i=1}^{j}(1-it).
$$

Since both counts are at most $m!$, these terms have sum $O(n^{-2})$, and the controlled error establishes $R_m=O(m^{-2})$ independently of simple-permutation asymptotics.

Albert, Atkinson and Klazar [1, Theorem 5, p. 9] give

$$
S_m=c\left(1-\frac4m+\frac2{m(m-1)}\right)+O(m^{-3}).
$$

As $W'_m-S_m=R_m$, we have $W'_m=c(1-4/m+O(m^{-2}))$. Setting $t=1/n$ in the four fixed shifts of the simple ratio and the two shifts of the blockwise ratio gives

$$
\begin{array}{ll}
 S_{n-3}=c(1-4t-10t^2)+O(t^3),&
 S_{n-4}=c(1-4t)+O(t^2),\\
 S_{n-5}=c+O(t),&S_{n-6}=c+O(t),\\
 W'_{n-3}=c(1-4t)+O(t^2),&W'_{n-4}=c+O(t).
\end{array}
$$

For example, the shifted rational function in the AAK expansion is

$$
1-\frac{4t}{1-dt}+\frac{2t^2}{(1-dt)(1-(d+1)t)}
$$

at $m=n-d$. Expand the first reciprocal as $1+dt+d^2t^2/(1-dt)$ and the product reciprocal as $1+O(t)$; this gives $1-4t+(2-4d)t^2+O(t^3)$. The denominators are bounded away from zero for $0<t\le1/16$ and $d\le6$, while $m\ge n/2$ controls the shifted errors. These estimates are uniform over the finite set of shifts.

Multiplying by the respective rational coefficients, each term divided by $c$, to error $O(t^5)$, is

$$
2t^2-8t^3-24t^4,\quad
 6t^3-12t^4,\quad
 46t^4,\quad 2t^4,\quad
 8t^3-8t^4,\quad 30t^4.
$$

The two contributions of magnitude $8t^3$ cancel, and the fourth-order coefficient is $-24-12+46+2-8+30=34$. The bound on the discarded fraction gives the asserted expansion. □

## Related work and scope

A subsequent paper by ZMD-Math-Lab and Mingde-Zhang666 [5, Theorem 1 and Section 3], submitted on 28 December 2026 at 09:59 UTC, proves the first two terms $e^{-2}(2/n^2+6/n^3)$ with error $O(n^{-4})$. Its current author note explicitly credits the stronger MathNotSlop three-term result in the [recorded commit of 27 December 2026 (05:59 UTC)](https://github.com/alexlegeartis/MathNotSlop/commit/4e1a4597a886ad677fe361dc64fbee9a24d40483). The earlier recorded date of our text alone does not establish priority. Their remainder does not determine the coefficient $34$ of $e^{-2}n^{-4}$ or the $O(n^{-5})$ error established here.

The original limit follows from earlier work. We make no firstness claim for the limit, the two-term expansion or the present refinement, and do not address the separate gamma-positivity question.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/a01d3ddd3924b2477abf882ec63478bd7c42a340/results/combinatorics-and-graph-theory/bagno-eisenberg-reches-sigron-blockwise-simple-asymptotics/lean) uses actual permutations of $\mathrm{Fin}\,n$, their intervals and direct/skew split predicates, and counts the event of being blockwise simple but not simple. It takes two established results as explicit mathematical inputs (grade B): the unique ordered simple inflation characterization for $n\ge4$ from [2, Definition 1.1, Theorems 2.9 and 3.2, Remark 3.7], including the actual position and value offsets and ordering of the children; and the small simple counts and normalized simple-permutation asymptotic of [1, p. 2 and Theorem 5, p. 9]. Neither premise contains the six root counts, any blockwise-simple asymptotic or the desired limit. The disjoint six-type count, actual permutation restriction counts, interval-event bounds, discarded fraction, factorial ratios, uniform rational estimates and final three-term expansion and limit are proved relative to these inputs. All 16 accepted modules were independently replayed and the 36 audited declarations use standard Lean axioms.

The later two-term paper has a separate reported accepted Lean receipt [4], requested 28 December 2026 at 12:16 UTC, for an unconditional two-term result about actual permutations. We inspected its [archived Lean source](https://files.isitsolved.com/files/8d2e0bcb0038b801507810aac4db9a5c8a1f0e36f816aa524087a05bc7591c41/SevenFull.zip) (including `PermutationComplete.lean`), not independently replaying it. This precedes the present Lean verification, and its scope stops at $O(n^{-4})$. The present formalization uses the stronger classical AAK input for the third coefficient and remainder, so neither the earlier accepted receipt nor the comparison implies formalization priority.

## AI Usage

OpenAI Dot developed the six-type proof, revised the finite counting and uniform remainder estimates, checked the literature and formalized the stated results relative to the two classical inputs.

## AI Reviewers

A separate OpenAI Dot review reconstructed the matched proof, checked the primary question, both inputs and priority evidence, verified the rational coefficient arithmetic, and independently replayed all 16 accepted modules. This is AI review.

## Revision history

The revised proof retains the six root types and third-order coefficient. It supplies explicit restriction counts, discarded-event bounds and uniform rational remainder estimates, and corrects attribution of the already implied bare limit. The subsequent two-term proof and its reported Lean result are credited separately. The optional finite coefficient experiment reported in the earlier version is not used or independently verified for this proof.

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/combinatorics-and-graph-theory/bagno-eisenberg-reches-sigron-blockwise-simple-asymptotics/note.pdf) remains available.

## References

[1] Michael H. Albert, Michael D. Atkinson, and Martin Klazar. The enumeration of simple permutations. *Journal of Integer Sequences*, 6(4):Article 03.4.4, 2003.
[arXiv:math/0304213v1](https://arxiv.org/abs/math/0304213v1)

[2] Eli Bagno, Estrella Eisenberg, Shulamit Reches, and Moriah Sigron. Blockwise simple permutations, 2023.
[arXiv:2303.13115v1](https://arxiv.org/abs/2303.13115v1)

[3] Mathilde Bouvel, Cedric Chauve, Marni Mishna, and Dominique Rossin. Average-case analysis of perfect sorting by reversals. *Discrete Mathematics, Algorithms and Applications*, 3(3):369–392, 2011.
[doi:10.1142/S1793830911001280](https://doi.org/10.1142/S1793830911001280)  [arXiv:1201.0940v1](https://arxiv.org/abs/1201.0940v1)

[4] ZMD-Math-Lab. [Main results of seven ZMD Math Lab papers in Lean](https://isitsolved.com/lean/receipts/2526f85f2f59). Is it solved? Lean receipt 2526f85f2f59, 2026.

[5] ZMD-Math-Lab and Mingde-Zhang666. [Two-term asymptotics for blockwise simple permutations that are not simple](https://isitsolved.com/journal/2612.02001/two-term-asymptotics-for-blockwise-simple-permutations-that). Is it solved? journal, iis:2612.02001, 2026.
