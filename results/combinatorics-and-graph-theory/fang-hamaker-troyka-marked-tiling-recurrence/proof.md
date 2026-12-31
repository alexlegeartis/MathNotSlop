# A combinatorial proof of the recurrence for 132-avoiding involutions (2020)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 29 December 2026; revised 31 December 2026.

## Abstract

We give the combinatorial proof requested by Fang, Hamaker and Troyka (2020) of the recurrence for involutions avoiding $132$ in their involution containment order. Their structural characterization gives a model of monomers and distinctly labeled dominoes. Two double counts, involving a distinguished monomer and a final domino, yield the recurrence without manipulating generating functions. The numerical identity was already proved by Han in 2019. 

## The historical question

Let $[n]=\{1,\ldots,n\}$, with $[0]=\varnothing$. An involution is a permutation $\tau$ of $[n]$ satisfying $\tau^2=\mathrm{id}$. We use Fang, Hamaker and Troyka's [Definition 1.1](https://doi.org/10.37236/10155) $\mathcal I$-containment, not ordinary permutation-pattern containment. In this order, $\tau$ contains $\rho$ if a sequence of the following operations, possibly empty, reduces $\tau$ to $\rho$:

1.  delete a 2-cycle (both its entries);

2.  delete a fixed point;

3.  delete either entry of a 2-cycle joining adjacent positions, thereby turning its other entry into a fixed point.

After each operation the remaining positions are relabeled in increasing order. Adjacency always refers to the current positions, not their labels before previous deletions. The pattern $132$ is the involution with the first point fixed and the second and third paired.

Let $a_n$ count involutions of $[n]$ avoiding $132$ in this order. This sequence is A122852 [OEIS A122852](https://oeis.org/A122852/internal). Han [(7.7)](https://doi.org/10.1090/tran/8031) proved the recurrence below analytically in 2019. Fang, Hamaker and Troyka wrote in their 2020 preprint:

> *"It is an interesting open problem to give a combinatorial proof of Equation (4.2)."*
>
> [Fang, Hamaker and Troyka, 2020, p. 10; journal version, Equation (3), p. 11](https://arxiv.org/pdf/2009.00079v1#page=10)

The requested result is a proof by counting objects, not a new numerical recurrence.

**Theorem 1**. For all $n\ge3$,

$$
2a_n=3a_{n-1}+(n-1)a_{n-2}-(n-1)a_{n-3},
$$

with $a_0=a_1=1$ and $a_2=2$.

*Proof.* *Structure and encoding.* We first recall, and prove directly, the characterization used in [Proposition 4.2](https://doi.org/10.37236/10155): the smaller entries of the $k$ 2-cycles of a $132$-avoider are precisely the first $k$ positions.

Call an involution good if its smaller endpoints of 2-cycles form an initial segment of its ordered positions. If it is good, deletion of a whole 2-cycle or of a fixed point preserves this initial-segment property. Contracting an adjacent pair also preserves it. If the smaller endpoint is removed, only that endpoint is lost from the initial segment. If the larger endpoint is removed, the smaller endpoint becomes fixed; there was no later smaller endpoint, since nothing lay between the two endpoints and the larger was not in the initial segment. Increasing relabeling does not change any of these order comparisons. The pattern $132$ is not good, so every good involution avoids it.

Conversely, an involution that is not good has positions $x<y$ where $x$ is not a smaller endpoint and $y$ is. If $x$ is fixed, delete all cycles and fixed points except $x,y,\tau(y)$. The standardized result is $132$. If $x$ is the larger endpoint of its cycle, keep only the cycles with endpoints $\tau(x),x$ and $y,\tau(y)$. They are ordered as $\tau(x)<x<y<\tau(y)$, so after deleting the other cycles and fixed points they form $2143$. Contract its first, now adjacent, pair to a fixed point, obtaining $132$. This proves the characterization.

Tile a line of $n$ unit cells by monomers (length one) and dominoes (length two). If there are $k$ dominoes, label them bijectively by $[k]$, leaving all monomers unlabeled. Write $\mathcal T_n$ for these tilings. To encode a $132$-avoiding involution, omit its first $k$ positions (the smaller endpoints) and read the rest in increasing order. Replace a fixed point by a monomer and the larger entry of a 2-cycle by a domino labeled with its partner. Conversely, the number $k$ of dominoes fixes the first $k$ entries as smaller endpoints. Assign each subsequent position to a fixed point or the partner indicated by the next tile. These constructions are inverse. For example, the involution $(1\,5)(2\,3)(4)$ corresponds, from left to right, to a domino labeled $2$, a monomer, and a domino labeled $1$. Thus $|\mathcal T_n|=a_n$. Counting shapes with $k$ dominoes amounts to choosing $k$ domino positions among $n-k$ tiles, and there are $k!$ labelings. This also recovers the known sum

$$
a_n=\sum_{k=0}^{\lfloor n/2\rfloor}\binom{n-k}{k}k!,
$$

which we will not use to derive the recurrence.

*Two double counts.* For $n\ge1$, let $b_n$ count tilings in $\mathcal T_n$ ending in a domino, and for $j\ge0$, let $R_j$ count pairs consisting of a tiling in $\mathcal T_j$ and a distinguished monomer of that tiling. Removing a final monomer gives a bijection from all remaining tilings of length $n$ to $\mathcal T_{n-1}$, so

$$
\tag{1}
 b_n=a_n-a_{n-1}.
$$

Fix $n\ge2$ and a tiling $T\in\mathcal T_{n-2}$ with $k$ dominoes and $r$ monomers. There are $k+1$ ways to append a domino: choose its label $i\in[k+1]$ and increase each old label at least $i$ by one. Give the appended domino either of two colors, yielding $2(k+1)$ choices. Alternatively, mark one of the $r$ existing monomers of $T$. Since $2k+r=n-2$, these two disjoint kinds of choices give $n$ objects for each $T$. In the first class, deleting the final colored domino and decreasing each remaining label greater than $i$ recovers $T$, the appended label and the color. In the second class, forget the mark to recover $T$, retaining the distinguished position for the inverse. Consequently

$$
\tag{2}
 2b_n+R_{n-2}=n a_{n-2}.
$$

Next fix $n\ge3$ and a tiling $T\in\mathcal T_{n-3}$ with $k$ dominoes and $r$ monomers. Insert a distinguished monomer in any of the $k+r+1$ gaps between tiles, including the two ends. Alternatively, append a domino with $k+1$ choices for its label, as before but without a color. These two types give $2k+r+2=n-1$ choices for each $T$. Removing the distinguished monomer recovers its gap in the old tiling; adjacent unlabeled monomers cause no ambiguity since the distinguished position is recorded. Deleting a final domino and standardizing the remaining labels recovers the other type. Hence

$$
\tag{3}
 R_{n-2}+b_{n-1}=(n-1)a_{n-3}.
$$

The counts apply also at $n=3$, when the empty tiling has one gap. Subtracting (3) from (2) eliminates the marked monomers and yields

$$
2b_n-b_{n-1}=n a_{n-2}-(n-1)a_{n-3}.
$$

Substituting (1) at $n$ and $n-1$ gives the requested recurrence. There is one empty tiling, one tiling of length one, and two tilings of length two, giving the initial values. □

## Relation to earlier work

The explicit sum was recorded by Paul Barry in 2009, and the three-term recurrence was conjectured by R. J. Mathar in 2012 [OEIS A122852](https://oeis.org/A122852/internal). Han [Theorem 7.1, Eq. (7.7)](https://doi.org/10.1090/tran/8031) proved the recurrence by ordinary generating functions and the sum using Zeilberger's algorithm. Pan and Zeng [Theorem 6 and Remark 5](https://doi.org/10.1016/j.jcta.2021.105445) gave a combinatorial proof of the sum via André paths and distinguished it from Han's proof of the recurrence. Fang, Hamaker and Troyka [Proposition 4.2](https://doi.org/10.37236/10155) proved the structural characterization and explicitly requested a combinatorial recurrence proof in both their preprint and journal version. The known numerical relation also follows by subtracting successive instances of the shorter recurrence $2a_n=a_{n-1}+n a_{n-2}+1$ ($n>1$), entered in the OEIS by Seiichi Manyama in November 2022 [OEIS A122852](https://oeis.org/A122852/internal). That entry states the formula, not a combinatorial proof. Here the two distinguished-object bijections give the requested combinatorial argument directly. Neither the characterization nor the numerical identities are claimed as new.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/091c20fa2b84a4c8d4468b954843b3693c21cb5e/results/combinatorics-and-graph-theory/fang-hamaker-troyka-marked-tiling-recurrence/lean) verifies the exact involution containment order, including both endpoint contractions and standardization, the structural characterization, the explicit tiling bijection and sum, both finite disjoint-union bijections with actual marks, gaps, labels and two colors, and the recurrence and its initial values. It requires no additional mathematical assumptions. The entire requested combinatorial proof is formalized, rather than only the numerical identity.

## AI Usage

OpenAI Dot identified the source question, developed the marked-tiling argument, prepared the exposition and formalized the proof.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof and all twelve formal modules; an independent replay checked the complete formal development. No human expert review is claimed.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/combinatorics-and-graph-theory/fang-hamaker-troyka-marked-tiling-recurrence/note.pdf) used the same two marked-tiling counts with the known structural characterization. This revision makes the characterization and inverse constructions explicit to match the Lean proof and expands the historical attribution. The mathematical conclusions are unchanged.

## References

- Paul Barry. [Sequence A122852: Row sums of number triangle A122851](https://oeis.org/A122852/internal). *The On-Line Encyclopedia of Integer Sequences*, 2006.
- Jonathan J. Fang, Zachary Hamaker and Justin M. Troyka. On pattern avoidance in matchings and involutions. *Electronic Journal of Combinatorics* 29(1):P1.39, 2022. [DOI](https://doi.org/10.37236/10155), [arXiv:2009.00079v1](https://arxiv.org/abs/2009.00079v1).
- Guo-Niu Han. Hankel continued fractions and Hankel determinants of the Euler numbers. *Transactions of the American Mathematical Society* 373(6):4255–4283, 2020. [DOI](https://doi.org/10.1090/tran/8031), [arXiv:1906.00103v2](https://arxiv.org/abs/1906.00103v2).
- Qiong Qiong Pan and Jiang Zeng. Brändén's $(p,q)$-Eulerian polynomials, André permutations and continued fractions. *Journal of Combinatorial Theory, Series A* 181:105445, 2021. [DOI](https://doi.org/10.1016/j.jcta.2021.105445), [arXiv:1910.01747v3](https://arxiv.org/abs/1910.01747v3).
