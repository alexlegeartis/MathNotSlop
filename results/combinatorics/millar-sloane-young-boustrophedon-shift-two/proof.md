# A permutation interpretation of the shift-two boustrophedon eigen-sequence (1996)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## The question

In Example 4 of [Millar, Sloane and Young (1996), p. 52](https://www.cs.ucr.edu/~neal/publication/Millar96New.pdf#page=9), the lexicographically earliest nonnegative integer sequence beginning with 1 and shifted two places to the left by the boustrophedon transform is
$$
1,0,1,1,2,6,17,62,259,1230,\ldots
$$
([OEIS A000661](https://oeis.org/A000661)).

> We do not know of any combinatorial interpretation for these numbers.

[Sloane (1999), PDF p. 22](https://arxiv.org/pdf/math/0207175v1#page=22) repeated the question. The exponential generating function of the transform is already known, and the two-group interpretation of the transform was given in §3, p. 51 of the 1996 paper.

## The family of permutations

A right-to-left maximum of a permutation $w_1\cdots w_n$ of $\{1,\ldots,n\}$ is a letter larger than every letter strictly to its right. Let $r_1<\cdots<r_t$ be the positions of these maxima. Include the empty permutation and every nonempty permutation satisfying the following conditions:

1. $r_1=1$ and $t$ is even.
2. $r_{2i+1}=r_{2i}+1$ whenever $2i<t$.
3. For each pair $(r_{2i-1},r_{2i})$, the intervening word $w_{r_{2i-1}+1}\cdots w_{r_{2i}-1}$ is alternating down-up (its first comparison is a descent when the word has at least two letters). Empty and one-letter intervening words are allowed.

For example, the only member on two letters is $21$. The conditions use only the ordinary permutation, with no auxiliary data.

**Theorem.** The number $c_n$ of members on $n$ letters equals A000661$(n)$.

**Proof.** The empty permutation gives $c_0=1$, and $c_1=0$ because the one-letter word has one right-to-left maximum.

In a member on $n+2$ letters, the first letter is $n+2$. The letter $n+1$ is the second right-to-left maximum because all letters between it and the first letter are smaller than it. Thus the word uniquely decomposes as
$$
(n+2)\,u\,(n+1)\,v.
$$
The intervening word $u$ alternates down-up by condition 3. If the suffix $v$ is nonempty then its first letter is the next right-to-left maximum by condition 2. All its right-to-left maxima are exactly the remaining maxima of the full word. Consequently $v$, after order-preserving relabelling, is another member of the family.

Conversely, partition the remaining $n$ labels into the labels of $u$ and $v$. Choose any down-up alternating permutation $u$ on its labels and any member $v$ on its labels. Concatenation as above gives the required permutation: no letter of $u$ is a right-to-left maximum because $n+1$ lies to its right, and all remaining maxima belong to $v$. The pairing and adjacency conditions hold. These constructions are inverse.

Write $E_j$ for the number of down-up alternating permutations of $j$ letters, with $E_0=1$. The decomposition gives
$$
c_{n+2}=\sum_{k=0}^n\binom nk E_{n-k}c_k.
$$
This is the known coefficient relation from the boustrophedon transform, whose exponential generating function multiplies by $\sec x+\tan x$. Equivalently, the exponential generating function $C(x)=\sum_{n\ge0}c_nx^n/n!$ satisfies
$$
C''(x)=(\sec x+\tan x)C(x),\qquad C(0)=1,\quad C'(0)=0.
$$
The recurrence uniquely determines the sequence with these starting values. It is the lexicographically earliest nonnegative integer sequence beginning with 1 whose shift by two is its own boustrophedon transform, because the earliest admissible second entry is $0$. Therefore $c_n=$ A000661$(n)$ for all $n\ge0$. $\square$

The new interpretation is the static family and the bijection above, not the known transform, recurrence or generating-function identity. Independent enumeration of the ordinary-permutation conditions through $n=9$ agrees with the first ten published terms.

## AI Usage

OpenAI Dot developed the permutation family, bijection and exposition.

## AI Reviewers

Two independent OpenAI Dot reviewers checked the source question, combinatorial bijection, generating-function argument and earlier literature. The second reviewer independently enumerated all permutations through $n=9$.

## References

- J. Millar, N. J. A. Sloane and N. E. Young, [A New Operation on Sequences: The Boustrophedon Transform](https://doi.org/10.1006/jcta.1996.0087), *Journal of Combinatorial Theory, Series A* 76 (1996), 44–54; [arXiv:math/0205218](https://arxiv.org/abs/math/0205218).
- N. J. A. Sloane, [My Favorite Integer Sequences](https://arxiv.org/abs/math/0207175), in *Sequences and Their Applications: Proceedings of SETA '98*, Springer, London, 1999, 103–130.
- [OEIS A000661](https://oeis.org/A000661).
