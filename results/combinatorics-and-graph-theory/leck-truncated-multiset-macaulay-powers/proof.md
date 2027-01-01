# Cartesian powers of truncated multiset lattices need not be Macaulay (2001)

Note 1182. Alexey Kravatskiy. Research led by OpenAI Dot.

First published 24 December 2026; revised 1 January 2027.

**Abstract.** We prove that Leck's conjectured multiset extension of his theorem on truncated Boolean lattices fails. Let $P(n,k)$ be the poset of integer vectors in $[0,k]^n$ having at least one zero, with coordinatewise order. For $2\le k\le n-2$, no positive Cartesian power of $P(n,k)$ is Macaulay; for $k=n-1\ge2$, the same holds for powers of exponent at least two. The obstruction is that the same singleton cannot minimize its next-rank and top-rank upward shadows.

Let

$$
P(n,k)=[0,k]^n\setminus F(1_n),
$$

where $[0,k]$ is the integer chain, the order is coordinatewise, and $F(1_n)$ is the principal filter of $(1,\ldots,1)$. Equivalently, every vector in $P(n,k)$ has at least one zero. In his 2001 preprint, Leck proposes this construction as a multiset extension of his Boolean theorem. Denoting this poset by $P$, he asks:

> Decide whether the cartesian power $P^m$ is a Macaulay poset for all $m\ge1$.
>
> Uwe Leck, [Problem 10, p. 11](https://www.math.uni-rostock.de/math/pub/preprints/preprint/2001/pre01_06.pdf#page=11) (2001); journal version [4].

We refute the universal affirmative conjecture rather than classify all the remaining parameters.

**Theorem 1.** If $2\le k\le n-2$, then $P(n,k)^m$ is not Macaulay for every $m\ge1$. If $k=n-1\ge2$, then $P(n,k)^m$ is not Macaulay for every $m\ge2$. In particular, $P(4,2)$ itself (one factor) is a counterexample.

Recall Leck's definition [4, preprint p. 2, conditions (2)–(3)]: a Macaulay order is an auxiliary total order such that within each rank its initial segments minimize the lower one-step shadow at every prescribed cardinality, and those shadows are again initial segments in the preceding rank. A shadow here consists of the comparable elements in the indicated rank. We first derive the necessary condition that will be violated.

**Lemma 1.** In a finite ranked Macaulay poset, the last element of any given nonempty rank minimizes the number of its supersets in every higher rank simultaneously.

**Proof.** Iterating the one-step property shows that the lower shadow into any earlier rank of an initial segment is initial and has minimum cardinality. Indeed, if an initial segment $I$ and a set $A$ in the same rank satisfy $|I|\le |A|$, select an equal-cardinality subset of $A$. The one-step shadow of $I$ is initial and no larger than the shadow of that subset, hence no larger than the shadow of $A$. Apply this in each successive lower rank; ranked intervals permit every intermediate rank. 

Fix levels $r<s$, a point $x$ in level $r$, and the last point $z$ in level $r$. Let $B$ be the set of points of level $s$ not above $x$. Its lower shadow in level $r$ omits $x$, so has size strictly less than the whole level. Replace $B$ by the initial segment of the same size. Its lower shadow in level $r$ is initial and no larger; it therefore omits $z$. Consequently the replacement is a subset of the points of level $s$ not above $z$. Taking complements proves the required inequality, with the same $z$ for all $s$.

$\square$

This is the elementary iterated singleton case of Macaulay duality; see Leck [4, preprint Proposition 1, p. 3] and the later account of Bezrukov's dual lemma [3, Lemma 2.2.4, p. 9]. Leck himself uses a last-element argument in the truncated Boolean theorem (preprint p. 10).

**Proof of Theorem 1.** A point $x$ of $P(n,k)^m$ has $mn$ integer coordinates arranged in $m$ blocks of size $n$, each with at least one zero. The rank $r(x)$ is the sum of its entries. Every coordinatewise interval admits steps increasing one coordinate by one: intermediate vectors below its upper endpoint retain a zero in every block. Thus the usual sum of the entries is the rank, and the upward one-step shadow is obtained precisely by legal single-coordinate increments.

An increment is blocked exactly when its coordinate is already saturated at $k$, or it is the sole zero of its block. Distinct legal increments give distinct upward neighbors. Let $s_j$ be the number of nonzero entries in block $j$, and $S=\sum_j s_j$. The maximum rank is

$$
R_{\max}=m(n-1)k.
$$

Because $k>0$ in the theorem, a top-rank point has exactly one zero in each block and $k$ at all other coordinates. Such a point lies above $x$ precisely when the chosen zero in every block was a zero of $x$. Consequently the number of top-rank supersets of $x$ is

$$
U_{\max}(x)=\prod_{j=1}^m(n-s_j). \tag{1}
$$

There are two useful consequences of the support count. First, $S\le r(x)$; more precisely, $r(x)-S$ is the number of units above the first unit in all nonzero coordinates. A saturated coordinate thus gives

$$
S\le r(x)-(k-1). \tag{2}
$$

Second, for $S\le n$,

$$
\prod_{j=1}^m (n-s_j)\ \ge\ (n-S)n^{m-1}. \tag{3}
$$

For $m=1$ this is equality. For further factors use

$$
(n-a)(n-b)=n(n-a-b)+ab\ge n(n-a-b)
$$

when $a+b\le n$, taking $a$ to be the accumulated support and $b$ the next support. Inductively all partial supports are at most $n$, proving (3). Equivalently, (3) is the elementary union bound on the forbidden choices of zeros.

**The range $2\le k\le n-2$, $m\ge1$.** Work at rank $k$, which is strictly below $R_{\max}$. No block has a sole zero: such a block would already contribute at least $n-1>k$ to the rank. The vector with one coordinate $k$ and all others zero blocks the saturated coordinate, and hence has only $mn-1$ immediate upward neighbors. In contrast, a vector without a saturated coordinate has all $mn$ increments available. Any immediate-shadow minimizer must therefore have a saturated coordinate. By (2) it satisfies $S\le1$, and (1)–(3) give a top-rank shadow of size at least $(n-1)n^{m-1}$.

But the rank-$k$ vector with $(k-1,1,0,\ldots,0)$ in one block and zeros in all other blocks is legal because $k\ge2$ and $n\ge4$. It has top-rank shadow $(n-2)n^{m-1}$, strictly smaller than the preceding bound. Thus an immediate-shadow minimizer cannot also minimize the top-rank shadow, contradicting Lemma 1.

**The range $k=n-1\ge2$, $m\ge2$.** Use rank $R=2n-3$, again strictly below $R_{\max}$. At this rank there cannot be two blocks with a sole zero, because their support would be at least $2(n-1)>R$. In the absence of a saturated coordinate there is therefore at most one blocked increment. On the other hand, the vector with entries

$$
(k,\underbrace{1,\ldots,1}_{n-2},0)
$$

in its first block and zeros elsewhere has rank $R$; the saturated coordinate and sole zero are distinct, so at least two increments are blocked. Thus it has at most $mn-2$ immediate upward neighbors. Any immediate-shadow minimizer must have some saturated coordinate. By (2), its total support is at most $R-(k-1)=n-1$. Equations (1) and (3) imply that its top-rank shadow is at least $n^{m-1}$.

A competing point of the same rank is obtained by taking $n-1$ ones in the first block, $n-2$ ones in the second block, and all remaining coordinates zero. It has a zero in every block, rank $R$, and by (1) top-rank shadow exactly $2n^{m-2}$, strictly less than $n^{m-1}$ because $n>2$, $m\ge2$. Once again simultaneous minimization is impossible. This proves the second claim.

$\square$

## Related work and scope
The Boolean case $k=1$, settled by Leck's preceding theorem, and the case $n=2$, where the factor is a two-legged spider and powers are Macaulay by Bezrukov and Elsässer [2], are not contradicted. Nor do we classify $k\ge n$ or the remaining boundary cases. Kuzmanovski's discussion of Leck rings [3, §4.5] concerns the binary case only; its Problem 6.9 concerns removing whole degree levels rather than the principal all-positive filter used here. Beall et al. [1, Example 6.1, p. 31] also use incompatible extremal positions in the auxiliary order to disprove the Macaulay property, for a different poset obtained by gluing two rectangles. Our incompatible singleton shadows concern the repeated truncated multiset factors specifically. No absolute priority claim is made.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/be30162da1b3c23b8c6ae250124e71e7a3cd82a5/results/combinatorics-and-graph-theory/leck-truncated-multiset-macaulay-powers/lean) verifies the actual finite posets and their Cartesian product, ranks, covering relation, arbitrary auxiliary total orders satisfying the Macaulay conditions, iterated shadow lemma and both incompatible-minimizer constructions. It includes both full parameter ranges, the explicit $P(4,2)$ counterexample and refutation of the universal conjecture. No additional mathematical premises are needed. All nine modules were independently replayed and the sixteen Main axiom reports contain only standard Lean axioms. The earlier positive results are cited for context, not re-proved in Lean.

## AI Usage
OpenAI Dot developed the incompatible-shadow argument, formalized the revised proof and checked the sources. Alexey Kravatskiy directed and curated the work.

## AI Reviewers
Independent AI reviewers checked the sources, proof and formal correspondence and replayed the Lean modules. This is AI verification, not human peer review.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/2083e8943db20a1e3b879c413a84ec98174e5659/results/combinatorics-and-graph-theory/leck-truncated-multiset-macaulay-powers/note.pdf) classified minimizers of a relaxed support product in the second range. We replace this step with a direct support bound for immediate-shadow minimizers, expand the iterated shadow argument and add formal verification. The results are unchanged.

## References

[1] Penelope Beall, Erenay Boyali, Nancy Chen, Ellen Chlachidze, Toan Trong Dao, Frederic Garvey, Mitchell Johnson, Yu Olivier Li, Nikola Kuzmanovski, Kelvin Ma, Treanungkur Mal, Rukshan Marasinghe Mudiyanselage, Quinlan Mayo, Nava Minsky-Primus, Alexandra Seceleanu, and Sriram Veerapaneni. Constructions of Macaulay posets and Macaulay rings. *Electronic Journal of Combinatorics* 33(2):P2.52, 2026. [DOI](https://doi.org/10.37236/14245) · [arXiv:2502.15166v2](https://arxiv.org/abs/2502.15166v2)

[2] Sergei L. Bezrukov and Robert Elsässer. The spider poset is Macaulay. *Journal of Combinatorial Theory, Series A* 90(1):1–26, 2000. [DOI](https://doi.org/10.1006/jcta.1999.2994)

[3] Nikola Kuzmanovski. Macaulay posets and rings. *Journal of Algebraic Combinatorics* 62(4):54, 2025. [DOI](https://doi.org/10.1007/s10801-025-01472-w) · [arXiv:2307.05094v3](https://arxiv.org/abs/2307.05094v3)

[4] Uwe Leck. On the orthogonal product of simplices and direct products of truncated Boolean lattices. *Discrete Mathematics* 273(1–3):163–172, 2003. [Rostock preprint, 23 October 2001](https://www.math.uni-rostock.de/math/pub/preprints/preprint/2001/pre01_06.pdf). [DOI](https://doi.org/10.1016/S0012-365X(03)00234-6)
