# Coset partitions of wreath products with alternating or symmetric top group

**Alexey Kravatskiy · 14 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

Let $S$ be a finite nonabelian simple group and $k\ge9$. Suppose that $G$ has a normal subgroup $S^k$ and that the quotient acts on the factors faithfully as the natural alternating or symmetric group. We prove that any partition of $G$ into at least two cosets repeats a subgroup index. The proof bounds the reciprocal sum over distinct indices greater than two by grouping subgroups according to how many direct factors of $S^k$ they contain. Combined with the five-prime theorem of Uyar, this settles the six exceptional bases in Petkov's wreath-product theorem. The general Herzog–Schönheim conjecture remains open.

## 1. Coset partitions

The [Herzog–Schönheim conjecture](https://www.erdosproblems.com/274) [1] asserts that if $G$ is partitioned into finitely many left cosets $g_i H_i$, with at least two parts, then two of the indices $[G:H_i]$ coincide. We call such a group HS if the assertion holds for every such partition. All groups in this note are finite.

**Theorem 1.** Let $N=N_1\times\cdots\times N_k\trianglelefteq G$, where $k\ge9$ and the $N_i$ are isomorphic to a nonabelian simple group $S$. Suppose the permutation action of $G/N$ on the factors induced by conjugation identifies $G/N$ with $A_k$ or $S_k$ in its natural action. Then $G$ is HS. In fact,
$$
\sum_{\substack{d\in I(G)\\ d>2}}\frac1d < \frac{27577}{28800},
\qquad I(G)=\{[G:H]: H\le G\}.
$$
Here each distinct index is counted once.

There is no splitting assumption. In particular, the theorem applies to the standard wreath products $S\wr A_k$ and $S\wr S_k$. Petkov [3, Theorem 1.9] reports a proof of the standard case for all $k$ outside a list of six simple groups. Section 4 treats the exceptions. The proof of Theorem 1 uses neither [3] nor [4].

Write $J(X)=\sum_{d\in I(X)}1/d$. We use the bounds of Garonzi and Margolis [2, Propositions 2.7, 3.2, 4.6 and 4.8]:
$$
J(S)<2,\quad J(S_n)<2\ (n\ge7),\quad J(A_n)<4/3\ (n\ge9),
$$
and $J(S_n),J(A_n)\le5/2$ for all $n\ge1$. For $n=1,2$ the bounds follow by inspection. For $Y\trianglelefteq X$ one has $J(X)\le J(Y)J(X/Y)$, since every subgroup index factors as an index in $Y$ times an index in $X/Y$ [2, Lemma 2.1].

## 2. The cost of omitting factors

For $U\le N$, call $i$ active if $N_i\not\leq U$. Let $L_m$ be the set of distinct indices $[N:U]$ for subgroups with exactly $m$ active coordinates. All inactive coordinates split off as full direct factors. Put
$$
c_r=\binom{r+4}{4}5^{-r},\qquad
D_0=1,\qquad D_f=\sum_{e=\lceil f/2\rceil}^{f-1}60^{-e}\quad(f\ge1).
$$
In particular $D_1=0$. Define $B_m=\sum_{r=0}^m c_r D_{m-r}$.

**Lemma 2.** For every $m$ we have $\sum_{a\in L_m}1/a\le B_m$.

**Proof.** Work on the $m$ active coordinates only. On $r$ of them the projection of $U$ is proper in $S$; on the other $f=m-r$ it is onto. Let $V,W$ be the projections to the respective blocks.

The group $V$ has no quotient isomorphic to $S$. Indeed, projecting successively onto the first $i$ coordinates gives a series with factors isomorphic to subgroups of the proper coordinate projections. All have order less than $|S|$, so $S$ is not a composition factor. This argument does not assume that $V$ is a direct product.

The group $W$ is a product of diagonal copies of $S$ on disjoint blocks, allowing automorphisms on the individual coordinates. To see this, add the full coordinates one by one. The kernel of forgetting the last coordinate is a normal subgroup of the last copy of $S$ by surjectivity. If the kernel is full it adds a new direct factor. Otherwise the new subgroup is the graph of a surjection from the preceding product to $S$. Its direct factors have commuting normal images, so exactly one maps onto $S$, by an automorphism.

Now $U$ projects onto both $V$ and $W$. By Goursat's lemma the quotients of $V$ and $W$ by the respective subgroups $\{v:(v,1)\in U\}$ and $\{w:(1,w)\in U\}$ are isomorphic. Any nontrivial quotient of a product of copies of $S$ maps onto $S$: a normal subgroup contains each factor on which it projects nontrivially, by taking commutators with that factor. Thus the common quotient is trivial and $U=V\times W$ on the active coordinates. In particular no diagonal block is a singleton, since that coordinate would not be active.

When $f>0$ the full block therefore contributes $[S^f:W]=|S|^e$ with $\lceil f/2\rceil\le e\le f-1$. Its distinct indices have reciprocal sum at most $D_f$, since $|S|\ge60$.

Successive projections of $V$ express $[S^r:V]$ as a product of $r$ elements of $I(S)\setminus\{1\}$: each kernel in the preceding series is proper in $S$. To bound the reciprocal sum of the distinct products it suffices to count all multisets of $r$ indices. Their total weight is the coefficient of $z^r$ in
$$
F(z)=\prod_{d\in I(S),\,d>1}(1-z/d)^{-1}.
$$
Every such $d$ is at least five, since the action on cosets is faithful and $S_4$ is solvable. Thus $\sum_{d>1}d^{-j}\le5^{1-j}(J(S)-1)\le5^{1-j}$ for $j\ge1$, summing over $I(S)$. Consequently $\log F(z)$ is bounded coefficient by coefficient by $-5\log(1-z/5)$. Exponentiating series with nonnegative coefficients preserves this comparison, so $[z^r]F(z)\le c_r$. Summing over $r$ proves the lemma. $\square$

**Lemma 3.** We have $B_1=1$, $\sum_{m\ge2}B_m<9/8$ and $\sum_{m\ge8}B_m<1/50$.

**Proof.** Each $e\ge1$ contributes to $D_f$ for $e+1\le f\le2e$, exactly $e$ choices. Thus
$$
\sum_{m\ge2}B_m=(5/4)^5(1+60/59^2)-2<9/8.
$$
Weighting by $3^m$ and using $3^f\le9^e$ gives
$$
\sum_{m\ge8}B_m\le3^{-8}(5/2)^5(1+540/51^2)<1/50.
$$
Here we used $\sum_{e\ge1} e x^e=x/(1-x)^2$. $\square$

## 3. Counting distinct indices

**Proof of Theorem 1.** Put $Q=G/N$. For any $H\le G$, write $U=H\cap N$ and $P=HN/N$. Since $H$ normalizes $U$, the group $P$ stabilizes the set of its $m$ active coordinates. It may permute these coordinates or entire diagonal blocks. We need only setwise stability.

Let $T_m$ be the stabilizer in $Q$ of a fixed $m$-subset. The groups $A_k$ and $S_k$ are transitive on $m$-subsets: for $A_k$ one may adjust the parity of a permutation using a transposition inside the target subset or its complement. After conjugating $P$ in $Q$ if necessary, we obtain
$$
[G:H]=[N:U][Q:P]=[N:U]\binom{k}{m}[T_m:P].
$$
It follows that the distinct indices arising for this $m$ have reciprocal sum at most $B_m J(T_m)/\binom{k}{m}$. The choices of subset do not introduce a multiplicity: all their stabilizers are conjugate. Counting any given index for several values of $m$ can only enlarge the bound.

If $m=0$, the indices are those of $Q$. Omitting 1 and 2 leaves a reciprocal sum less than $1/2$ by [2]. If $m=1$ or $k-1$, we have $J(T_m)<2$, since $T_m$ is $A_{k-1}$ or $S_{k-1}$ and $k-1\ge8$ (use $J(A_n)\le11/6$ for $n\ge3$ from [2, Proposition 3.2]). For $m=k$ we likewise have $J(T_k)=J(Q)<2$. Finally, for $2\le m\le k-2$ the projection $T_m\to S_m$ is onto, with kernel $S_{k-m}$ or $A_{k-m}$, so $J(T_m)\le25/4$. Also $\binom{k}{m}\ge36$. Lemmas 2 and 3 now give
$$
\sum_{d\in I(G),\,d>2}\frac1d
<\frac12+\frac29+\frac{25}{4\cdot36}\frac98+\frac2{50}
=\frac{27577}{28800}<1.
$$

A coset partition with distinct indices has reciprocal sum exactly one, by disjointness and the cardinality of each coset. It cannot include index one. Thus it must include index two. Such a subgroup contains $N$, since every homomorphism $S\to C_2$ is trivial. When $Q=A_k$ this is impossible, proving the alternating case. When $Q=S_k$ the only choice is the preimage of $A_k$. All remaining parts partition its other coset, and their subgroups lie in this preimage. Translating gives a partition of that preimage with the remaining indices divided by two. If there is just one remaining part it also had index two; otherwise the alternating case applies. Either way we have a contradiction. $\square$

## 4. Standard wreath products in the six exceptional cases

**Corollary 4.** Using Uyar's five-prime theorem [4, Theorem 94], for each of the six groups below both $S\wr A_k$ and $S\wr S_k$ are HS for all $k\ge1$. So is $S\wr P$ for every finite $p$-group $P$ acting on a finite set.

**Proof.** Theorem 1 handles the natural alternating and symmetric actions for $k\ge9$. For $k\le8$, the primes dividing the group order lie in $\pi(S)\cup\{2,3,5,7\}$, where $\pi(X)$ denotes the prime divisors of $|X|$. For an arbitrary finite $p$-group on $\ell$ points, the wreath product has order $|S|^\ell|P|$, with primes contained in $\pi(S)\cup\{p\}$. The last two columns are upper bounds.

| $S$ | Order | $\pi(S)$ | $k\le8$ | $p$-group |
| --- | ---: | --- | ---: | ---: |
| $A_5$ | 60 | $2,3,5$ | 4 | 4 |
| $\mathrm{PSL}_2(7)$ | 168 | $2,3,7$ | 4 | 4 |
| $A_6$ | 360 | $2,3,5$ | 4 | 4 |
| $A_7$ | 2520 | $2,3,5,7$ | 4 | 5 |
| $A_8$ | 20160 | $2,3,5,7$ | 4 | 5 |
| $M_{11}$ | 7920 | $2,3,5,11$ | 5 | 5 |

All orders therefore have at most five distinct prime divisors in the remaining cases. This is exactly the hypothesis of [4, Theorem 94]. $\square$

Combining Corollary 4 with Petkov's Theorem 1.9 [3] for the other simple groups removes the exceptions for these three standard wreath-product families. Both [3] and [4] are recent preprints. The statement for all bases in small degrees or with a $p$-group on top uses these external results; Theorem 1 does not. No assertion is made for arbitrary permutation groups on top.

## AI Usage

OpenAI Dot developed the argument, checked the bounds, and drafted this note for OpenSmallProblems. Alexey Kravatskiy directs the project and curates its results.

## References

1. M. Herzog and J. Schönheim, [Research problem no. 9](https://www.erdosproblems.com/274). Canadian Mathematical Bulletin 17 (1974), p. 150. See also Erdős problem 274.
2. M. Garonzi and L. Margolis, [The Herzog–Schönheim conjecture for simple and symmetric groups](https://arxiv.org/pdf/2509.25118v2). arXiv:2509.25118v2 (5 May 2026), Lemma 2.1 and Propositions 2.7, 3.2, 4.6, 4.8.
3. S. Petkov, [The Herzog–Schönheim conjecture (Erdős problem 274) for arbitrary-length compositional towers, affine classical matrix groups, minimal-normal-abelian extensions, O’Nan–Scott socle-$S^2$ / wreath products, and three-fold quasisimple central products](https://hexagonmath.org/pdf/2612.01630v1#page=4). Hexagon preprint 2612.01630v1 (December 2026), Theorem 1.9 and the remarks following it.
4. A. Uyar, [The Herzog–Schönheim conjecture for groups with at most five prime divisors](https://aliuyar.dev/papers/math/herzog-schonheim-five-primes.pdf?v=20af7a00#page=3). Preprint, 13 December 2026, Theorem 94. DOI: 10.5281/zenodo.25139322.

