# Exact intersection profiles in cross oddtown problems (2020)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First published 24 December 2026; revised 31 December 2026

**Abstract.** We prove the prime-modulus cross oddtown bound and the weighted incidence-rank bound posed by O’Neill and Verstraëte in 2020. A rank argument also yields the exact growth exponent for any prescribed intersection residue depending on the equality partition of the roles. In particular it classifies every binary threshold profile for cross families, including thresholds not covered by the original results.

[O’Neill–Verstraëte](https://arxiv.org/abs/2011.09402v1) consider $k$ families of sets $\mathcal A_j=\{A_{j,i}\subseteq[n]:i\in[m]\}$, subject to conditions on the common intersection of tuples. We answer their following two questions, where $k\ge2$ and $p$ is prime.

> If common intersections are nonzero modulo $p$ exactly when the $k$ indices are distinct, must $m=O(n^{(p-1)/\lfloor k/2\rfloor})$?

> Must every matrix over $\mathbb F_p$ supported precisely on inclusions of $k$-sets in $(n-k)$-sets have rank $\Omega(n^{k/(p-1)})$?

*O’Neill and Verstraëte, [Conjecture 2](https://arxiv.org/pdf/2011.09402v1#page=2), p. 2, and [Problem 1](https://arxiv.org/pdf/2011.09402v1#page=8), p. 8 (2020 preprint; paraphrased).*

They proved the binary case of the first estimate, up to reversing parity, and noted the $k=2$ case of the prime bound from [Füredi–Sudakov, Lemma 3.1](https://doi.org/10.1016/j.jcta.2003.10.008). Their Conjecture 1 on binary threshold profiles was already refuted by [Dong–Ouyang–Wei](https://arxiv.org/abs/2606.11139v1), using the same family in each role. Our general classification determines the exponent for all cross-role equality profiles; no claim is made to the first refutation of Conjecture 1 or to their separate Conjecture 3.

**Theorem 1**. Let $k\ge2$ and let $p$ be prime.

1.  If $\bigl|\bigcap_{j=1}^k A_{j,i_j}\bigr|\not\equiv0\pmod p$ exactly for tuples of pairwise distinct indices, then

$$
m=O_{k,p}\bigl(n^{(p-1)/\lfloor k/2\rfloor}\bigr).
$$

2.  If $M$ is an arbitrary $\mathbb F_p$-matrix with rows indexed by $k$-subsets $K$ of $[n]$, columns by $(n-k)$-subsets $S$, and $M_{K,S}\ne0$ exactly when $K\subseteq S$, then

$$
\operatorname{rank}_{\mathbb F_p} M=\Omega_{k,p}\bigl(n^{k/(p-1)}\bigr).
$$

The same elementary rank filter will prove both estimates and, subsequently, the full partition-profile classification. In each application we restrict the labels to disjoint pools. This removes accidental equalities of indices across pairs of roles.

**Lemma 1**. Let $L\ge2$ and $r\ge1$. For $x,y\in\{0,\ldots,L-1\}^r$, suppose a matrix $B$ has entries

$$
B_{x,y}=\sum_{E\subseteq[r]} a_E\prod_{h\in E}{\mathbf1}_{x_h=y_h}
$$

over a field, with $a_{[r]}\ne0$. Then $\operatorname{rank} B\ge (L-1)^r$.

*Proof.* For each $y\in\{1,\ldots,L-1\}^r$, take the alternating sum of columns in which each coordinate is either $y_h$ or $0$, with a minus sign each time $0$ is chosen. Every term missing a variable $y_h$ cancels. Restrict the rows to $x\in\{1,\ldots,L-1\}^r$. The surviving term is

$$
a_{[r]}\prod_{h=1}^r
       ({\mathbf1}_{x_h=y_h}-{\mathbf1}_{x_h=0})
  = a_{[r]}{\mathbf1}_{x=y}.
$$

This gives a nonsingular submatrix of column combinations of $B$, proving the rank bound in every characteristic. ◻

*Proof.* *The support rank.* Over $\mathbb F_p$, the entrywise $(p-1)$st power of a matrix $H$ is its zero-one support matrix. If $H$ has rank $R$, write its entries as $H_{x,y}=\sum_{i=1}^R u_i(x)v_i(y)$ using a rank factorization. The expansion of the $(p-1)$st power groups into homogeneous monomials of degree $p-1$ in the $R$ summands. Every such monomial is a product of a row function and a column function. Thus the support rank is at most

$$
\binom{R+p-2}{p-1}.
$$

If $H$ instead has a factorization into $n$ zero-one rank-one terms, powers of the same term coincide with that term. Grouping by the nonempty set of indices used gives the bound $\sum_{j=1}^{p-1}\binom nj$.

For the first question, put $r=\lfloor k/2\rfloor$, $e=k-2r$. Divide $2r$ roles into $r$ pairs, one role of each pair on each side of a matrix flattening. Give each pair its own pool of $L=\lfloor(m-e)/r\rfloor$ labels, and when $e=1$ give the last role a fixed label outside all pools. We may assume $L\ge2$, since smaller $m$ is bounded in terms of $k$. The intersection matrix restricted to these tuples has entries

$$
H_{x,y}=\left|\bigcap_{j=1}^k A_{j,i_j}\right|\pmod p.
$$

Each ground element contributes one zero-one rank-one term, obtained by multiplying its membership indicators in the row roles and the column roles, respectively (including the fixed role on either side). All $k$ labels are distinct precisely when $x_h\ne y_h$ for every $h$. The support matrix consequently has entries $\prod_{h=1}^r(1-{\mathbf1}_{x_h=y_h})$. Its coefficient of the full product of equality indicators is $(-1)^r\ne0$. Lemma 1 and the support-rank bound give

$$
(L-1)^r\le\sum_{j=1}^{p-1}\binom nj,
$$

which implies the asserted bound on $m$.

For the second question, use $k$ disjoint pools of $L=\lfloor n/k\rfloor$ elements. Choose a row set $K$ by one element per pool, and a column set $S$ by omitting one element per pool from $[n]$. Then $K\subseteq S$ exactly when every paired choice is different. The support of this restriction of $M$ therefore has the same product form with $r=k$. Write $R=\operatorname{rank}M$. The rank of the restriction is at most $R$, so Lemma 1 and the arbitrary-entry support-rank bound give, whenever $L\ge2$,

$$
(L-1)^k\le\binom{R+p-2}{p-1}.
$$

For fixed $k,p$ and large $n$, this yields $R=\Omega_{k,p}(n^{k/(p-1)})$. The two finite inequalities may also be read with $(L-1)$ replaced by its positive part for smaller pools. No matching odd-prime lower construction is asserted. ◻

## Arbitrary partition profiles

Write $\Pi_k$ for the partitions of $[k]$, ordered by refinement, and $\rho(i)$ for the equality partition of the tuple $i\in[m]^k$. Given $f:\Pi_k\to\mathbb F_p$, let $N_f(m)$ be the least ground-set size admitting $k$ families, each of $m$ distinct sets, with common-intersection residue $f(\rho(i))$ for every tuple. Expand uniquely

$$
f(\rho)=\sum_{\sigma\preceq\rho}c_\sigma .
\tag{1}
$$

Existence and uniqueness follow by solving recursively in increasing refinement order; equivalently the coefficients are obtained by Möbius inversion on $\Pi_k$. Let $b(\sigma)$ be the number of nonsingleton blocks of $\sigma$.

**Theorem 2**. For fixed $k\ge2$, prime $p$ and profile $f$, if $f$ is nonconstant and $d=\max_{c_\sigma\ne0} b(\sigma)$, then

$$
N_f(m)=\Theta_{k,p,f}(m^d).
$$

If $f$ is constant, then $N_f(m)=\Theta_{k,p}(\log m)$ as $m\to\infty$.

*Proof.* *Upper bound.* For each partition $\sigma$ and each choice of a label in $[m]$ per nonsingleton block, introduce $c_\sigma$ ground elements, using its representative in $\{0,\ldots,p-1\}$. Put each such element in the set of a role precisely if that role’s index agrees with the label of its block, or unconditionally if that role is a singleton of $\sigma$. Exactly one assignment contributes to the common intersection when $\sigma\preceq\rho(i)$, and none otherwise. By (1) the sum of these contributions is $f(\rho(i))$.

To ensure distinctness within a role, add $\lceil\log_2 m\rceil$ private binary label elements per role, encoding its $m$ labels. Each such element is absent from every other role, so for $k\ge2$ this cannot change a common-intersection residue. Consequently

$$
N_f(m)\le\sum_\sigma (c_\sigma)_{[0,p-1]}m^{b(\sigma)}
              +k\lceil\log_2 m\rceil.
$$

The discrete partition is the only one with no nonsingleton block. Its coefficient alone gives a constant profile, so $d\ge1$ in the nonconstant case. Thus the upper bound is $O(m^d)$; for constant $f$ it is $O(\log m)$, and $m$ distinct subsets of an $n$-element set force $m\le2^n$, proving the other direction for constants.

*Lower bound.* A common-intersection tensor is a sum of $n$ pure products of membership functions, one per ground element. Every matrix flattening has rank at most $n$. Select $\pi$ with $c_\pi\ne0$ and $b(\pi)=d$, minimizing the number of roles in its nonsingleton blocks among such partitions. Reserve a distinct label for each singleton role, and assign to each of the $d$ nonsingleton blocks a disjoint pool of $L=\lfloor(m-s)/d\rfloor$ labels, with $s$ the number of singletons. Take one representative of each nonsingleton block on the row side with label $x_h$, and all the remaining roles of that block on the column side sharing a label $y_h$. The singleton roles stay fixed. Pools may be identified with $\{0,\ldots,L-1\}$.

The induced equality partition always refines $\pi$. Within a nonsingleton block it has either one block or two, according as $z_h={\mathbf1}_{x_h=y_h}$ is one or zero. Thus in (1) only $\sigma\preceq\pi$ can contribute, and its indicator is the monomial in those $z_h$ for which $\sigma$ joins a representative to some other role of the block. A term containing all $d$ variables must have at least $d$ nonsingleton blocks, including one involving each representative. More than $d$ would force its coefficient to vanish. With exactly $d$ nonsingleton blocks, each block of $\pi$ contains one such block of $\sigma$. If $\sigma\ne\pi$, a strict refinement leaves some roles in singleton blocks instead, reducing the number of roles in nonsingleton blocks, so again its coefficient vanishes by the choice of $\pi$. The coefficient of the full product $z_1\cdots z_d$ is therefore $c_\pi\ne0$.

For sufficiently large $m$ we have $L\ge2$. Applying Lemma 1 to this restricted flattening gives

$$
n\ge (L-1)^d=\Omega_{k,f}(m^d).
$$

Together with the upper bound this proves the exact order. For later use, adding unused ground elements preserves the realization and distinctness. Thus the inverse maximal-family estimate holds on every sufficiently large ground-set size, not merely along a sequence. ◻

## Binary threshold profiles

The original threshold problem prescribes even intersections precisely when at least $t$ distinct indices occur, so take $f(\rho)={\mathbf1}_{|\rho|<t}$ over $\mathbb F_2$, with $2\le t\le k$.

**Theorem 3**. The maximum family size for this binary threshold is $\Theta(n^{1/d(k,t)})$, where

$$
d(k,t)=\max\left\{b:
 \begin{array}{l}
  1\le b\le\lfloor k/2\rfloor,\quad
  b\le\ell\le k-b\text{ for some }\ell,\\
  \displaystyle\binom{b-1}{t-1-\ell}\text{ is odd}
 \end{array}\right\}.
$$

Here an out-of-range binomial coefficient is zero. In particular, $d(k,k)=\lfloor k/2\rfloor$ and $d(k,t)=t-1$ if $2t-2\le k$, while $d(6,5)=2$.

*Proof.* We compute the coefficients in (1) directly in characteristic two. For $\tau\preceq\sigma$, put $\mu_2(\tau,\sigma)=1$ if each block of $\sigma$ is a union of one or two blocks of $\tau$, and zero otherwise. For any interval $[\tau,\sigma]$,

$$
\sum_{\tau\preceq\upsilon\preceq\sigma}\mu_2(\upsilon,\sigma)
 = \prod_{C\in\sigma}2^{q_C-1}\pmod2,
$$

where $q_C$ is the number of blocks of $\tau$ inside $C$. Indeed, coarsenings into at most two blocks of the $q_C$ parts correspond to choosing a subset not containing a fixed part, placing its complement in the block with that part. The product is one if $\tau=\sigma$, and zero otherwise. Substituting (1) now shows that $c_\sigma=\sum_{\tau\preceq\sigma}\mu_2(\tau,\sigma)f(\tau)$.

If $\sigma$ has $b\ge1$ nonsingleton blocks and $\ell$ blocks in total, a contributing refinement splits some of those $b$ blocks into two. A block of size $a\ge2$ has $2^{a-1}-1$ unordered two-block splits, an odd number. Hence

$$
c_\sigma=\sum_{j=0}^b\binom bj{\mathbf1}_{\ell+j<t}
   =\binom{b-1}{t-1-\ell}\pmod2.
$$

The last formula is the truncated Pascal identity (zero if $\ell\ge t$ or $t-1-\ell\ge b$). A partition with $b$ nonsingleton blocks, $\ell$ blocks in total exists precisely when $b\le\ell\le k-b$ for $1\le b\le\lfloor k/2\rfloor$: give two roles to each nonsingleton block and one to each singleton, then put the remaining roles into one nonsingleton block. This proves the claimed formula for $d$, and Theorem 2 with its ground-padding observation yields the maximal-family estimate.

For $t=k$ take $b=\lfloor k/2\rfloor$ and $\ell=k-b$, giving $\binom{b-1}{b-1}=1$. If $2t-2\le k$, any nonzero coefficient must have $b\le\ell<t$; take $b=\ell=t-1$ to attain the bound. For $(k,t)=(6,5)$ the only possibility with $b=3$ is $\ell=3$, when $\binom21$ is even. But $b=2,\ell=4$ gives coefficient one. This proves the three cases. ◻

The first two cases recover the binary exponents proved in [O’Neill–Verstraëte, Theorems 2–3](https://arxiv.org/abs/2011.09402v1). In the last case the sharp exponent $1/2$ contradicts the conjectured $1/3$. That negative answer was already a consequence of [Dong–Ouyang–Wei, Theorem 3](https://arxiv.org/abs/2606.11139v1): in their one-family notation the profile $(1,1,1,1,0,0)$ has level two and grade two, since it is the sum of their first, fourth and fifth canonical vectors. Reusing the same family in each of the six roles meets the cross threshold condition. Theorem 3 above concerns arbitrary role-specific families, and Theorem 2 even allows residues depending on the whole equality partition, not just its number of blocks.

## Related work

The multilinear polynomial argument of [Füredi–Sudakov, Lemma 3.1 and the following modular observation](https://doi.org/10.1016/j.jcta.2003.10.008) treats two families with restricted cross intersections. [Keevash–Sudakov, Theorem 1.5](https://doi.org/10.1137/S0895480103434634) give rank bounds for unweighted inclusion matrices. [Munhá Correia–Sudakov–Tomon, Theorem 6](https://doi.org/10.1016/j.laa.2021.05.002) use flattening of membership tensors to prove a linear bound for cross oddtowns with arbitrary intermediate equality patterns. The disjoint-pool restrictions and the full equality-monomial coefficient in our argument impose more precise conditions; they do not rely on a weighted analogue of the unweighted incidence rank formula.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/272a601f8942048abfe4560d6f543a1d0723a6ab/results/combinatorics-and-graph-theory/cross-oddtown-partition-rank/lean) verifies the prime bounds, the actual set-family realization and minimal ground-set bounds for every partition profile, and the full binary threshold classification. It uses actual finite subsets, partitions, and weighted matrices over the prime field. The power-rank compression, finite differences in Lemma 1, partition inversion, attainment and padding, and the binomial parity and feasible-block formula are all verified without additional mathematical premises beyond the stated hypotheses. All twenty modules were independently replayed using Lean 4.33.1 and Mathlib, with only the standard kernel axioms.

## AI Usage

OpenAI Dot developed the partition-profile classification and both prime-support bounds, and subsequently formalized and refined the proof.

## AI Reviewers

Separate AI reviewers checked the source questions, the proof, the prior refutation of Conjecture 1 and the exact formal scope. Independent Lean replay verified all twenty modules and their axiom reports.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/combinatorics-and-graph-theory/cross-oddtown-partition-rank/note.pdf) used tensor products of zero-sum subspaces and the classical partition Möbius formula. This revision follows the checked elementary finite differences and direct mod-two interval inversion. The conclusions and attribution are unchanged.

## References

1. Zichao Dong, Minghui Ouyang and Lan Wei. Sharp bounds on k-wise generalizations of oddtowns and eventowns. 2026. [arXiv:2606.11139v1](https://arxiv.org/abs/2606.11139v1).
2. Zoltán Füredi and Benny Sudakov. Extremal set systems with restricted k-wise intersections. *Journal of Combinatorial Theory, Series A* 105(1):143–159, 2004. [doi:10.1016/j.jcta.2003.10.008](https://doi.org/10.1016/j.jcta.2003.10.008).
3. Peter Keevash and Benny Sudakov. Set systems with restricted cross-intersections and the minimum rank of inclusion matrices. *SIAM Journal on Discrete Mathematics* 18(4):713–727, 2005. [doi:10.1137/S0895480103434634](https://doi.org/10.1137/S0895480103434634).
4. David Munhá Correia, Benny Sudakov and István Tomon. Flattening rank and its combinatorial applications. *Linear Algebra and its Applications* 625:113–125, 2021. [doi:10.1016/j.laa.2021.05.002](https://doi.org/10.1016/j.laa.2021.05.002), [arXiv:2103.03217v1](https://arxiv.org/abs/2103.03217v1).
5. Jason O’Neill and Jacques Verstraëte. A note on k-wise oddtown problems. *Graphs and Combinatorics* 38:101, 2022. [doi:10.1007/s00373-022-02504-z](https://doi.org/10.1007/s00373-022-02504-z), [arXiv:2011.09402v1](https://arxiv.org/abs/2011.09402v1).

[BibTeX database](refs.bib).
