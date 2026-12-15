# An Explicit Monotone Coupling for Nested Determinantal Projections

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026

## Abstract

For two nested orthogonal projections on a finite coordinate space we sample their determinantal laws jointly, with the smaller set contained in the larger. Each step chooses a coordinate and assigns both sets the same bit drawn from the upper law. The choice of coordinate corrects the resulting bias in the lower law by exploiting its fixed cardinality. The sampler takes cubic arithmetic time, does not enumerate subsets, and extends by dilation to all ordered positive contractions.

## 1. The question

On a finite set $E$ of size $n$, a positive contraction $K$ on $\mathbb C^E$ determines a random subset with law $\mathbb P^K$ given by

$$
\mathbb P^K(A\subseteq X)=\det K_{AA}\qquad(A\subseteq E).
$$

Lyons proved stochastic domination for nested subspaces [1, Theorem 6.2]. In Section 10, immediately before Question 10.1, he asks for a natural or explicit monotone coupling in this setting. Stochastic domination and Strassen's theorem give existence [2]; we give a direct sampler. The numbered question imposes an extra marginal condition and is distinct.

**Theorem 1.** For orthogonal projections $P\le Q$ on $\mathbb C^E$, the algorithm below outputs $X\subseteq Y$ with laws $\mathbb P^P$ and $\mathbb P^Q$, respectively. Its law respects simultaneous coordinate relabelings. It uses $O(n^3)$ arithmetic operations and $O(n^2)$ storage, with exact comparisons and random choices from specified finite probabilities.

## 2. Choosing the coordinate

Identify subsets with bit vectors. For laws $\mu,\nu$ on subsets of a finite set $S$, suppose the following hold:

1. Under $\mu$ the size of a set is a fixed integer $k$.
2. After any partial assignment of bits of positive probability under both laws, the remaining one-site probabilities satisfy $p_i\le q_i$, where $p_i$ refers to the conditional lower law and $q_i$ to the conditional upper law. This includes the empty assignment.

The procedure starts with no assignments. At each step use the two conditional laws on the remaining coordinates. We continue to denote them by $\mu,\nu$, and write $p_i,q_i$ for their inclusion probabilities.

1. If every $p_i$ is zero or one, output the deterministic lower set and sample the remaining upper set from $\nu$. Stop.
2. If some $p_i=q_i$, choose a tied site uniformly and give it the same bit in both sets, taking value one with probability $q_i$.
3. Otherwise choose a site with probabilities $w_i/W$, where

$$
w_i=\frac{p_i(1-p_i)}{q_i-p_i},\qquad W=\sum_i w_i.
$$

Give it the same bit in both sets, taking value one with probability $q_i$.

After either common assignment, condition both laws on that bit, remove the site and repeat.

**Lemma 2.** The procedure gives a monotone coupling of $\mu$ and $\nu$.

*Proof.* We induct on the number of sites. In the stopping case every site forced into the lower set is also forced into the upper set. In the tie case the common bit has the correct law for both. In the weighted case $W>0$, and only sites with $0<p_i<1$ can be chosen. Every realized common bit therefore allows conditioning under both laws. The two hypotheses persist, so the recursive call has its prescribed marginals. Inclusion holds on every branch.

In the weighted case the upper output has law $\nu$ for each choice of site, by conditioning. For the lower output, fix any $x$ with $\mu(x)>0$. Given the choice of a site $i$ with $w_i>0$, its probability of output is $\mu(x)$ times

$$
\frac{q_i}{p_i}\ \text{if }x_i=1,\qquad
 \frac{1-q_i}{1-p_i}\ \text{if }x_i=0.
$$

In either case, multiplying the excess over one by $w_i$ gives $x_i-p_i$. This last difference is zero for omitted sites as well. Thus the multiplier averaged over the choice of site is

$$
1+\frac{1}{W}\sum_i(x_i-p_i)=1,
$$

because both sums equal the current fixed size. This proves the lower marginal on its entire support. □

The same argument constructs a covering coupling for any fixed-size law with nonpositive pairwise correlations under every partial assignment. Condition one coordinate to be one for the lower law and zero for the upper, assuming both have positive probability, and delete that coordinate. The correlation hypothesis gives exactly the required one-site inequalities. The sizes differ by one, so the two outputs differ by one site.

## 3. Updating the matrices

*Proof of Theorem 1.* A projection law has fixed size: for any kernel,

$$
\mathbb E z^{|X|}=\det(I+(z-1)K)
$$

by the principal-minor expansion, and for a projection this is $z^{\operatorname{rank} K}$. Conditioning a site $i$ to be one or zero updates the kernel on the remaining set $J$ to

$$
K^1=K_{JJ}-\frac{K_{Ji}K_{iJ}}{K_{ii}},\qquad
 K^0=K_{JJ}+\frac{K_{Ji}K_{iJ}}{1-K_{ii}},
$$

respectively, using only the formula for an outcome of positive probability. The first identity follows by taking a Schur complement in every conditional inclusion probability. The second follows by applying the first to the complementary process, whose kernel is $I-K$ by inclusion-exclusion.

These updates preserve the order for any common bit. Indeed $z^*K^1z$ is the minimum of the quadratic form of $K$ over the omitted coordinate with remaining vector $z$ fixed. For bit zero use $I-Q\le I-P$ and complement back. The same argument shows that the updated matrices remain positive contractions. Their diagonals are the new one-site probabilities, proving the second hypothesis of Lemma 2 after every common assignment.

A rank-one update for each kernel costs $O(|J|^2)$ operations. Computing and sampling the weights costs linear time per step. In the stopping case sample the upper law by the same single-site conditional formulas in a uniform random order. There are at most $n$ sites to process in all. Every random choice respects relabeling. □

For arbitrary $0\le P\le Q\le I$, the isometry

$$
z\mapsto(P^{1/2}z,(Q-P)^{1/2}z,(I-Q)^{1/2}z)
$$

gives the two kernels as compressions of nested projections, onto the first summand and the first two summands. Complete the images of the coordinate vectors to an orthonormal basis, apply Theorem 1 in that basis, and retain only the original coordinates. Inclusion probabilities restrict by definition. For a cubic arithmetic implementation allowing square roots, each displayed square root of a matrix $C$ can instead be any factor $F$ with $F^*F=C$, obtained by Cholesky elimination with zero pivots skipped and zero rows padded. Orthogonal completion by elimination also takes cubic time. No equivariance of the auxiliary completion is needed for the two marginal laws.

## 4. The additional marginal

For nested projections differing in rank by one, the single site of $Y\setminus X$ necessarily has probabilities $(Q-P)_{ii}$. In higher rank this algorithm need not give the determinantal law of $Q-P$. For example take

$$
u=(1,1,1,1)^{\mathsf T}/2,\qquad v=(1,1,-1,-1)^{\mathsf T}/2,
 \qquad P=uu^*,\quad Q=I-vv^* .
$$

The first site is uniform. If its bit is one, the lower set is complete and the upper set omits one uniformly chosen other site. If its bit is zero, the upper set contains all remaining sites and the lower set takes one of them uniformly. Thus the difference is uniform on the six pairs. But the principal minor of $Q-P$ on $\{1,2\}$ is zero. This distinguishes the explicit coupling problem from the disjoint coupling problem in [1, Question 10.1]; it does not disprove the existence of a different coupling there.

**AI usage.** OpenAI Dot developed the construction and drafted this note.

## References

1. R. Lyons. [Determinantal probability measures](https://rdlyons.pages.iu.edu/pdf/bases.pdf#page=18). Publ. Math. IHES 98 (2003), 167–212. Theorem 6.2 and [Section 10](https://rdlyons.pages.iu.edu/pdf/bases.pdf#page=38).

2. V. Strassen. [The existence of probability measures with given marginals](https://doi.org/10.1214/aoms/1177700153). Ann. Math. Statist. 36 (1965), 423–439.
