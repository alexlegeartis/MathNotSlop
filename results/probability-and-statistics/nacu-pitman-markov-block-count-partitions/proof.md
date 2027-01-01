# Exchangeable partitions with Markov block counts (2003, 2006)

Note 1335. First published 24 December 2026; revised 1 January 2027. Alexey Kravatskiy. Research led by OpenAI Dot.

## Abstract

We classify infinite exchangeable partitions whose block-count process is Markov with respect to its own history. Beyond the Gibbs partitions, the possibilities are paintboxes with at most one positive atom and mixtures of pure dust with dust-free paintboxes having at most two positive atoms. This answers the exchangeable case of Nacu's question (2003) and gives a negative answer to Pitman's question (2006) even when the count tends to infinity. For dust-free partitions with a diverging Markov count, Pitman's proposed conclusion holds.

Let $\Pi$ be an infinite exchangeable partition of the positive integers, $\Pi_n$ its restriction to $[n]$, and $K_n=|\Pi_n|$. Nacu [4, p. 3] ([arXiv v1](https://arxiv.org/pdf/math/0310091v1#page=3), 2003) asks about Markov partial sums of the new-block indicators. Pitman [5] asks in [Problem 4.3.4, p. 88](https://www.stat.berkeley.edu/~aldous/206-Exch/Papers/pitman_CSP.pdf#page=89) whether an infinite exchangeable partition for which $(K_n)$ is an inhomogeneous Markov chain increasing to infinity has the Gibbs form of his Theorem 4.6. We consider the natural filtration of $(K_n)$ alone and almost-sure divergence. We do not classify arbitrary partially exchangeable or non-exchangeable laws.

**Theorem 1.** The count process of an infinite exchangeable partition is Markov if and only if its law belongs to the union of the following classes.

1. Gibbs partitions: the exchangeable partition probability function (EPPF) has the form

$$
p(n_1,\ldots,n_k)=V_{n,k}\prod_{i=1}^{k}W_{n_i},\qquad n=n_1+\cdots+n_k,
$$

with positive weights $W_j$, $W_1=1$, and a consistent nonnegative array $V$.
2. Paintboxes with at most one positive atom of an arbitrary random mass $P\in[0,1]$, and the rest dust.
3. Mixtures of pure dust and dust-free paintboxes with at most two positive atoms.

The Gibbs weights can be chosen as $W_j=(1-\alpha)_{j-1}$ (rising factorial), $\alpha<1$, or $W_j=1$ (type $\alpha=-\infty$). The classes can overlap.

If $K_n\to\infty$ almost surely, only the Gibbs family and the one-atom family with $P<1$ almost surely remain. The case $P=1/2$ has

$$
K_n/n\longrightarrow 1/2\ \text{almost surely},\qquad
p(3,1)=1/16,\quad p(2,2)=0.
$$

It is not Gibbs and refutes Pitman's proposed conclusion. In contrast, the answer for dust-free exchangeable partitions satisfying the same hypotheses is affirmative.

**Proof.** *Count histories determine singleton extensions.* Write $p(\lambda)$ for the probability of one specified finite partition whose block sizes are the composition $\lambda=(n_1,\ldots,n_k)$ of $n$. This function is symmetric and satisfies the addition rule

$$
p(\lambda)=\sum_{i=1}^k p(\lambda+e_i)+p(\lambda,1),\tag{1}
$$

where $\lambda+e_i$ means increasing its $i$th part by one.

The count process increases exactly at the successive block minima. Its history up to $n$ is equivalent to the gaps $d=(d_1,\ldots,d_k)$ between those minima, with the final gap up to $n+1$. Let $R_{d,b}$ count partitions with gap vector $d$ and block sizes $b$ listed in order of increasing block minimum. Nacu's finite inversion [4, §2, Eq. (5) and Lemmas 3–4, pp. 4–5 of arXiv v2] states that $R$ is invertible at fixed $n,k$. Indeed, the first $j$ blocks together contain all $d_1+\cdots+d_j$ elements before the next minimum. Thus the prefix sums of $b$ dominate those of $d$, and equality $b=d$ forces the unique partition into consecutive intervals. The matrix is triangular with diagonal one in decreasing lexicographic order.

Suppose $K$ is Markov and let $q(n,k)$ be its probability of increase at the next time given $K_n=k$, chosen in $[0,1]$ arbitrarily on null states. The probability of a given history followed by an increase is $\sum_b R_{d,b}p(b,1)$, because adding the new last element as a singleton gives a bijection from the corresponding partitions of $[n]$ onto the extended partitions. Consequently

$$
\sum_b R_{d,b}\{p(b,1)-q(n,k)p(b)\}=0.
$$

This holds even on null histories, since the extended event is contained in the history. Inverting the finite system gives

$$
p(\lambda,1)=q(n,k)p(\lambda).\tag{2}
$$

Conversely, summing (2) against the same coefficients gives the Markov equation on every count history. Since each increment is zero or one, the equation for an increase also determines the probability of no increase. Thus (2) is equivalent to the count Markov property. The initial jump from $K_0=0$ to $K_1=1$ is deterministic.

*Appending blocks of any size.*
We extend (2) to arbitrary appended blocks, so ratios can be compared after adding further blocks. We claim that for every $m\ge1$ there are numbers $c_m(n,k)$ such that

$$
p(\lambda,m)=c_m(n,k)p(\lambda).\tag{3}
$$

The base is (2). Apply (1) to $(\lambda,m)$, using (2) to evaluate the new-singleton term. This gives

$$
p(\lambda,m+1)=(1-q(n+m,k+1))p(\lambda,m)-\sum_i p(\lambda+e_i,m).
$$

Using (3) at size $m$ and (1)–(2) at $\lambda$, we obtain

$$
c_{m+1}(n,k)=(1-q(n+m,k+1))c_m(n,k)
 -(1-q(n,k))c_m(n+1,k).
$$

No division by an EPPF occurs. Thus if two compositions of the same $n,k$ have probabilities in a certain ratio, appending identical additional blocks preserves the equality expressing that ratio, even if the new probabilities vanish.

*The support of the paintbox.*
By Kingman's representation [5, Theorem 2.2, pp. 44–45], there is a random nonincreasing sequence of atom masses $w_0,w_1,\ldots\ge0$ with sum at most one, and dust $d=1-\sum_jw_j$. Conditional on the masses, the labels of consecutive elements are independent samples: each atom is chosen with its mass, and each dust observation forms a separate singleton. If a composition has $k$ blocks, of which $r$ have size at least two, its conditional probability is positive exactly when either at least $k$ atoms have positive mass, or $d>0$ and at least $r$ atoms have positive mass. To see this, assign distinct atom labels to the blocks, or dust to singleton blocks. Any valid assignment contributes the product of the corresponding mass powers; these countably many assignments are disjoint and exhaust the event. The sum is positive exactly when one assignment is positive. Taking expectations gives the positivity criterion for the EPPF.

Let $M$ be the essential supremum of the number of positive atoms, possibly infinite. Whenever $k\le M$, there is an event of positive probability on which at least $k$ atoms have positive mass, so every composition into $k$ blocks has positive EPPF.

There is a useful restriction when $2\le M<\infty$. Consider

$$
A=(2,\ldots,2),\qquad B=(M+1,1,\ldots,1),
$$

both having $M$ blocks and total size $2M$, so $p(A),p(B)>0$. Since $p(A,2)=0$, (3) forces $p(B,2)=0$. But when positive dust coexists with at least two positive atoms, the composition $(B,2)$ has positive conditional probability. Hence such coexistence has probability zero. Then $p(A,1)=0$: all $M$ non-singleton blocks use positive atoms, and a further singleton cannot be made from an additional atom or from dust. Again (3) forces $p(B,1)=0$, ruling out coexistence of positive dust even with one positive atom. Thus at finite $M\ge2$ the law is supported on pure dust and dust-free paintboxes.

For $M\le1$, a positive-probability composition can contain at most one nonsingleton; at each $n,k$ this determines its block sizes up to order. The ratio $p(\lambda,1)/p(\lambda)$, whenever defined, therefore depends only on $n,k$. At $p(\lambda)=0$, consistency (1) gives $p(\lambda,1)=0$. This proves (2) for the entire second family.

If $M=2$, the preceding exclusion gives the third family. At any positive-probability state with $n>k\ge2$, a repeat precludes pure dust, so $k=2$ and both positive atoms have been observed. Consequently $p(\lambda,1)=0$ there. At $k=1$ or $n=k$ there is just one possible composition up to order. Null states have zero singleton extensions by consistency. These facts give (2) and prove the converse for any mixture of the stated kind.

*At least three atoms force Gibbs form.*
It remains to consider $M\ge3$, including infinitely many atoms. In particular all two-block and three-block compositions have positive EPPF. For $a\ge1,b\ge2$ set

$$
r(a,b)=\frac{p(a+1,b-1)}{p(a,b)}.
$$

By (3), the equality $p(a+1,b-1)=r(a,b)p(a,b)$ persists after appending any other blocks. We now compare two ways to transfer one element from the third to the first block in the composition $(a,b,c)$, with $b,c\ge2$. The direct transfer gives multiplier $r(a,c)$; the indirect route first transfers from the second block to the first, then from the third to the second, giving multiplier $r(a,b)r(b-1,c)$. Equality of the final compositions and positivity of the original triple yield

$$
r(a,b)r(b-1,c)=r(a,c).
$$

Let $f(a)=r(a,2)>0$. Symmetry gives $f(1)=1$, and taking $c=2$ shows $r(a,b)=f(a)/f(b-1)$.

Define $W_1=1$, $W_{a+1}=f(a)W_a$. The normalized value $p(\lambda)/\prod_i W_{n_i}$ is invariant under every unit transfer and permutation, by the ratio identity, even when $p(\lambda)=0$. For fixed $n,k$, transfer the surplus above one in each block other than the first to the first block to obtain the common composition $(n-k+1,1,\ldots,1)$. Thus the normalized value depends only on $n,k$, proving Gibbs factorization. The argument uses positivity only for pairs and triples, not for extensions with more blocks, and covers every zero-probability composition.

Next divide (1) for two blocks by $W_aW_b$. It follows that

$$
V_{a+b,2}=(f(a)+f(b))V_{a+b+1,2}+V_{a+b+1,3}.
$$

All two-block shapes are positive, so $V_{a+b+1,2}>0$. Comparing the pairs $(a+1,1)$ and $(a,2)$ gives $f(a+1)-f(a)=f(2)-1=c$. Accordingly $f(a)=1+(a-1)c$, and positivity for all sizes forces $c\ge0$. If $c=0$ all weights are one. If $c>0$, set $\alpha=1-1/c<1$; then $W_j=c^{j-1}(1-\alpha)_{j-1}$, where $(x)_m=\prod_{i=0}^{m-1}(x+i)$ and $(x)_0=1$. The factor $c^{n-k}$ can be absorbed in $V_{n,k}$.

This normalization also holds for Gibbs laws in the exceptional classes. If two positive atoms are possible, then all two-block shapes have positive probability and the same two-block calculation applies after geometrically tilting the weights to $W_2=1$ (absorbing the inverse factor into $V$). For these scaled weights $r(a,2)=W_{a+1}/W_a$. No positive triples are needed for normalization alone. If two positive atoms are impossible, a Gibbs law must have $p(3,1)=0$, since $p(2,2)=0$ and the two compositions have equal total and length and positive weights. The support criterion then excludes any coexistence of dust with a positive atom. Only mixtures of the singleton law and the one-block law remain, both representable with constant weights. This handles the cases in which division by $V_{n+1,2}$ is not allowed.

For the normalized rising-factorial weights, (1) becomes the backward recursion

$$
V_{n,k}=(n-\alpha k)V_{n+1,k}+V_{n+1,k+1};
$$

for constant weights its coefficient $n-\alpha k$ is replaced by $k$. In both cases $V_{1,1}=1$. These weight normalizations, recursions and the classical mixture characterization are due to Gnedin and Pitman [3, Lemma 2, Eqs. (5)–(9), and Theorem 12, arXiv v1]. Here the new-block identity alone yields product form. Conversely, every Gibbs EPPF satisfies (2) by taking $q(n,k)=V_{n+1,k+1}/V_{n,k}$ on positive states; at a zero state (1) gives zero extensions. This proves the classification.

*Divergence and the counterexample.*
Conditional on the ranked masses, the strong law applied to each label indicator shows that every positive atom is eventually observed, no zero-mass atom occurs, and the proportion of dust observations tends almost surely to $d$ [2, Theorem 2.5.10, p. 86]. There are countably many labels, so these assertions hold simultaneously. The count equals the number of distinct observed atoms plus the number of dust observations. Consequently $K_n\to\infty$ almost surely holds exactly when, almost surely, either $d>0$ or there are infinitely many positive atoms.

A law in the third family with diverging count must be pure dust, hence also belongs to the second family. In the one-atom family divergence requires $d=1-P>0$ almost surely. Under the dust-free assumption divergence forces infinitely many positive atoms, so the Gibbs proof applies. The classical representation in [5, Theorem 4.6, pp. 87–88] then gives $\alpha\in[0,1)$, with mixtures of Ewens laws for $\alpha=0$ and conditional stable Poisson–Kingman laws for $\alpha>0$.

For the explicit counterexample take $w_0=d=1/2$ and all other atom masses zero. It has Markov count by the second-family argument. There is only one possible positive assignment for a specified block of size three and the remaining singleton: the size-three block uses the atom and the singleton is dust. Its probability is $(1/2)^3(1/2)=1/16$. Two specified blocks both of size two cannot coexist, so $p(2,2)=0$. In a Gibbs law with positive weights, the factor $V_{4,2}$ cannot vanish for one of these shapes and not for the other. The law is therefore not Gibbs. Moreover $K_n$ differs from its number of dust observations by at most one, so $K_n/n\to1/2$ by the strong law. This answers Pitman's Problem 4.3.4 negatively, independently of any endpoint convention in Theorem 4.6.
$\square$

## Related work and scope
Nacu's finite inversion and the usual Gibbs weight and mixture descriptions are classical. Bacallado, Battiston, Favaro and Trippa [1] ([Proposition 1, author manuscript p. 11](https://iris.unito.it/bitstream/2318/1698802/1/urn_gibbs_revised_12jun17.pdf#page=12)) assume full support and a separate condition on joining an existing block, depending only on its size and $n,k$. Neither is required here. The argument extends the singleton identity to arbitrary appended blocks, uses transfer ratios on triples, and analyzes the supports to handle all exceptional laws.

We use the conventional rising-factorial normalization of [5, Eqs. (4.36), (4.39)], with index $j-1$ for a block of size $j$. The display with index $j$ on p. 88 is inconsistent with $w_1=1$ as written. The full mixture statement there also does not spell out the pure-dust endpoint. Our use of Theorem 4.6 is restricted to the dust-free, infinitely-many-blocks case; the dust regimes are handled above. Nacu's wording on p. 3 is broader than exchangeability alone; we make no assertion about the unrestricted question.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/5b1b2f447cc0edcdc700da5ea90c3ba28ceff9d4/results/probability-and-statistics/nacu-pitman-markov-block-count-partitions/lean) uses lists with entries $n_i-1$ for the EPPF and finite canonical words for partitions labeled in order of first appearance. Measurable history events of the actual block-count process are matched to finite probability sums. The paintbox is an actual probability measure on ranked masses and dust, and the sample law uses countable labels, with a special dust label whose occurrences form distinct singletons.

Four established results enter as explicit theorem premises: Nacu's finite inversion; Kingman's paintbox representation and its converse; the conditional sampling construction and the iid strong law for each label (combined in one input); and the normalized Gibbs EPPF consequence of Pitman's Theorem 4.6 in the dust-free, diverging case. Lean proves the positivity criterion, count-history equivalence, append recurrence, exceptional-family converses, Gibbs factorization and normalization, backward recursions, count growth, and the half-atom counterexample. In the affirmative dust-free case the Gibbs implication is proved before using the fourth input. The classical full mixture-law identifications in Pitman's Theorem 4.6 and Gnedin–Pitman's Theorem 12 are cited, not newly formalized. All 31 modules were independently replayed and the 29 Main axiom reports contain only standard Lean axioms, with the four established results as typed premises.

## AI Usage
OpenAI Dot developed the argument, refined its exposition and formalized it. Alexey Kravatskiy directed and curated the work.

## AI Reviewers
Independent AI reviewers checked sources, the proof and its formal correspondence, and replayed the Lean modules. No human peer review is claimed.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/bb4b1dda16d898b42a33f88cc28aec9c277dc58f/results/probability-and-statistics/nacu-pitman-markov-block-count-partitions/note.pdf) established the same classification. We make the natural count history, null states, paintbox support and normalization of overlapping Gibbs laws explicit, distinguish the two source questions, and add formal verification.

## References

[1] Sergio Bacallado, Marco Battiston, Stefano Favaro, and Lorenzo Trippa. Sufficientness Postulates for Gibbs-Type Priors and Hierarchical Generalizations. *Statistical Science*, 32(4):487–500, 2017. [doi:10.1214/17-STS619](https://doi.org/10.1214/17-STS619)

[2] Rick Durrett. *Probability: Theory and Examples*. Cambridge University Press, fifth edition, 2019. [doi:10.1017/9781108591034](https://doi.org/10.1017/9781108591034)

[3] Alexander Gnedin and Jim Pitman. Exchangeable Gibbs Partitions and Stirling Triangles. *Journal of Mathematical Sciences*, 138(3):5674–5685, 2006. [doi:10.1007/s10958-006-0335-z](https://doi.org/10.1007/s10958-006-0335-z) · [arXiv:math/0412494v1](https://arxiv.org/abs/math/0412494v1)

[4] Şerban Nacu. Increments of Random Partitions. *Combinatorics, Probability and Computing*, 15(4):589–595, 2006. [doi:10.1017/S0963548305007455](https://doi.org/10.1017/S0963548305007455) · [arXiv:math/0310091v2](https://arxiv.org/abs/math/0310091v2)

[5] Jim Pitman. *Combinatorial Stochastic Processes*, volume 1875 of *Lecture Notes in Mathematics*. Springer, 2006. [doi:10.1007/b11601500](https://doi.org/10.1007/b11601500)
