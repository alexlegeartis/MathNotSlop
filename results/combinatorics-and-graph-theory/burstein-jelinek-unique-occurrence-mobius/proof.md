# The question

Order finite permutations by classical pattern containment. An occurrence of $\sigma$ in $\tau$ is a set of positions whose values standardize to $\sigma$. Write $\operatorname{occ}(\sigma,\tau)$ for their number and $\mu(\sigma,\tau)$ for the incidence Möbius function. Burstein et al. ask [@burstein2011 p. 2363, Question 29]:

> Is there an upper bound for $|\mu(\sigma,\pi)|$ that only depends on $\sigma(\pi)$?

Their notation $\sigma(\pi)$ is our occurrence count. This is Question 28 on p. 19 of the February 2011 preprint [@burstein2011preprint]. Their Corollary 25 provides the occurrence bound for separable top permutations. Smith's analogous result [@smith2016 Corollary 3.5] assumes equal descent counts. Neither assumption is made in the question.

::: theorem
For every integer $m\ge1$ there are permutations $\sigma_m\le\tau_m$, of lengths $24m$ and $32m$, with $$\operatorname{occ}(\sigma_m,\tau_m)=1,\qquad
\mu(\sigma_m,\tau_m)=2^m.$$ In fact $[\sigma_m,\tau_m]$ is the $m$-fold Cartesian power of a fixed 197-element interval.
:::

# An exact finite seed

Let $\gamma=(5,8,3,10,7,1,4,9,6,2)$. A pinned pattern of $\gamma$ is the standardization of a subsequence retaining its first two positions. Order these patterns by occurrences required to retain the first two positions of the upper pattern. These positions remain the first two after standardization, so equality of patterns never changes the pins. The bottom is $12$ and the top is $\gamma$.

For each pinned pattern $u$, let $D(u)$ be the set of *distinct* standardizations obtained by keeping both pins and any subset of its other positions. The lower ideal of $u$ is $D(u)$: these are precisely the pinned occurrences in $u$, and composing a pinned occurrence in $u$ with one of $u$ in $\gamma$ preserves both pins. Thus the Möbius values from $12$ are computed in increasing length by $$v(12)=1,\qquad v(u)=-\!\!\sum_{w\in D(u)\setminus\{u\}}\!\!v(w).$$ There are at most $2^8$ original masks. The table records the exact enumeration; `verify.py` implements the displayed recurrence using just standardization, subsets and integer addition. $$\begin{array}{c|rrrrr}
 |u| & v=-1 & v=0 & v=1 & v=2 & \text{sum of values}\\ \hline
2 &0&0&1&0&1\\
3 &3&0&0&0&-3\\
4 &0&4&6&0&6\\
5 &14&18&0&0&-14\\
6 &0&23&36&0&36\\
7 &45&10&0&0&-45\\
8 &0&3&25&0&25\\
9 &8&0&0&0&-8\\
10&0&0&0&1&2
\end{array}$$ In particular this is a 197-element poset and $v(\gamma)=2$.

# Replace the pins by forced occurrences

Let $\delta=(2,4,6,8,10,12,1,3,5,7,9,11)$. It is simple: any position segment of length at least two entirely in one half has gaps in its values, and any segment crossing the central cut contains the minimum and maximum, so it has consecutive values only if it is the whole permutation. Form $\tau$ by inflating positions 1 and 2 of $\gamma$ by $\delta$, leaving eight singletons. Inflation replaces a point by a block consecutive both in positions and in values, and preserves comparisons with other blocks. Let $\sigma=\delta\oplus\delta$, where the second block lies above the first as $5<8$.

The points selected from either inflated block in any subsequence form a consecutive position segment and an interval of its standardized values. Therefore, a copy of the simple permutation $\delta$ that is not entirely in one block can use at most one point from each block. With eight remaining singleton points this would give at most ten points instead of twelve. Each block thus supplies exactly one copy of $\delta$ and there are no other copies. The two substrings of any occurrence of $\sigma$ are these two copies in their prescribed order, so $\operatorname{occ}(\sigma,\tau)=1$.

Every intermediate pattern $u$ has a unique occurrence of $\sigma$: any occurrence of $u$ in $\tau$ sends distinct occurrences in $u$ to distinct ones in $\tau$. Consequently every $u$ is an inflation of a pinned pattern of $\gamma$. Conversely each pinned pattern inflates to such a $u$, and contracting the two consecutive blocks of its unique occurrence recovers the pinned pattern. Every ordinary pattern comparison between intermediates takes the unique occurrence of $\sigma$ in its source to that in its target. It restricts exactly to a pinned comparison upon contraction, and every pinned comparison inflates. Thus $[\sigma,\tau]$ is isomorphic to the finite seed, including its value $2$.

# Amplification

The skew sum $\alpha\ominus\beta$ concatenates two permutations with all values of $\alpha$ above all values of $\beta$. Define $\sigma_m=\sigma^{\ominus m}$ and $\tau_m=\tau^{\ominus m}$. At every nontrivial cut in $\sigma=\delta\oplus\delta$, some point from the first $\delta$ is to the left of the cut and some point from the second is to its right. The former is smaller, so $\sigma$ is skew-indecomposable. Hence each one of the $m$ copies of $\sigma$ in an occurrence of $\sigma_m$ lies wholly in a single designated $\tau$ summand. No summand offers two disjoint occurrences. All $m$ summands are used, in order, with their unique occurrences, proving uniqueness.

Every intermediate pattern is a skew sum of $m$ pieces, each in $[\sigma,\tau]$. The cuts between pieces are recovered from the unique occurrence of $\sigma_m$: they lie just before each successive marked $\sigma$-copy. This holds because each top $\tau$ summand starts with its indicated $\sigma$-copy. Every comparison of intermediates preserves all marked positions and the gaps between consecutive marked copies. It therefore restricts to coordinatewise comparisons on the pieces; conversely the latter combine by skew sum. This gives the claimed product of intervals. The Möbius function is multiplicative on finite-poset products, directly by factoring its defining summation identity. Its value here is $2^m$. The original article's direct-sum recurrence (Proposition 2) is a related amplification mechanism; the above proves the interval isomorphism for these examples.

#### Scope.

This disproves an occurrence-only bound already when the count is one. It does not concern principal intervals, where the occurrence count of the one-letter bottom equals the top length, or the nearby questions on shellability, topology, or a separable maximum.

#### AI Usage.

OpenAI Dot found the pinned seed by exact enumeration, discovered the simple-block forcing and product construction, and drafted the proof and the short integer verifier. The finite seed calculation is an explicit part of the proof; the construction for arbitrary $m$ is mathematical.

#### AI Reviewers.

A separate OpenAI Dot reviewer checked both formulations of the original question, independently recomputed the pinned interval with Python, and verified simplicity, unique occurrence and the skew-product isomorphism.
