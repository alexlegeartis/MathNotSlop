# A consequence for products with arbitrarily many factors

Use [Theorem 1 on shifted elliptic denominators](solution.md) with $P$ of infinite order, $nP+Q\ne O$ for all positive integers $n$, and a fixed finite set $S$ containing the primes of bad reduction. Write $\beta_n=D_n^2$ for the denominator ideal of $x(nP+Q)$. Let $I_S$ be the free abelian group on the prime ideals outside $S$. We view a fractional ideal in $I_S$ by discarding its factors in $S$, not by taking its ideal class. An $m$-th power in $I_S$ means that every valuation outside $S$ is divisible by $m$.

**Corollary.** There is a computable integer $N_0$ such that for every $m\ge2$ and every finitely supported family $(e_n)_{n\ge1}$ of integers, including negative integers,
$$
 \prod_{n\ge1} D_n^{e_n}\in I_S^m
 \quad\Longleftrightarrow\quad
 \begin{cases}
 m\mid e_n &\text{for every }n>N_0,\\
 \prod_{1\le n\le N_0}D_n^{e_n}\in I_S^m .
 \end{cases}
$$

*Proof.* Take the cutoff of Theorem 1. If there were an index $n>N_0$ with $m\nmid e_n$, take the greatest such index. At a primitive prime ideal outside $S$ occurring to exponent one in $D_n$, all earlier terms have zero valuation and the later terms contribute multiples of $m$. The valuation of the product is therefore $e_n$ modulo $m$, a contradiction. Removing the later powers now gives the finite test, and the converse is immediate. $\square$

In particular, every nonempty finite set of distinct positive indices whose $D_n$-product is a perfect power outside $S$ lies in $[1,N_0]$. The complete collection is computable: enumerate these subsets and test whether the gcd of the nonzero valuations is greater than one, also admitting the empty valuation vector. The exponent and the number of factors need not be fixed. This bounds the sets of indices, not the number of exponents for a product that is the unit ideal outside $S$.

For products of the actual denominator ideals $\beta_n$, replace $m$ in both tests on the right by $m/\gcd(m,2)$, retaining $D_n$ in the second test. In particular every product of $\beta_n$ is already a square.

For comparison, [Hajdu, Laishram and Szikszai, Theorem 1.1](https://doi.org/10.1017/S0004972716000332), Bull. Aust. Math. Soc. **94** (2016), 395–404, treat the unshifted sequence over $\mathbb Q$ and indices in an arithmetic progression with coprime first term and step. They prove finiteness for a fixed exponent and give an algorithm assuming a list of individual powers of that exponent. They take $B_1=1$ for convenience and discuss its removal and an $S$-unit variant. Here the stronger input is the primitive prime of exponent one provided by the effective truncated Vojta argument; the product deduction itself is elementary.
