# A Positive Mean-Ergodic Shift on a KB-Space That Is Not Weakly Almost Periodic (2005)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract
A positive, power-bounded, mean-ergodic operator on a KB-space need not be weakly almost periodic. An explicit right shift on an $\ell^1$-sum of Euclidean blocks of increasing dimension has uniformly bounded powers and strongly vanishing Cesàro averages, but one orbit is not relatively weakly compact. The underlying lattice is separable, atomic, Dedekind complete, and has the Schur property. An equivalent lattice norm makes the shift a contraction. This answers both clauses of Emel'yanov's Open Question 4 (2005) negatively and refutes the converse left open by Gerlach and Glück (2017/2019).

## Original question

A Banach lattice is a KB-space if every increasing norm-bounded sequence of positive vectors converges in norm. An operator $T$ is power bounded if $\sup_{m\geq0}\|T^m\|<\infty$, mean ergodic if the averages
$$
 A_Nx=\frac{1}{N}\sum_{m=0}^{N-1}T^m x
$$
converge in norm for every $x$, and weakly almost periodic if every orbit $\{T^m x:m\geq0\}$ is relatively weakly compact.

In Open Question 4, Section 1.4 of his 2005 article, Emel'yanov [Emel’yanov (2005)](https://www.mathnet.ru/eng/vmj171) assumes that $T$ is positive, power bounded and mean ergodic on a KB-space, and asks:
> “Is $T$ weakly almost periodic? Does this property of positive power bounded operators characteriz [sic] KB-spaces among Banach lattices?”
>
> [Emel'yanov (2005), p. 18, Open Question 4](https://sciup.org/read/14318163/002.png)

Gerlach and Glück [Gerlach–Glück (2017/2019), Theorem 3.3](https://arxiv.org/pdf/1709.02400v2#page=8) proved that a countably order-complete Banach lattice on which every positive, power-bounded, mean-ergodic operator is weakly almost periodic must be a KB-space. They left the converse open in Remark 3.5 of the revised manuscript (Remark 3.4 in the first version), also referring to Emel'yanov [Emel’yanov (2007), Open Problem 3.1.19](https://doi.org/10.1007/978-3-7643-8114-1). We give a counterexample to that converse even on a Schur lattice.

## Construction

**Theorem.**
There is a separable atomic Dedekind-complete KB-space $E$ with the Schur property and an order-continuous norm, and a positive lattice homomorphism $T:E\to E$ such that
$$
  \sup_{m\geq0}\|T^m\|\leq\sqrt2,
  \qquad A_Nx\longrightarrow0\quad(x\in E),
$$
but $T$ is not weakly almost periodic. With an equivalent lattice norm on $E$, the same operator is a contraction and retains these properties.

**Proof.**
### The lattice.
For $j\geq1$ let $b_j=j(j+1)/2$, $b_0=0$ and
$$
 I_j=\{b_{j-1}+1,\ldots,b_j\}.
$$
Thus $I_j$ has length $j$. Set
$$
 E=\left(\bigoplus_{j\geq1}\ell_2^j\right)_{\ell^1},
 \qquad
 \|x\|_E=\sum_{j\geq1}
       \left(\sum_{i\in I_j}|x_i|^2\right)^{1/2},
$$
with coordinatewise order. Work over the reals; the same construction applies to the complex lattice. This is a separable Banach lattice with a dense span of its coordinate atoms $e_i$. Each coordinate functional is bounded. If a nonempty family in $E$ has upper bound $u$, its coordinatewise supremum lies between a chosen member $v$ and $u$; its modulus is bounded by $|u|+|v|\in E$. Thus the supremum belongs to $E$, proving Dedekind completeness.

If $0\leq x^{(n)}\uparrow$ and $\|x^{(n)}\|_E\leq M$, each coordinate tends to a limit $x_i$. Every finite sum of block norms of $x$ is at most $M$, so $x\in E$. The difference $0\leq x-x^{(n)}\leq x$ converges to zero in each finite set of blocks and its tail is uniformly dominated by that of $x$. It therefore converges to zero in norm. This proves the KB property. The same finite-head and small-tail argument, with a fixed dominating vector in the net, proves order continuity for decreasing positive nets with infimum zero.

For the Schur property, suppose a weakly null sequence has a subsequence $(z_n)$ with norms at least $\varepsilon>0$. Projections onto any finite collection of blocks tend to zero in norm. Choose successively a subsequence $(z_{n_k})$ and $0=J_0<J_1<\cdots$ such that the norm of $z_{n_k}$ outside blocks $(J_{k-1},J_k]$ is less than $\varepsilon/4$: first discard the finite head, then make the tail small. On each selected range take a norm-one functional attaining the norm of the restricted vector, with positive real value. The functionals on the disjoint ranges combine to a single bounded functional of norm at most one by the $\ell^1$-sum norm. Its real part on every $z_{n_k}$ exceeds $\varepsilon/2$, contradicting weak convergence to zero.

### The shift and its powers.
Define the right shift by $Te_i=e_{i+1}$, or $(Tx)_1=0$ and $(Tx)_{i+1}=x_i$. Consider first finitely supported vectors. Translating $I_j$ by any nonnegative integer $m$ gives an interval of length $j$ starting in a block $I_k$ with $k\geq j$. If it crosses the end of $I_k$, the remaining coordinates fit in $I_{k+1}$. Hence each translated source block meets at most two consecutive blocks. If the Euclidean norms of the two parts are $a,b$ (allowing $b=0$), then
$$
 \|T^m(x|_{I_j})\|_E=a+b
 \leq\sqrt2\sqrt{a^2+b^2}
 =\sqrt2\|x|_{I_j}\|_2.
$$
Summing by the triangle inequality gives $\|T^m x\|_E\leq\sqrt2\|x\|_E$ for all finite sequences and all $m\geq0$. The shift therefore extends to a bounded operator on $E$ with this uniform power bound. The coordinate formula yields $|Tx|=T|x|$, so $T$ is a positive lattice homomorphism.

### Mean ergodicity.
Fix $s\geq1$. The vector $A_Ne_s$ has entries $1/N$ on the interval $\{s,\ldots,s+N-1\}$, and zero elsewhere. Write $r_j$ for the number of these coordinates in $I_j$, and $K$ for the number of blocks met. Since $\sum_j r_j=N$, Cauchy–Schwarz yields
$$
 \|A_Ne_s\|_E
 =\frac1N\sum_{r_j>0}\sqrt{r_j}
 \leq\sqrt{\frac{K}{N}}.
$$
The largest block index met is at most $1+\sqrt{2(s+N)}$, by the formula for $b_j$. Consequently the right-hand side is $O_s(N^{-1/4})$ and tends to zero. This proves convergence on all finitely supported vectors. Since $\sup_N\|A_N\|\leq\sqrt2$ and finite sequences are dense, it follows that $A_N x\to0$ for every $x\in E$.

### Failure of weak almost periodicity.
The orbit of $e_1$ contains $e_{s_j}$ for $s_j=b_{j-1}+1$, the first coordinate in each block. Define the continuous positive functional
$$
 \phi(x)=\sum_{j\geq1}x_{s_j},
 \qquad \sum_{j\geq1}|x_{s_j}|\leq\|x\|_E.
$$
We have $\phi(e_{s_j})=1$ for every $j$, although every fixed coordinate of $e_{s_j}$ is eventually zero. Thus no subsequence of $(e_{s_j})$ can converge weakly: a weak limit would have all coordinates zero but would take value one under $\phi$. By Eberlein–Šmulian, the orbit of $e_1$ is not relatively weakly compact.

### The contraction norm.
The usual power-bounded-operator renorming (also noted in [Glück (2025/2026), Example 4.6](https://doi.org/10.1007/s11856-025-2837-8)) gives
$$
 \|x\|_*=\sup_{m\geq0}\|T^m x\|_E,
 \qquad
 \|x\|_E\leq\|x\|_*\leq\sqrt2\|x\|_E.
$$
Since $|T^m x|=T^m|x|$, this is a complete lattice norm. It satisfies $\|Tx\|_*\leq\|x\|_*$. Norm equivalence preserves order continuity, the KB and Schur properties, strong mean ergodicity and the weak topology; order completeness depends only on the lattice order. Therefore the same operator is a counterexample among positive contractions.

The theorem gives a negative answer to the first clause of Open Question 4. The characterization in the second clause is false because the KB condition is not sufficient. In particular, the necessity established in [Gerlach–Glück (2017/2019), Theorem 3.3](https://arxiv.org/pdf/1709.02400v2#page=8) does not extend to an equivalence even for Dedekind-complete lattices.

## Other block lengths

The argument extends to any nondecreasing sequence of positive integer block lengths $d_j\to\infty$, replacing Euclidean blocks by $\ell^q_{d_j}$ for $1<q\leq\infty$. The translated-interval argument again splits each source block into at most two destination blocks; Hölder's inequality gives the uniform bound $2^{1-1/q}$ on the shift powers, with $1/\infty=0$.

For a fixed basis vector, the same computation now gives
$$
 \|A_Ne_s\|_E\leq (K/N)^{1-1/q}.
$$
For $q=\infty$ the block norm is the maximum, so the estimate is exactly $K/N$. Given a positive integer $D$, only finitely many blocks, say $J_D$, have length less than $D$. Except for the first and last blocks met, every block of length at least $D$ is wholly contained in the averaging interval. Therefore $K\leq J_D+N/D+2$. First let $N$ and then $D$ tend to infinity to conclude that $K/N\to0$. All remaining arguments are unchanged.

## Related Work

The implication proved false here does hold for positive mean-ergodic contractions on $L^1$-spaces, independently proved by Komorník [Komorník (1993), Proposition 1.4(i)](https://doi.org/10.1007/978-3-642-61232-9_2) and Kornfeld and Lin [Kornfeld–Lin (2000), Theorem 1.2](https://doi.org/10.4064/sm-138-3-225-240); see Emel'yanov [Emel’yanov (2007), Theorem 3.1.11](https://doi.org/10.1007/978-3-7643-8114-1) for the extension to power-bounded operators. Our space is not lattice-isomorphic to an AL-space: an equivalent norm additive on positive vectors would give $\|\sum_{i\in I_j}e_i\|_{\mathrm{AL}}\geq c j$ for some $c>0$, whereas the original norm is $\sqrt j$. This contradicts equivalence.

The counterexamples on $c_0$ and $\ell^\infty$ constructed in [Gerlach–Glück (2017/2019)](https://arxiv.org/pdf/1709.02400v2#page=8) concern non-KB spaces. Alpay, Binhadjah, Emel'yanov and Ercan [Alpay et al. (2006)](https://doi.org/10.1016/j.jmaa.2005.10.054) provide a characterization of KB-spaces in terms of mean ergodicity of positive operators satisfying additional conditions, rather than weak compactness of all mean-ergodic power-bounded orbits. Glück and Wolff [Glück–Wolff (2019), Theorem 3.1.1](https://doi.org/10.1007/s11117-019-00655-7) study inheritance of weak almost periodicity via asymptotic domination by almost periodic semigroups; that hypothesis is not assumed here.

Glück [Glück (2025/2026), Corollary 2.3](https://doi.org/10.1007/s11856-025-2837-8) studies aperiodicity of positive operators on KB-spaces under an additional support-inclusion hypothesis. That condition fails for the shift on the initial atom. Example 4.6 of the same article assumes weak almost periodicity of the underlying operator before deriving convergence for suitable positive mixtures of its powers; it also records the standard equivalent contraction norm. In contrast, the block-shift construction above shows that mean ergodicity by itself, even under the KB and Schur assumptions, cannot guarantee weak almost periodicity.

## AI Usage
OpenAI Dot developed the construction, searched the related literature, and prepared this note.

## AI Reviewers
A separate OpenAI Dot reviewer independently checked the original formulation, the Banach-lattice properties, the uniform power and Cesàro estimates, the weak-compactness obstruction, and the related literature. This is AI review, not human peer review or formal verification.

## References

- [Emel’yanov (2005)](https://www.mathnet.ru/eng/vmj171)
- [Gerlach–Glück (2017/2019)](https://arxiv.org/pdf/1709.02400v2#page=8)
- [Emel’yanov (2007)](https://doi.org/10.1007/978-3-7643-8114-1)
- [Komorník (1993)](https://doi.org/10.1007/978-3-642-61232-9_2)
- [Kornfeld–Lin (2000)](https://doi.org/10.4064/sm-138-3-225-240)
- [Alpay et al. (2006)](https://doi.org/10.1016/j.jmaa.2005.10.054)
- [Glück–Wolff (2019)](https://doi.org/10.1007/s11117-019-00655-7)
- [Glück (2025/2026)](https://doi.org/10.1007/s11856-025-2837-8)
