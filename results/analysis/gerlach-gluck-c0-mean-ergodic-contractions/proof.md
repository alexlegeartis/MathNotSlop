# Weak almost periodicity of positive mean-ergodic contractions on c₀ (2017)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

Every positive mean-ergodic contraction on the space of null sequences with the supremum norm is weakly almost periodic. A representation by a countable sub-Markov kernel divides its basis orbits into two classes: non-positive-recurrent states give weakly null orbits, while positive-recurrent states admit a fixed null sequence dominating their orbits. This answers a question of Gerlach and Glück concerning the role of the standard norm.

## The question

Let $c_0=c_0(\mathbb N)$ be the Banach lattice of null sequences with the supremum norm. A bounded operator $T$ is mean ergodic when the averages $N^{-1}\sum_{n=0}^{N-1}T^nx$ converge in norm for every $x$. It is weakly almost periodic when every orbit $\{T^nx:n\ge0\}$ is relatively weakly compact.

Gerlach and Glück constructed a positive power-bounded mean-ergodic operator on $c_0$ that is not weakly almost periodic. An equivalent lattice norm makes such an operator contractive. [Remark 2.6 of their 2017 preprint](https://arxiv.org/pdf/1709.02400v1#page=5), repeated in [Remark 2.7 of the 2018 revision](https://arxiv.org/pdf/1709.02400v2#page=5), asks:

> However, it is not known to the authors if such an operator exists on $c_0$ endowed with the $\infty$-norm.

We show that this is impossible.

**Theorem.** Every positive contraction on $c_0$ with its supremum norm that is mean ergodic is weakly almost periodic.

## Proof

Let $e_j$ denote the $j$th unit vector and let

$$
P=\operatorname{s-lim}_{N\to\infty}\frac1N\sum_{n=0}^{N-1}T^n.
$$

This is a positive projection satisfying $TP=PT=P$: the averages are positive contractions, and multiplying them by $T$ changes them by $(T^N-I)/N$, which tends to zero in operator norm.

Set $q_{ij}=(Te_j)_i$. These entries are nonnegative, and applying $T$ to the sum of any initial segment of the unit vectors gives $\sum_jq_{ij}\le1$. By norm approximation by finite truncations, $(Tx)_i=\sum_jq_{ij}x_j$ for every $x\in c_0$. This is the matrix representation already used in Section 2 of Gerlach and Glück; contractivity in the standard norm supplies the row-sum bound.

Add an absorbing cemetery state $\partial$ with $q_{i\partial}=1-\sum_jq_{ij}$. The resulting matrix $Q$ is stochastic, and induction using the row representation gives

$$
Q^n(i,j)=(T^ne_j)_i,\qquad i,j\in\mathbb N.
$$

We use the classical transition-limit theorem for countable Markov chains ([Norris 1997, Theorems 1.8.4–1.8.5](https://cape.fcfm.buap.mx/jdzf/cursos/procesos/libros/norris.pdf#page=62)). If $j$ is recurrent, its communicating class is closed. On that irreducible class of period $d$, the diagonal return probabilities along multiples of $d$ tend to $d/m_j$, where $m_j$ is the expected positive return time; all other diagonal probabilities vanish. When $m_j=\infty$ the limit is zero. For a transient state, the sum of diagonal return probabilities is finite, so those probabilities tend to zero as well.

If $j$ is not positive recurrent, these diagonal limits imply $Q^n(i,j)\to0$ for every $i$. Indeed, if $\tau_j$ is the first hitting time,

$$
Q^n(i,j)=\sum_{k=0}^n\Pr_i(\tau_j=k)Q^{n-k}(j,j).
$$

The first-hit probabilities are summable, and the diagonal probabilities are bounded and tend to zero. This argument includes reducible chains, inaccessible states, and absorption.

We distinguish two types of basis orbit.

*Non-positive-recurrent states.* For such a $j$, the coordinates of $T^ne_j$ tend to zero, and $\|T^ne_j\|_\infty\le1$. Since $c_0^*=\ell^1$, dominated convergence gives $T^ne_j\rightharpoonup0$. Its orbit is therefore relatively weakly compact.

*Positive-recurrent states.* Put $h=Pe_j$. Averaging the diagonal transition limit over all residues modulo the period gives $h_j=1/m_j>0$. Consequently $0\le e_j\le m_jh$, and positivity and $Th=h$ imply

$$
0\le T^ne_j\le m_jh\qquad(n\ge0).
$$

The interval $[0,m_jh]$ is norm compact in $c_0$: since $h$ is a null sequence, the coordinate tails of the interval are uniformly small; its finite-dimensional projections are bounded, and the interval is closed in $c_0$. Thus this orbit is relatively norm compact.

Finally take any $x\in c_0$ and sequence of orbit times $n_k$. By successive subsequence selections and diagonalization, pass to a subsequence on which $T^{n_k}e_j$ converges weakly for every $j$. For $x^{(r)}=\sum_{j\le r}x_je_j$, write $y_r$ for the weak limit of $T^{n_k}x^{(r)}$. Contractivity and weak lower semicontinuity of the norm yield

$$
\|y_r-y_s\|_\infty\le\|x^{(r)}-x^{(s)}\|_\infty.
$$

Hence $y_r$ converges in norm to some $y\in c_0$. For $a\in\ell^1$,

$$
\begin{aligned}
|\langle a,T^{n_k}x-y\rangle|
&\le \|a\|_1\bigl(\|x-x^{(r)}\|_\infty+\|y_r-y\|_\infty\bigr)\\
&\quad+|\langle a,T^{n_k}x^{(r)}-y_r\rangle|.
\end{aligned}
$$

First letting $k\to\infty$, then $r\to\infty$, proves weak convergence to $y$. The Eberlein–Šmulian theorem now gives relative weak compactness of every orbit. ∎

The same argument works on complex $c_0$: the basis and the majorants above are positive real sequences, and approximation by complex finite linear combinations is unchanged.

## Related work

The broader question for positive power-bounded operators appears in [Emel'yanov (2005), Section 1.4, Open Question 3](https://www.mathnet.ru/eng/vmj171); Gerlach and Glück's example already gives a negative answer. The present result concerns only contractions in the original supremum norm. The distinction matters because a positive power-bounded operator need not have a substochastic matrix in that norm.

[Komorník (1993), Proposition 1.4(i)](https://doi.org/10.1007/978-3-642-61232-9_2) and [Kornfeld and Lin (2000), Theorem 1.2](https://doi.org/10.4064/sm-138-3-225-240) proved weak almost periodicity for positive mean-ergodic contractions on $L^1$. These results do not directly transfer by taking adjoints: mean ergodicity on $c_0$ does not imply norm mean ergodicity of the adjoint on $\ell^1$. The left shift on $c_0$ and its right-shift adjoint on $\ell^1$ illustrate this distinction. [Glück and Wolff (2019), Theorem 3.2.1](https://arxiv.org/pdf/1802.05364#page=10) show that powers of positive mean-ergodic operators on suitable ordered spaces with weakly compact order intervals remain mean ergodic; this is a different conclusion. In our proof the classical transition theorem is combined with the mean projection to obtain compact domination in $c_0$, preventing coordinate limits of positive-recurrent basis orbits from escaping into $\ell^\infty\setminus c_0$.

## AI Usage

OpenAI Dot developed the proof and exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original question, mathematical proof and related literature.

## References

See [refs.bib](refs.bib).
