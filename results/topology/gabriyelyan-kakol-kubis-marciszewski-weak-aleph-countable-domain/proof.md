# Weak compact-open function spaces over countable domains (2014)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## Abstract

We construct a countable zero-dimensional Tychonoff space $X$, with only one nonisolated point, whose compact-open function space is not an $\aleph$-space in its weak topology. This answers a question of Gabriyelyan, Kąkol, Kubiś and Marciszewski. More generally, for a countable Tychonoff space with at most one nonisolated point, $C_c(X)$ is weakly an $\aleph$-space if and only if $X$ is an $\aleph_0$-space. The obstruction uses compact families of weighted point indicators and the classical binary gap.

## Original question

In the introduction of their [2014 preprint, p. 2](https://arxiv.org/pdf/1412.1748v1#page=2), published in [2015, p. 1184](https://doi.org/10.1016/j.jmaa.2015.07.037), Gabriyelyan, Kąkol, Kubiś and Marciszewski ask:

> Is $C_c(X)$ a weakly $\aleph$-space for any countable Tychonoff space $X$?

Here $C_c(X)$ is the space of all continuous real-valued functions on $X$ with the compact-open topology, often denoted $C_k(X)$, not the space of compactly supported functions. Set $E=C_c(X)$ and $E_w=(E,\sigma(E,E'))$, where $E'$ is the continuous dual. A family $\mathcal N$ of subsets of a space $Y$ is a $k$-network if for every compact $K$ contained in an open set $U$ there is a finite $\mathcal F\subset\mathcal N$ with $K\subset\bigcup\mathcal F\subset U$. An $\aleph$-space is a regular space with a $\sigma$-locally finite $k$-network, and an $\aleph_0$-space is a regular space with a countable $k$-network.

The source proves in Theorem 7.2 that $E_w$ is an $\aleph_0$-space whenever $X$ is a countable $\aleph_0$-space. We prove that the unrestricted introductory question has a negative answer. Our accompanying equivalence for one-nonisolated-point spaces establishes a special case, not the general assertion of Conjecture 7.3 in the preprint (Conjecture 7.4 in the journal). The converse question about arbitrary domains, Question 6.9, is also not addressed.

**Theorem.** There is a countable zero-dimensional Tychonoff space $X$ with exactly one nonisolated point for which $E_w$ is not an $\aleph$-space. Moreover, for every countable Tychonoff space $X$ with at most one nonisolated point, the following are equivalent:

1. $E_w$ is an $\aleph$-space;
2. $E_w$ is an $\aleph_0$-space;
3. $X$ is an $\aleph_0$-space.

## Transferring a network to the domain

The discrete case has (3) automatically. Otherwise write $X=D\cup\{p\}$, where $D$ is a countably infinite set of isolated points and $p$ is nonisolated. Since $X$ is Tychonoff, it is $T_1$. Let

$$
\mathcal I=\{A\subset D:p\notin\overline A^X\},\qquad
\mathcal I^\perp=\{B\subset D:|A\cap B|<\infty\text{ for all }A\in\mathcal I\}.
$$

The family $\mathcal I$ is a proper ideal containing the finite sets. The neighborhoods of $p$ are precisely $\{p\}\cup(D\setminus A)$, $A\in\mathcal I$. Each is open, as every point other than $p$ is isolated. The one-point filter description of such spaces is classical ([Dobrowolski–Marciszewski, Section 3](https://doi.org/10.4064/fm-148-1-35-62)).

A compact subset not containing $p$ is finite, because it is discrete. A set $\{p\}\cup B$ is compact if and only if $B\in\mathcal I^\perp$: a neighborhood of $p$ and the singletons outside it form an open cover, and conversely every open cover contains a neighborhood of $p$ covering all but finitely many of $B$. In particular, a compact subset of $X$ meets any $A\in\mathcal I$ in only finitely many points.

Fix a bijection $e:D\to\{1,2,\ldots\}$ and set

$$
u_d=2^{e(d)}\mathbf 1_{\{d\}},\qquad S=\{0\}\cup\{u_d:d\in D\}\subset E_w.
$$

Every singleton $\{d\}$ is clopen, so each $u_d$ belongs to $C(X)$. If $A\in\mathcal I$, then

$$
P_A=\{0\}\cup\{u_d:d\in A\}
$$

is compact even in the compact-open topology. Indeed, each compact subset of $X$ meets $A$ only finitely, so all but finitely many of these spikes vanish on it. The same holds for any finite union of compact sets, and consequently every compact-open neighborhood of zero contains all but finitely many members of $P_A$. Thus $P_A$ is also weakly compact.

For every $B\in\mathcal I^\perp$ the linear functional

$$
\lambda_B(f)=\sum_{d\in B}2^{-e(d)}f(d)
$$

is well-defined and continuous on $E$: the series is absolutely convergent with

$$
|\lambda_B(f)|\le \sup_{x\in\{p\}\cup B}|f(x)|,
$$

because $\{p\}\cup B$ is compact and the sum of all the weights is one. On $S$ it takes the value $1$ at $u_d$ for $d\in B$ and $0$ at the other spikes and at zero. Therefore

$$
W_B=\{f\in E_w:|\lambda_B(f)|<1/2\},\qquad
W_B\cap S=\{0\}\cup\{u_d:d\notin B\}.
$$

Suppose (1) holds. Restrict its $\sigma$-locally finite $k$-network to the countable subspace $S$. The restriction is still a $\sigma$-locally finite $k$-network, and every locally finite family of nonempty subsets of a countable space is countable: each point belongs to finitely many members. After discarding empty sets and duplicates, this gives a countable $k$-network $\mathcal N$ on $S$. Let $\mathcal C$ be its countable family of finite unions.

If $A\in\mathcal I$ and $B\in\mathcal I^\perp$ are disjoint, then $P_A\subset W_B\cap S$. Some $C\in\mathcal C$ satisfies

$$
P_A\subset C\subset W_B\cap S.
$$

Consequently $T_C=\{d\in D:u_d\in C\}$ contains $A$ and is disjoint from $B$. The countably many sets $T_C$ thus separate every such disjoint pair, with literal inclusion and disjointness.

It follows that

$$
\{\{d\}:d\in D\}\ \cup\
\{\{p\}\cup(D\setminus T_C):C\in\mathcal C\}
$$

is a countable $k$-network for $X$. To see this, let $K\subset U$ with $K$ compact and $U$ open. If $p\notin K$, the finitely many singletons of $K$ suffice. If $p\in K$, take $A=X\setminus U\in\mathcal I$ and $B=K\setminus\{p\}\in\mathcal I^\perp$. They are disjoint, so a separator gives $K\subset\{p\}\cup(D\setminus T_C)\subset U$. This proves (3). The implication (3)$\Rightarrow$(2) is Theorem 7.2 of [Gabriyelyan et al.](https://arxiv.org/pdf/1412.1748v1#page=14), and (2)$\Rightarrow$(1) is immediate.

## A countable counterexample

Let $D=2^{<\omega}$ be the tree of finite binary words, including the empty word. For $x\in2^\omega$ define

$$
A_x=\{x|_n:x(n)=0\},\qquad B_x=\{x|_n:x(n)=1\},
$$

where $x|_n$ is the prefix of length $n$ and $n$ begins at zero. We have $A_x\cap B_x=\varnothing$ and $|A_x\cap B_y|\le1$ for every $x,y$: a common prefix followed by different bits can occur only at the first divergence. This is the binary branch construction of [Avilés–Todorčević (2011), Section 3.1, Theorem 6](https://doi.org/10.4064/fm213-1-2); their result is stronger, since it rules out weak countable separation even modulo finite sets.

Let $\mathcal I$ be the ideal generated by the $A_x$ and the finite sets. It is proper because the infinite antichain $\{0^n1:n\ge0\}$ meets each branch at most once and cannot be covered by finitely many branches and a finite set. Every $B_x$ belongs to $\mathcal I^\perp$. Equip $X=D\cup\{p\}$ with the isolated points $D$ and the neighborhoods $\{p\}\cup(D\setminus A)$, $A\in\mathcal I$. Since finite sets belong to $\mathcal I$ and $\mathcal I$ is proper, this is a $T_1$ space with exactly one nonisolated point. The given neighborhoods and isolated singletons are clopen, so it is zero-dimensional and Tychonoff.

No countable family of subsets of $D$ can separate all the pairs $(A_x,B_x)$. In fact, a subset $T\subset D$ containing $A_x$ and missing $B_x$ determines $x$ uniquely: beginning with the empty prefix, the next bit of $x$ is $0$ if the prefix belongs to $T$, and $1$ otherwise. Thus at most one branch corresponds to each separator, whereas $2^\omega$ is uncountable.

If $X$ had a countable $k$-network, taking its finite unions for the compact sets $\{p\}\cup B_x$ in the open sets $X\setminus A_x$ would yield a countable family of separators by complementation. This is impossible. By the equivalence already proved, $E_w$ is not an $\aleph$-space. $\square$

## Relation to earlier work

The filter topology itself and the binary gap are not new; the obstruction here is the transfer from weak $C_c(X)$ to separation of $\mathcal I$ and $\mathcal I^\perp$. [Ferrando, Gabriyelyan and Kąkol (2019), p. 755](https://doi.org/10.68381/jca26040) recall the Fréchet case of the original result and characterize countability in terms of other function-space properties. [Ferrando and Kąkol (2019), Theorem 2.3](https://doi.org/10.68381/jca26070) prove that all bounded sets in $C_k(X)$ are weakly metrizable if and only if $X$ is countable. This is consistent with our example: individual $P_A$ are compact, but the family $S$ of all spikes is unbounded, as an infinite $B_x$ gives a compact set on which their suprema are arbitrarily large. [Kąkol and Moll-López (2021)](https://doi.org/10.1007/s13398-021-01051-1) study the transfer of properties of bounded sets under weak homeomorphisms. The [Asplund characterization of Fabian, Kąkol and Leiderman (2026)](https://arxiv.org/abs/2609.23167v1) and the [weak-star dual hemicompactness theorem of Reznichenko (2026)](https://arxiv.org/abs/2610.24615v1) concern different properties.

## AI Usage

OpenAI Dot developed the proof and prepared the exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original question, the proof and relevant prior work, including the earlier binary gap.

## References

[Full bibliography](refs.bib).
