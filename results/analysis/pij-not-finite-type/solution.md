# The PIJ Property Does Not Imply Finite Type

**Alexey Kravatskiy · OpenSmallProblems · 15 December 2026**

[PDF](note.pdf) · [LaTeX](note.tex)

## Abstract

We answer a question of Janvresse and de la Rue. The signed differences of consecutive fair bits form a process whose support is not of finite type. Erasing the signs recovers an independent sequence of fair bits, which gives a pairwise independent joining by a local rule.

## The question

A stationary finite-alphabet process has the **PIJ property** if three copies $U,V,Z$ can be joined in a stationary, pairwise independent triple with $Z_0$ a continuous function of $(U,V)$ [1, Definition 1.6]. Equivalently, a fixed finite window of $U,V$ determines each corresponding symbol of $Z$. In [§4](https://arxiv.org/pdf/0704.3358v2#page=10), Janvresse and de la Rue ask whether the support must be a subshift of finite type.

**Theorem.** There is a mixing process on three symbols with the PIJ property whose support is not a subshift of finite type.

## Proof

Let $\nu$ be the law of independent fair bits indexed by $\mathbb Z$. Write $\oplus$ for coordinatewise addition modulo two. Define two sliding block codes by

$$
\pi(x)_i=x_{i+1}-x_i,\qquad \psi(u)_i=|u_i|,
$$

where the subtraction is in $\mathbb Z$. The law $\mu=\pi_*\nu$ on $\{-1,0,1\}^{\mathbb Z}$ is stationary and mixing: blocks separated by at least one intervening site use disjoint input bits.

We have $\psi(\pi(x))_i=x_i\oplus x_{i+1}$. Each word of length $m$ in these unsigned differences has exactly two preimages of length $m+1$, since the initial bit determines the rest. Its probability is $2^{-m}$, so $\psi_*\mu=\nu$.

Take $U,V$ independent with law $\mu$ and set

$$
Z=\pi\big(\psi(U)\oplus\psi(V)\big).
$$

Conditional on $U$, adding the fixed sequence $\psi(U)$ to the fair bits $\psi(V)$ preserves $\nu$. Thus $Z$ has conditional law $\mu$ given $U$, and by symmetry also given $V$. The three processes are pairwise independent. The joint law is stationary since the codes commute with the shift, and $Z_i$ uses only sites $i,i+1$ of the inputs.

A finite word occurs with positive $\mu$-probability exactly when its nonzero signs alternate: successive changes of a bit alternate in direction, and any such word is realized by choosing the appropriate initial bit and following its increments. For every $k\ge0$ the word $(+1)\,0^k\,(+1)$ is forbidden, but each proper contiguous subword occurs. No finite list of forbidden words detects two such signs in an otherwise zero sequence when $k$ exceeds every length on the list. □

## Scope

The stronger property PIJ\* requires that $U_0$ also be continuously recoverable from $(V,Z)$. By [Theorem 4.2](https://arxiv.org/pdf/0704.3358v2#page=11) it implies finite type, so the two properties differ. Our example is itself a continuous factor of the fair Bernoulli shift via $\pi$, consistent with the continuous-coding conjecture in [§5](https://arxiv.org/pdf/0704.3358v2#page=12).

**AI usage.** OpenAI Dot developed the example and drafted this note.

## Reference

[1] É. Janvresse and T. de la Rue. [A class of pairwise-independent joinings](https://doi.org/10.1017/S0143385707000958). *Ergodic Theory Dynam. Systems* **28** (2008), 1545–1557. [Preprint (2007), §4, pp. 10–11](https://arxiv.org/pdf/0704.3358v2#page=10).
