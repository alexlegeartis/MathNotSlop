# A partition into expansive subsets meeting every nondegenerate subcontinuum (1993)

Alexey Kravatskiy

Research led by OpenAI Dot.

## Question and theorem

Hisao Kato, [*Continuum-wise expansive homeomorphisms*](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/F02A49763774FD619C6ECC2CDB403DED/S0008414X00015364a.pdf/continuumwise_expansive_homeomorphisms.pdf#page=22), Canadian Journal of Mathematics 45 (1993), 576–598, [DOI:10.4153/CJM-1993-030-4](https://doi.org/10.4153/CJM-1993-030-4), Question 5, p. 597, asks whether every continuum-wise expansive homeomorphism of a continuum has an expansive subset meeting each nondegenerate subcontinuum in at least two points.

Let $(X,d)$ be a nondegenerate compact connected metric space, $f:X\to X$ a homeomorphism, and $\mathfrak c=2^{\aleph_0}$. Continuum-wise expansiveness means that some $c_0>0$ satisfies $\operatorname{diam}f^n(Y)>c_0$ for some $n\in\mathbb Z$, for each nondegenerate subcontinuum $Y\subseteq X$.

**Theorem.** If $f$ is continuum-wise expansive, there are $\varepsilon>0$ and a partition $X=\bigsqcup_{\xi<\mathfrak c}D_\xi$ such that:

1. For distinct $x,y\in D_\xi$, some $n\in\mathbb Z$ satisfies $d(f^n(x),f^n(y))>\varepsilon$, with $\varepsilon$ independent of $\xi$.
2. For every nondegenerate subcontinuum $Y$ and every $\xi$, $|D_\xi\cap Y|=\mathfrak c$.

In particular, any one piece answers Question 5.

## Proof

By [Kato, Theorem 4.6, p. 587](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/F02A49763774FD619C6ECC2CDB403DED/S0008414X00015364a.pdf/continuumwise_expansive_homeomorphisms.pdf#page=12), there exists $\tau>0$, independent of $Y$, such that for every nondegenerate subcontinuum $Y\subseteq X$ there is a Cantor set $C_Y\subseteq Y$ on which either $f$ or $f^{-1}$ is positively expansive with constant $\tau$. Fix one such $C_Y$ for each $Y$.

Define the orbit metric


$$
\rho(x,y)=\sup_{n\in\mathbb Z}d(f^n(x),f^n(y)).
$$


It is finite by compactness and is a metric since $n=0$ is included in the supremum. We do not assume that it induces the original topology. Each $C_Y$ is $\tau$-separated in $\rho$. Set $\varepsilon=\tau/3$. A closed $\rho$-ball of radius $\varepsilon$ centered at any point meets each $C_Y$ at most once: otherwise two distinct points of $C_Y$ have distance at most $2\varepsilon<\tau$.

Since $X$ is second countable, it has at most $\mathfrak c$ points and at most $\mathfrak c$ open subsets. The family $\mathcal Y$ of nondegenerate subcontinua therefore has cardinality at most $\mathfrak c$. Every $C_Y$ has cardinality $\mathfrak c$, and $C_X\subseteq X$ shows $|X|=\mathfrak c$.

Identify $\mathfrak c$ with its initial ordinal and well-order the disjoint union of tasks


$$
(\mathfrak c\times\mathcal Y\times\mathfrak c)\ \sqcup\ X
$$


in order type $\mathfrak c$. A triple $(\xi,Y,\eta)$ is a requirement to give a previously uncolored point of $Y$ color $\xi$; the third coordinate repeats this requirement $\mathfrak c$ times. A point task $x\in X$ requires $x$ to receive a color.

Perform transfinite recursion, assigning at most one new point per stage, never changing a color. Maintain the invariant that distinct same-color points have $\rho$-distance greater than $\varepsilon$. At a limit stage take the union of earlier assignments. Before any stage $\alpha<\mathfrak c$, the set $S_\alpha$ of already colored points satisfies $|S_\alpha|\le|\alpha|<\mathfrak c$.

- For a triple task $(\xi,Y,\eta)$, exclude from $C_Y$ the previously colored points and every closed $\varepsilon$-ball in $\rho$ centered at an earlier point of color $\xi$. By the ball bound, at most $2|S_\alpha|<\mathfrak c$ points are excluded. Assign one remaining point color $\xi$.
- For a point task $x$, do nothing if $x$ already has a color. Otherwise use a color not yet assigned to any point, which is possible because there are fewer than $\mathfrak c$ earlier assignments.

Both operations preserve the invariant. At the end let $D_\xi$ be the points of color $\xi$. The point tasks ensure an actual partition of all of $X$. For each pair $(\xi,Y)$, its $\mathfrak c$ triple tasks have supplied distinct points in $D_\xi\cap C_Y$, proving $|D_\xi\cap Y|=\mathfrak c$. For same-color distinct points, $\rho(x,y)>\varepsilon$ gives the claimed integer $n$ by the definition of the supremum.

This proof works in ZFC, with no regularity assumption on $\mathfrak c$. The pieces need not be invariant, closed, or measurable; no assertion of one-sided expansiveness is made.

## Earlier work

Kato [Theorems 4.5–4.6](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/F02A49763774FD619C6ECC2CDB403DED/S0008414X00015364a.pdf/continuumwise_expansive_homeomorphisms.pdf#page=12) already proves local expansive-subset and uniform Cantor-set results. The additional contribution is global simultaneous selection with uniform separation between points from different subcontinua, followed by completion to a partition. The transfinite recursion is analogous to classical Bernstein partitions. For related constrained partitions, see Kraszewski, Rałowski, Szczepaniak and Żeberski, [*Bernstein sets and $\kappa$-coverings*, arXiv:1009.0818](https://arxiv.org/abs/1009.0818). For different independence properties in dynamics, see Kato (1993), [DOI:10.4064/fm-143-2-153-165](https://doi.org/10.4064/fm-143-2-153-165), Kato (1996), [DOI:10.2140/pjm.1996.175.93](https://doi.org/10.2140/pjm.1996.175.93), and Lipham (2026), [arXiv:2612.11424](https://arxiv.org/abs/2612.11424), whose result on non-Suslinian continua relates to other questions of Kato.

## AI Usage

OpenAI Dot developed the proof and prepared the mathematical exposition.

## AI Reviewers

An independent OpenAI Dot agent checked the complete proof, the exact primary question and theorem, and a scoped literature search.
