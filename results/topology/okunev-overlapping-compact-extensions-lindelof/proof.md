# Lindelöf function spaces under overlapping compact extensions (2009)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## Abstract

Let $X$ be a dense subspace of a Tychonoff space $Y$, and suppose that $Y$ is the union of $X$ and countably many compact metrizable subspaces of countable character. If $C_p(X)$ is Lindelöf, then $C_p(Y)$ is Lindelöf. More generally, the Lindelöf number does not increase. The compact subspaces need not be disjoint from $X$ or from one another. A simultaneous compatibility condition on restrictions to these subspaces answers Question 3.2 of Okunev (2009).

## Original question

All spaces are Tychonoff, and $C_p(X)$ denotes the space of real-valued continuous functions on $X$ with the topology of pointwise convergence. The character $\chi(K,Y)$ of a subspace $K$ in $Y$ is the least cardinality of a family of open neighborhoods of $K$ such that every open neighborhood of $K$ contains a member of the family.

Buzyakova [2, Question 3.1] asked whether adjoining a point of countable character preserves the Lindelöf property of $C_p(X)$. Okunev answered this affirmatively [1, Theorem 1.4] and extended the result to adjoining a compact metrizable subspace disjoint from $X$ and of countable character in the enlarged space (Theorem 1.5). He then asked whether the disjointness hypothesis is necessary.

> Let $Y=X\cup K$, where $X$ is dense in $Y$, $K$ is compact metrizable, $\chi(K,Y)\leq\omega$, and $C_p(X)$ is Lindelöf. Must $C_p(Y)$ be Lindelöf?
>
> [Okunev (2009), Question 3.2, p. 635](https://cmuc.karlin.mff.cuni.cz/pdf/cmuc0904/okunevol.pdf#page=7).

The original paper obtains an affirmative answer under the additional assumptions that $X\setminus K$ is dense in $Y$ and $C_p(X)^\omega$ is Lindelöf. Neither is needed below.

## The extension theorem

Write $l(Z)$ for the Lindelöf number, taken to be an infinite cardinal: every open cover of $Z$ has a subcover of cardinality at most $l(Z)$.

**Theorem.** Let $X$ be dense in $Y$, and let

$$
Y=X\cup\bigcup_{n\geq1}K_n,
$$

where every $K_n$ is compact metrizable and has countable character in $Y$. Then $l(C_p(Y))\leq l(C_p(X))$. If $Y\ne X$, then $C_p(Y)$ is a continuous image of a closed subspace of $C_p(X)\times\omega^\omega$, where $\omega^\omega$ is the Baire space.

**Proof.** The result is immediate if $Y=X$. Discard empty compact sets and repeat a finite nonempty family if necessary.

### The Baire factor

Take $z\in Y\setminus X$ and $K_n$ containing $z$. The countable outer neighborhood base of $K_n$ has intersection $K_n$, because $K_n$ is closed. Since $K_n$ is metrizable, its singleton $\{z\}$ is a relative $G_\delta$. Lifting the relative open sets to $Y$ and intersecting with the outer neighborhood base gives a $G_\delta$ singleton in $Y$. Complete regularity then gives a continuous function $q:Y\to[0,1]$ with $q^{-1}(0)=\{z\}$: if $\{z\}=\bigcap_i V_i$ with $V_i$ open, sum functions vanishing at $z$ and equal to one on $Y\setminus V_i$, with positive summable weights. Since $X$ is dense, $1/q|_X$ is continuous and unbounded. Hence $X$ is not pseudocompact.

By Okunev's Proposition 1.1 [1, p. 630], $C_p(X)\times\omega^\omega$ embeds as a closed subspace of $C_p(X)$, so

$$
l(C_p(X)\times\omega^\omega)\leq l(C_p(X)). \tag{1}
$$

In brief, an unbounded continuous real function gives a locally finite disjoint family of nonempty open sets $U_i\subset X$. Choose $x_i\in U_i$ and continuous functions $\varphi_i$ vanishing outside $U_i$, with $\varphi_i(x_i)=1$. Restriction to the closed discrete set $D=\{x_i:i\geq1\}$ has the continuous linear right inverse $a\mapsto\sum_i a(x_i)\varphi_i$ from $\mathbb R^D$ to $C_p(X)$. The sum is locally finite. The resulting product decomposition gives $C_p(X)\cong C_p(X)\times\mathbb R^\omega$; the integer-coordinate copy of $\omega^\omega$ is closed in $\mathbb R^\omega$.

### Compatible restrictions

For every $n$, choose a continuous linear extender $T_n:C_p(K_n)\to C_p(Y)$ satisfying $T_n(h)|_{K_n}=h$. This compact-metrizable-subspace extension fact is used in Okunev's Theorem 1.5 and attributed there to Arhangel'skii [1, p. 631]; see also van Mill [3, Proposition 6.6.5]. One construction uses countably many ambient continuous $[0,1]$-valued functions separating the points of $K_n$. They define a continuous map into the Hilbert cube which embeds $K_n$. Apply the Dugundji extension theorem [4] on the closed embedded copy of $K_n$ and pull back. The extender is pointwise continuous because at each point its evaluation depends on only finitely many evaluations on $K_n$.

Choose a countable open neighborhood base $(U_{n,m})_{m\geq1}$ of each $K_n$ in $Y$. Set

$$
W=C_p(X)\times\prod_{n\geq1} C_p(K_n).
$$

For $w=(g,(h_n)_n)\in W$, impose the conditions

$$
\forall n,j\geq1\ \exists m\geq1\ \forall x\in X\cap U_{n,m}:
\quad |g(x)-T_n(h_n)(x)|\leq 1/j. \tag{2}
$$

For fixed $n,j,m$, write $F_{n,j,m}$ for the closed subset of $W$ defined by the last inequality for every $x\in X\cap U_{n,m}$. It is closed by continuity of point evaluations and of the extenders. The set $P$ of tuples satisfying (2) is thus

$$
P=\bigcap_{n,j\geq1}\ \bigcup_{m\geq1}F_{n,j,m}.
$$

We claim that $P$ is exactly the image of the restriction embedding

$$
\Gamma:C_p(Y)\longrightarrow W,\qquad
f\longmapsto(f|_X,(f|_{K_n})_n).
$$

This map is an embedding because the subspaces cover $Y$, so all point evaluations on $Y$ occur among the coordinates.

For $f\in C_p(Y)$, the continuous difference $f-T_n(f|_{K_n})$ vanishes on $K_n$. The open set where its absolute value is less than $1/j$ contains a neighborhood $U_{n,m}$. Thus $\Gamma(f)\in P$.

Conversely, suppose $(g,(h_n)_n)\in P$. For $y\in K_n$, condition (2) and continuity of $T_n(h_n)$ at $y$ show that

$$
\lim_{X\ni x\to y}g(x)=h_n(y)
$$

in the neighborhood sense: given $\varepsilon>0$, take $1/j<\varepsilon/2$, the corresponding $U_{n,m}$, and intersect with a neighborhood on which $T_n(h_n)$ differs from $h_n(y)$ by less than $\varepsilon/2$. The limit is unique by density of $X$. At $y\in X$, continuity of $g$ gives this same neighborhood limit $g(y)$. Therefore these values agree on all overlaps and define $f:Y\to\mathbb R$ with restrictions $g$ and $h_n$.

To check continuity at $y\in Y$, take an open neighborhood $V$ of $y$ on which $|g(x)-f(y)|<\varepsilon/2$ for $x\in X\cap V$. For every $y'\in V$, $f(y')$ is the neighborhood limit of $g$ along $X$ at $y'$. Density of $X$ and the closed interval bound imply $|f(y')-f(y)|\leq\varepsilon/2<\varepsilon$. This proves continuity, without any local-finiteness assumption on the compact sets. Consequently $\Gamma(C_p(Y))=P$.

### Closed representation

Each $C(K_n)$ with its supremum norm is separable and complete. Their countable product is a nonempty Polish space, hence a continuous image of $\omega^\omega$. The identity maps from the norm topologies to the pointwise topologies give a continuous surjection $\theta:\omega^\omega\to\prod_n C_p(K_n)$.

Enumerate the pairs $(n,j)$ of positive integers by $\mathbb N$, writing $\langle n,j\rangle$ for the index. The set

$$
S=\{(g,a,b)\in C_p(X)\times\omega^\omega\times\omega^\omega:
 (g,\theta(a))\in F_{n,j,b(\langle n,j\rangle)+1}
 \text{ for all }n,j\}
$$

is closed. Indeed, for each fixed $n,j$, specifying the coordinate of $b$ is a clopen condition and the relevant $F_{n,j,m}$ is closed. The continuous map $(g,a,b)\mapsto(g,\theta(a))$ sends $S$ onto $P$, since $b$ records the witnesses in (2). This is the same closed-witness method used by Okunev in Corollary 1.3, now for all overlapping pieces at once. Composing with $\Gamma^{-1}$ and using $\omega^\omega\times\omega^\omega\cong\omega^\omega$ proves the asserted representation. Inequality (1) and monotonicity of the Lindelöf number under continuous images and closed subspaces finish the proof. $\square$

For one compact $K$, the theorem answers Question 3.2 affirmatively. The argument extends Okunev's Baire-factor, extender and closed-set methods (Proposition 1.1, Corollaries 1.2–1.3, and Theorems 1.4–1.5). In particular, the extension does not require the extra hypotheses of his partial answer. The later work of Hernández-Hernández, Ramírez-Chávez and Rojas-Hernández [5, Section 5] applies related tools to Alexandroff doubles and specific Fréchet-filter one-point extensions; its Problems 7.4 and 7.6 have different scopes. The published abstract of Leiderman and Tkachenko [6] concerns local properties of one-point extensions, rather than overlapping compact extensions of function spaces. No assertion about the other open questions in Okunev's paper is made here.

## AI Usage

OpenAI Dot led the research and preparation of the proof.

## AI Reviewers

A separate OpenAI Dot reviewer checked the mathematical proof, original question and scope of earlier results.

## References

1. O. Okunev. On the Lindelöf property of spaces of continuous functions over a Tychonoff space and its subspaces. *Commentationes Mathematicae Universitatis Carolinae*, 50(4):629–635, 2009. [Publisher PDF](https://cmuc.karlin.mff.cuni.cz/pdf/cmuc0904/okunevol.pdf), [DML-CZ](https://dml.cz/manakin/handle/10338.dmlcz/137452).
2. R. Z. Buzyakova. How sensitive is $C_p(X,Y)$ to changes in $X$ and/or $Y$? *Commentationes Mathematicae Universitatis Carolinae*, 49(4):657–665, 2008. [Publisher PDF](https://cmuc.karlin.mff.cuni.cz/pdf/cmuc0804/buzyakrz.pdf).
3. J. van Mill. *The Infinite-Dimensional Topology of Function Spaces*. North-Holland Mathematical Library, vol. 64, North-Holland, 2001. [Author's book page](https://staff.fnwi.uva.nl/j.vanmill/books/book2.html).
4. J. Dugundji. An extension of Tietze's theorem. *Pacific Journal of Mathematics*, 1(3):353–367, 1951. [DOI](https://doi.org/10.2140/pjm.1951.1.353).
5. F. Hernández-Hernández, J. B. Ramírez-Chávez, and R. Rojas-Hernández. The space $C_p(X)$ admits a dense exponentially separable subspace when $X$ is metrizable. *Topology and its Applications*, 370:109434, 2025. [DOI](https://doi.org/10.1016/j.topol.2025.109434), [Author-hosted PDF](https://computo.fismat.umich.mx/~fhernandez/Papers/exponentially_separable.pdf).
6. A. Leiderman and M. Tkachenko. Some properties of one-point extensions. *Topology Proceedings*, 59:195–208, 2022. [Published first page](https://topology.nipissingu.ca/tp/reprints/v59/tp59013p1.pdf).
