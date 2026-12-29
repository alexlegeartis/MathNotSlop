# Arbitrarily small periodic homeomorphisms on a non-pseudo-arc

Alexey Kravatskiy

Research led by OpenAI Dot.

## Statement

[Toledo (1986), Question 3.7, p. 566](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/7DE3DE95D74B21B29FF5E5D734079202/S0008414X00008609a.pdf/small_compact_actions_on_chainable_continua.pdf#page=4) asks whether arbitrarily small periodic homeomorphisms of every finite order characterize the pseudo-arc among indecomposable tree-like continua.

**Theorem.** There is an indecomposable tree-like continuum $X$ containing an arc such that for every finite group $H$ and every $\varepsilon>0$, $H$ acts faithfully on $X$ by homeomorphisms satisfying $\sup_{x\in X}d(h(x),x)<\varepsilon$, for any fixed compatible metric $d$ on $X$.

This gives a negative answer to Toledo's Question 3.7. The distinct chainable-continuum Question 4.14 is not addressed.

## Construction

Take nontrivial finite groups $H_1,H_2,\ldots$ so that each nontrivial finite group occurs up to isomorphism infinitely often, and let $G_k=\prod_{j=1}^k H_j$, with identity $1_k$. Write $q_k:G_{k+1}\to G_k$ for truncation.

Let $T_k$ be the finite star with an arm of length one for each $g\in G_k$. Denote its points by $[g,t]$, $0\le t\le1$, where all $[g,0]$ agree. The group acts faithfully by the isometries $a\cdot[g,t]=[ag,t]$.

Choose a path $w_k:[0,1]\to T_k$ such that


$$
w_k(t)=[1_k,t]\quad(0\le t\le 1/4),\qquad
 w_k([0,1/2])=w_k([1/2,1])=T_k.
$$


To do so, first follow the identity arm, return to the center, traverse every arm out and back before the midpoint, and repeat the complete traversal in the second half. The path is piecewise linear and starts at the center. Set


$$
f_k([g,t])=q_k(g)\cdot w_k(t).
$$


The shared center makes this a well-defined continuous bonding map. The first and second halves of each arm separately map onto $T_k$, and


$$
f_k(a\cdot x)=q_k(a)\cdot f_k(x).
$$



Let $X=\lim_{\longleftarrow} (T_k,f_k)$. As the bonding maps are onto, $X$ is a nonempty compact connected metric space, all coordinate projections $p_k$ are onto, and $X$ is tree-like. With $d_k$ the path metric on $T_k$, use


$$
d(x,y)=\sum_{k\ge1}2^{-k}d_k(x_k,y_k).
$$


Agreement up to stage $l$ implies distance at most $2^{1-l}$.

## Indecomposability

Suppose a subcontinuum $C\subseteq X$ has nonempty interior. A basic cylinder $p_l^{-1}(U)$, where $U\subseteq T_l$ is nonempty and open, lies in $C$; finite coordinate conditions pull back to one sufficiently late stage.

Fix $m>l$. Choose $u\in U$ and $v\in T_{m-1}$ mapping to $u$ under the composed bonding map (the identity if $m=l+1$). Since each second half-arm maps onto $T_{m-1}$, each arm $g$ of $T_m$ contains $[g,t_g]$ with $t_g\ge1/2$ and $f_{m-1}([g,t_g])=v$. Every such point lifts to $X$, hence to the cylinder inside $C$. It follows that $p_m(C)$ contains a point in the second half of each arm.

The star has at least two arms. A connected subset of a tree contains the unique arc joining any two of its points. Thus $p_m(C)$ contains the initial half of each arm, implying $p_{m-1}(C)=T_{m-1}$ by the first-half surjectivity. Since $m>l$ was arbitrary, all coordinate projections are full, including the earlier ones by composition. The closed set $C$ is therefore all of $X$ by the cylinder basis.

Every proper subcontinuum is nowhere dense. Baire's theorem forbids a decomposition of $X$ into two such continua, so $X$ is indecomposable.

## Arcs and faithful small actions

Write $G=\prod_{j\ge1}H_j$ and $g|_k=(g_1,\ldots,g_k)$. For fixed $g\in G$, the map $t\mapsto([g|_k,t])_{k\ge1}$ on $0\le t\le1/4$ gives a compatible thread and embeds an arc. Distinct $g$ give arcs intersecting only in the common zero thread. Three such arcs form a simple triod. Thus $X$ is neither the pseudo-arc nor chainable.

The action of $a\in G$ is


$$
(A_a(x))_k=(a|_k)\cdot x_k.
$$


Equivariance of $f_k$ ensures compatibility, and coordinate continuity gives a continuous group action with inverse homeomorphisms $A_{a^{-1}}$. Faithfulness follows because a nonidentity $a$ has a nonidentity prefix moving an arm endpoint, and every stage point lifts to $X$.

Choose $l$ so $2^{1-l}<\varepsilon$, then $j>l$ with $H_j\cong H$. Embed $H$ in the $j$-th factor, acting trivially in other factors. The action is faithful and fixes the first $l$ coordinates, hence every element is uniformly less than $\varepsilon$ from the identity. Compactness makes this property independent of the compatible metric. Choosing a generator of a cyclic group of order $n$ supplies a homeomorphism of exact order $n$.

## Earlier results

- [Lewis, Homeomorphism groups and homogeneous continua (1981), pp. 335–337](https://topology.nipissingu.ca/tp/reprints/v06/tp06211.pdf#page=3) uses an equivariant inverse sequence of stars for inverse-limit actions of a fixed finite number of cyclic factors.
- [Lewis, Periodic homeomorphisms of chainable continua (1983), p. 83](https://doi.org/10.4064/fm-117-1-81-84) constructs chainable indecomposable examples with individual prescribed periods and describes a modification admitting all periods on one non-hereditarily indecomposable chainable continuum. Arbitrary smallness of each prescribed period is not asserted there.
- [Toledo (1986), Lemma 4.2 and Theorems 4.12–4.13](https://doi.org/10.4153/CJM-1986-028-8) gives the small-tail mechanism, uses compatible arcs, and constructs a chainable non-pseudo-arc with arbitrarily small involutions. The theorem here obtains arbitrarily small simultaneous finite-group actions in the broader tree-like class, with a direct proof of global indecomposability.
- [Toledo (1984)](https://doi.org/10.1090/S0002-9947-1984-0728704-7) studies inducible periodic homeomorphisms on tree-like continua. [Lewis (1984)](https://topology.nipissingu.ca/tp/reprints/v09/tp09211.pdf#page=7) and [Lewis (1985)](https://www.math.uh.edu/~hjm/vol11-2.html) concern actions on the pseudo-arc; the 1985 full article is restricted, and its published mathematical review corroborates this scope. [Banič et al. (2026), p. 4](https://arxiv.org/pdf/2611.11671v1#page=4) explicitly credits Toledo's arc-preservation method in a different inverse-limit construction.

Only Question 3.7 is counted; the all-finite-group strengthening is part of the same proof.

## AI Reviewers

The note was independently reviewed.
