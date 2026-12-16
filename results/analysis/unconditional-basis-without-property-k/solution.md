# Failure of Property (K) with an Unconditional Basis and No $c_0$ (2016)

Alexey Kravatskiy  
Assisted by OpenAI Dot.  
Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

## Abstract

We construct a separable Banach space with a normalized $1$-unconditional basis, no isomorphic copy of $c_0$, and no property (K). The basis is indexed by finite lists of successive integer intervals. A norm that aggregates disjoint antichains in $\ell_2$ excludes $c_0$ while allowing one weakly null branch to test any proposed sequence of convex blocks. This answers Avilés and Rodríguez's Problem 2.18 in the negative.

## Original Question

A Banach space $X$ has Kwapień's property (K) if every weak\*-null sequence in $X^*$ has a convex block subsequence that converges to zero uniformly on each weakly compact subset of $X$. Avilés and Rodríguez asked whether an unconditional basis and the absence of an isomorphic copy of $c_0$ suffice. Their [Problem 2.18 (2016, first preprint, p. 11)](https://arxiv.org/pdf/1601.05825v1#page=11) reads:

> Let $X$ be a Banach space with unconditional basis not containing subspaces isomorphic to $c_0$. Does $X$ have property (K)?

## Construction and Proof

**Theorem.** There is a separable real Banach space with a normalized $1$-unconditional Schauder basis and no isomorphic copy of $c_0$ which fails property (K). The same construction works over the complex field.

**Proof.** Let $T$ consist of all nonempty finite lists $t=(I_1,\ldots,I_m)$ of nonempty finite intervals in $\mathbb N$ satisfying $\max I_j<\min I_{j+1}$ for $j<m$. Order $T$ by extension of lists and write $I(t)=I_m$. For $x\in c_{00}(T)$ define

$$
\|x\|=\sup_{\mathcal A}
\left(\sum_{A\in\mathcal A}\left(\sum_{t\in A}|x_t|\right)^2\right)^{1/2},
\tag{1}
$$

where $\mathcal A$ runs over finite families of pairwise disjoint finite antichains in $T$. The expressions on the right are seminorms, bounded by $\sum_t|x_t|$, and singletons separate points. Let $X$ be the completion. Suppressing coordinates cannot increase the norm, and multiplying coordinates by modulus-one scalars preserves it. Since $T$ is countable and finitely supported vectors are dense, the coordinate vectors $e_t$, in any enumeration, form a normalized $1$-unconditional Schauder basis.

For finitely supported $z_1,\ldots,z_m$ with pairwise disjoint supports,

$$
\left\|\sum_{j=1}^m z_j\right\|^2
       \geq \sum_{j=1}^m\|z_j\|^2.
\tag{2}
$$

Indeed, for each $j$ choose a family nearly attaining $\|z_j\|$ in (1), and restrict its members to the support of $z_j$. After dropping empty sets one can combine these families across all $j$, since their supports are disjoint. The squared contributions add; taking the families arbitrarily close to optimal gives (2).

Suppose $J:c_0\to X$ is an isomorphic embedding, and let $y_i=Ju_i$, where $(u_i)$ is the unit vector basis of $c_0$. Then $y_i$ is weakly null and $\inf_i\|y_i\|=a>0$. Fix summable numbers $0<\varepsilon_j<a/2$, and let $P_m$ project onto the first $m$ coordinates of $X$, with $P_0=0$. Successively choose $i_j$ and $m_j$, both strictly increasing, so that $\|P_{m_{j-1}}y_{i_j}\|<\varepsilon_j/2$ and $\|(1-P_{m_j})y_{i_j}\|<\varepsilon_j/2$. The first choice uses weak nullity and finite rank, and the second uses basis convergence. The disjointly supported vectors $z_j=(P_{m_j}-P_{m_{j-1}})y_{i_j}$ have norm at least $a/2$ and differ from $y_{i_j}$ by less than $\varepsilon_j$. By (2), $\|\sum_{j=1}^m z_j\|\ge a\sqrt m/2$, but $\|\sum_{j=1}^m y_{i_j}\|\le\|J\|$ for all $m$. This contradicts summability of the errors. Thus $X$ does not contain $c_0$.

For each $n$, the set $D_n=\{t:n\in I(t)\}$ is an antichain, since comparable distinct nodes have disjoint last intervals. The functional

$$
f_n(x)=\sum_{t\in D_n}x_t\qquad (x\in c_{00}(T))
$$

extends to $X^*$ with norm at most one by the single antichain $D_n\cap\operatorname{supp}x$ in (1). On every finitely supported vector $f_n$ eventually vanishes, so density gives weak\*-nullity.

Fix any convex blocks $g_k=\sum_{n\in F_k}a_{kn}f_n$, where $F_k$ are nonempty finite sets with $\max F_k<\min F_{k+1}$, $a_{kn}\ge0$, and $\sum_{n\in F_k}a_{kn}=1$. Take $I_k=[\min F_k,\max F_k]\cap\mathbb N$ and $t_k=(I_1,\ldots,I_k)$. The nodes $t_k$ form a chain. On that chain the norm is exactly the $\ell_2$ norm: each antichain contributes at most one coordinate, and singleton antichains attain equality. Consequently $e_{t_k}$ is weakly null in $X$, and $\{0\}\cup\{e_{t_k}:k\ge1\}$ is weakly compact. But $g_k(e_{t_k})=1$ for every $k$, since $f_n(e_{t_k})=1$ for every $n\in F_k$. Thus the blocks do not converge uniformly to zero on this set. This holds for every choice of blocks.

## Related Work

Avilés and Rodríguez point to a space defined using *chains* of the dyadic tree. [Mercourakis and Stamati, Example 2.9 (2006)](https://dml.cz/bitstream/handle/10338.dmlcz/119593/CommentatMathUnivCarolRetro_47-2006-2_8.pdf#page=16) use the disjoint-set $\ell_2$ construction of [Argyros and Mercourakis, Definition 3.13 (1993)](https://doi.org/10.1216/rmjm/1181072569) with such chains. That space has $\ell_1$ behavior along chains and $\ell_2$ behavior along antichains. We instead aggregate antichains and use the last interval of a node to prescribe exactly which $f_n$ evaluate to one. The $\ell_2$ aggregation is related to [Baernstein's construction (1972)](https://doi.org/10.4064/sm-42-1-91-94) on successive Schreier sets.

In the stopping-time space described by [Borodulin-Nadzieja, Farkas, Jachimek and Pelczar-Barwacz, Example 4.3 (2025)](https://arxiv.org/pdf/2404.01733v1#page=12), the norm takes the supremum over *one* antichain at a time. Its branches span copies of $c_0$; the outer $\ell_2$ in (1) changes the branch norm and supplies (2). [Kania and Kąkol, Theorems A and D (2026)](https://arxiv.org/pdf/2610.36194v1#page=2) obtain weakly sequentially complete counterexamples to (K) in Lipschitz-free spaces, also testing a sequence of blocks on a single fiber chosen from those blocks. Their theorems do not assert an unconditional basis; ours gives one directly.

## AI Usage

OpenAI Dot (Astra 6.3, Max reasoning) developed the construction, proof, and draft.

## AI Reviewers

Two separate OpenAI Dot reviews checked the norm, the exclusion of $c_0$, and the obstruction for every sequence of convex blocks.
