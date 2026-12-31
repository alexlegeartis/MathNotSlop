# Invariant monotone domination on regular trees (2006)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

Let $T_k$ be the infinite $k$-regular tree. A law on $\{0,1\}^{V(T_k)}$ is invariant if it is invariant under every graph automorphism. Write $\mu\preceq\nu$ if $X\sim\mu$ and $Y\sim\nu$ admit a coupling with $X_v\le Y_v$ for every vertex $v$, almost surely.

[Broman and Steif (2006), Section 4, p. 25 of the arXiv version](https://arxiv.org/pdf/math/0605641#page=25), immediately before Proposition 4.3, ask whether two such invariant measures satisfying $\mu\preceq\nu$ must admit an invariant monotone coupling. Their notation $T^d$ denotes the tree of degree $d+1$.

For an invariant binary process $Y$, let $p(Y)$ be the supremum of densities $r$ such that an i.i.d. Bernoulli$(r)$ site process is stochastically dominated by $Y$, and let $p_{\rm inv}(Y)$ be the corresponding supremum when the monotone coupling is invariant. [Ray and Spinka (2023), Section 5.3, p. 49 of the preprint](https://arxiv.org/pdf/2304.13784v1#page=49), identify the question of whether these thresholds can differ as unresolved.

## Construction and theorem

Let $k\ge3$. Give the edges of $T_k$ independent Bernoulli$(p)$ bits $B_e$, $0<p<1$. Define

$$Y_v=\max_{e\ni v}B_e,\quad q=1-(1-p)^{k-1},\quad y=1-(1-p)^k,\quad s=kp(1-p)^{2k(k-1)}.$$

The law of $Y$ is invariant and $1$-dependent: vertex sets at mutual distance at least two have disjoint families of incident edges, hence independent labels.

**Theorem.** For every $k\ge3$,

$$p(Y)=q,\qquad 1-(1-p)^{k/2}\le p_{\rm inv}(Y)\le\min\{q,y-s/2+kq^2/2\}.$$

In particular $p_{\rm inv}(Y)<p(Y)$ whenever

$$0<p<\frac{k-2}{(k-1)(3k^2-2)}.$$

For fixed $k$,

$$\lim_{p\downarrow0}\frac{p_{\rm inv}(Y)}{p(Y)}=\frac{k}{2(k-1)}.$$

### Proof

*The ordinary threshold.* Fix any end $\xi$ of the tree. Every vertex has one neighbor toward $\xi$ and $k-1$ neighbors away from it. Let $J_\xi(v)$ be the edges from $v$ to the latter neighbors. Each edge belongs to exactly one of these sets. Thus

$$X_v=\max_{e\in J_\xi(v)} B_e$$

is i.i.d. Bernoulli$(q)$ and $X\le Y$. This gives $p(Y)\ge q$.

A finite connected set $S$ of $n$ vertices contains $n-1$ internal edges and has $(k-1)n+1$ distinct incident edges in total. In any monotone coupling of an i.i.d. Bernoulli$(r)$ process $Z$ below $Y$, the event that $Y$ vanishes on $S$ implies that $Z$ vanishes there. Hence

$$(1-p)^{(k-1)n+1}\le(1-r)^n.$$

Taking $n$th roots and letting $n\to\infty$ gives $r\le q$. Thus $p(Y)=q$.

*The obstruction to invariant domination.* Suppose $Z$ is i.i.d. Bernoulli$(r)$ and is coupled invariantly with $Y$ so that $Z\le Y$.

Consider the subgraph induced by occupied vertices of $Y$, including every tree edge between occupied vertices, not just edges with $B_e=1$. For adjacent $v,w$, let $C_{vw}$ be the event that their occupied connected component is exactly $\{v,w\}$. Let $C_v=\bigcup_{w\sim v}C_{vw}$, a disjoint union. These events depend only on $Y$.

In the original independent-edge model, $C_{vw}$ occurs exactly when $vw$ is open and every edge incident to any of the other $2(k-1)$ neighbors of $v$ or $w$ is closed. Those boundary neighbors are all distinct, and no two of them are adjacent, since the graph is a tree. Thus there are precisely $2k(k-1)$ required closed edges. Consequently

$$\mathbb P(C_{vw})=p(1-p)^{2k(k-1)},\quad \mathbb P(C_v)=s,\quad \mathbb P(Y_v=1)=y.$$

An automorphism swaps $v,w$ and preserves $C_{vw}$. By joint invariance,

$$2\mathbb E[Z_v\mathbf 1_{C_{vw}}]=\mathbb E[(Z_v+Z_w)\mathbf 1_{C_{vw}}].$$

Because $Z_v+Z_w\le1+\mathbf 1_{\{Z_v=Z_w=1\}}$ and $Z$ is i.i.d., summing over the disjoint events gives

$$2\mathbb E[Z_v\mathbf 1_{C_v}]\le s+\sum_{w\sim v}\mathbb P(Z_v=Z_w=1)=s+kr^2.$$

On $C_v^c$, monotonicity gives $\mathbb E[Z_v\mathbf 1_{C_v^c}]\le y-s$. Adding yields

$$r\le y-s/2+kr^2/2.$$

Since ordinary domination already forces $r\le q$, every admissible invariant $r$, and therefore their supremum, is at most $\min\{q,y-s/2+kq^2/2\}$.

*The strict gap.* The union bound and the first two inclusion-exclusion terms give

$$(k-1)p-\frac{(k-1)(k-2)}2p^2\le q\le(k-1)p,\qquad y\le kp.$$

Bernoulli's inequality yields $s\ge kp[1-2k(k-1)p]$. Therefore

$$q-(y-s/2+kq^2/2)\ge\frac{k-2}2p-\frac{(k-1)(3k^2-2)}2p^2.$$

The right side is strictly positive on the stated interval. On $T_3$ one may take $p=1/100$.

*The invariant lower bound.* Assign independent Bernoulli$(a)$ bits to the incidences $(v,e)$ of vertices with edges, with $a=1-\sqrt{1-p}$. Declare an edge open if either endpoint incidence bit equals $1$. The edge bits are now independent Bernoulli$(p)$, so the resulting $Y$ has the required marginal.

Let $Z_v$ be the maximum of the $k$ incidence bits attached to $v$. These sets of bits are disjoint across vertices, so $Z$ is i.i.d. with density $1-(1-a)^k=1-(1-p)^{k/2}$. Moreover $Z\le Y$, and the construction is equivariant under all tree automorphisms, giving the invariant lower bound.

For fixed $k$, that lower bound is $kp/2+O_k(p^2)$ as $p\downarrow0$. The upper bound $y-s/2+kq^2/2$ has the same expansion, while $p(Y)=(k-1)p+O_k(p^2)$. This proves the limiting ratio. $\square$

## Related work

The fixed-end construction is a biased version of the fair construction attributed to Lalley (1998) in [Mester (2013), Section 3](https://arxiv.org/pdf/1011.2283v2). In the case $k=3$, $p=1/2$, Peres (1998) gave an invariant monotone coupling, as described in Proposition 3.1 of Mester and Exercise 8.56 of [Lyons and Peres, *Probability on Trees and Networks* (2016)](https://rdlyons.pages.iu.edu/prbtree/book.pdf). Mester's negative answer for general Cayley graphs uses set-valued labels on the regular tree and binary labels on its Cartesian product with a finite cycle. The present contribution is the low-density obstruction with binary vertex labels on the tree itself, even with one i.i.d. marginal.

[Lyons and Thom (2016)](https://arxiv.org/abs/1402.0969) give positive results for determinantal measures on sofic groups. [Ray and Spinka (2023/2026)](https://doi.org/10.1090/tran/9703) give positive invariant domination results for certain low-temperature Ising and infinite-cluster processes. Their specific Questions 5.8 and 5.9 about those processes and stronger conditional domination are not addressed here.

## AI Usage

OpenAI Dot developed the low-density isolated-pair argument, established both threshold bounds, and examined the original problem and related literature.

## AI Reviewers

An independent OpenAI Dot reviewer checked the source questions, the coupling obstruction, the asymptotic bounds and the earlier constructions.
