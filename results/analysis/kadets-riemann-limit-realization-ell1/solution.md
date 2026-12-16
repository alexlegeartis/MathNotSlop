# Realizing All Bounded Closed Riemann-Sum Limit Sets in $\ell_1([0,1])$ (1997)

**Alexey Kravatskiy**  
Assisted by OpenAI Dot.  
Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/)  
December 16, 2026

## Original Question

In [M. I. Kadets and V. M. Kadets, *Series in Banach Spaces* (1997), Appendix §2, printed p. 126](https://link.springer.com/content/pdf/bbm:978-3-0348-9196-7/1#page=8), after a two-point example and a remark on finite cardinalities:

> Can any bounded closed subset of $\ell_1[0,1]$ serve as the set $I(f)$ for some function?

Their notation is $\ell_1$ on the **index set** $[0,1]$, not Lebesgue $L^1([0,1])$. The function is bounded, and $I(f)$ is the set of norm limits of ordinary tagged Riemann sums with mesh tending to zero.

## The result

**Theorem.** Let $\Gamma$ have cardinality $\mathfrak c=|[0,1]|$. Every bounded norm-closed $K\subset\ell_1(\Gamma)$ is exactly $I(f)$ for a bounded function $f:[0,1]\to\ell_1(\Gamma)$. No renaming or embedding of the prescribed set is required. Conversely, every such $I(f)$ is bounded and norm closed.

**Notation.** For a tagged partition $P$ with $0=x_0<\dots<x_s=1$ and $t_i\in[x_{i-1},x_i]$, write $h(P)=\max_i(x_i-x_{i-1})$ and $R(f,P)=\sum_i(x_i-x_{i-1})f(t_i)$. Coordinate restriction to $A\subset\Gamma$ is denoted $z|_A$ and regarded as an element of the same space, zero on the complement.

### 1. Tags and coordinate maps

The empty case is given by $f(t)=e_{\beta(t)}$ for an injection $\beta:[0,1]\to\Gamma$. Each fixed coordinate in its Riemann sums is at most $2h(P)$, but every sum has norm one, so no norm limit is possible. Assume $K\ne\varnothing$, and set $B=\sup_{v\in K}\|v\|_1$ and $L=16(B+1)$. Each vector is countably supported, so $\ell_1(\Gamma)$, and hence $K$, has cardinality at most $\mathfrak c$.

Set $m_2=2$. Given $m_2,\ldots,m_j$, choose $N_j$ to be the least power of two at least $2^{j+10}M_j$, where $M_j=\sum_{n=2}^j m_n$, and let $m_{j+1}=2N_j$. Thus $N_j\mid m_n$ for $n>j$, $4M_j/N_j\to0$, and $j/m_j\to0$.

In level $n\ge2$, take the $m_n$ equal cells of $[0,1]$ and designate every other grid point, including 0 and 1. Around each designated point take a sufficiently short closed interval relative to $[0,1]$, with all these intervals disjoint in the level and of total length at most $\eta_n=2^{-(n+10)}$. Each cell has exactly one designated endpoint. In the interior of that cell and of the neighborhood at its designated endpoint, choose a scaled Cantor null set. Do so inductively outside all finitely many earlier compact null sets, which leave an open subinterval in each prescribed open region. Thus the union $F_n$ of the Cantor sets in level $n$ is compact null, and the $F_n$ are pairwise disjoint. In each of its cell Cantor sets choose one distinct tag for each $v\in K$, possible since they have cardinality $\mathfrak c$. Write $D_{n,v}$ for the $m_n$ tags belonging to this value and level. All $D_{n,v}$ are disjoint.

Split $\Gamma=\bigsqcup_{n\ge0}\Gamma_n$ into countably many sets of cardinality $\mathfrak c$. Choose $\beta:[0,1]\to\Gamma_0$ injective. For fixed $n$, assign distinct labels $\gamma(n,v,t)\in\Gamma_n$ to all pairs $v\in K$, $t\in D_{n,v}$. For each $n\ge2$ and $v\in K$ let $S_{n,v}\subset\Gamma_0$ consist of the at most $n$ largest nonzero coordinates of $v$ in absolute value there, with ties resolved by a fixed ordering. Let $J_{n,v}$ be the linear isometry of $\ell_1(\Gamma)$ into itself given by a coordinate injection that fixes $S_{n,v}\cup\bigcup_{1\le r\le n-2}\Gamma_r$ and sends all other coordinates injectively into $\Gamma_{n-1}$. Its range uses only levels less than $n$ and only the coordinates $S_{n,v}$ in level zero. For every fixed $v$, $J_{n,v}v\to v$ in norm, since every fixed finite subset of the support of $v$ is eventually fixed.

Define

$$
u_{n,v}=\frac1{m_n}\sum_{t\in D_{n,v}}e_{\gamma(n,v,t)},\qquad
f(t)=
\begin{cases}
J_{n,v}v+L(u_{n,v}-e_{\gamma(n,v,t)}),&t\in D_{n,v},\\
Le_{\beta(t)},&t\notin\bigcup_{n,v}D_{n,v}.
\end{cases}
$$

This is bounded by $B+2L$, and no measurability is asserted. The equal partition at level $n$ tagged by $D_{n,v}$ has sum exactly $J_{n,v}v$, so $K\subset I(f)$.

### 2. A cut estimate

For a tagged partition let $w_{n,v}$ be the total length of its intervals tagged by $D_{n,v}$, $w_n=\sum_v w_{n,v}$, $w=\sum_n w_n$, and $A_j=\sum_{n=2}^j w_n$, with $A_1=0$. All these sums have finitely many nonzero terms per partition. If $\alpha_t$ is the total length with tag $t$, let

$$
 H_n=\sum_v\left(w_{n,v}u_{n,v}
 -\sum_{t\in D_{n,v}}\alpha_t e_{\gamma(n,v,t)}\right),\qquad
 H_0=\sum_{t\text{ outside all tag packets}}\alpha_t e_{\beta(t)}.
$$

Then $R(f,P)=\sum_{n,v}w_{n,v}J_{n,v}v+L H_0+L\sum_{n\ge2}H_n$, where $H_n$ is supported in $\Gamma_n$, $\|H_n\|_1\le2w_n$, and $\|H_0\|_1=1-w$. The total marked weight $A_r$ for any fixed $r$ tends to zero as mesh tends to zero: its intervals are in the mesh neighborhood of the finite union $F_2\cup\cdots\cup F_r$.

An interval tagged at level $n$ is called squeezed if it is contained in the closed neighborhood of the designated grid point associated to its tag. The total length of squeezed intervals at level $n$ is at most $\eta_n$. Any other interval tagged at level $n$ contains in its interior at least one boundary point of the neighborhoods in $(0,1)$. There are $m_n$ such boundary points, and partition interiors are disjoint, so at most $m_n$ intervals at that level are not squeezed.

For $2\le k\le j$, take $U$ to be the union of half-open $1/N_j$ cells whose closures lie in interiors of nonsqueezed intervals tagged at levels $k,\ldots,j$. There are at most $M_j$ such intervals. Each loses at most $4/N_j$ of its length. Thus

$$
 |U|\ge A_j-A_{k-1}-\sum_{n\ge k}\eta_n-4M_j/N_j. \tag{1}
$$

No tag of the partition of a later level lies in $U$. By divisibility and one tag in each small cell, $D_{n,v}$ contains $m_n|U|$ tags in $U$ whenever $n>j$. Their coordinates in $H_n$ equal $w_{n,v}/m_n$, since the partition did not use those tags. Taking all these coordinates proves

$$
 \|H_n\|_1\ge |U|\,w_n\qquad(n>j). \tag{2}
$$

### 3. A convergent sequence uses nearly one packet

Consider now any sequence with $h(P)\to0$ and $R(f,P)\to x$ in norm. For any finite $F\subset\Gamma_0$, $H_0$ has mass at most $2|F|h(P)$ on $F$ because $\beta$ is injective and a tag can occur at most twice. Restricting the sum to $\Gamma_0\setminus F$ gives

$$
 \|(R(f,P))|_{\Gamma_0\setminus F}\|_1
 \ge L(1-w-2|F|h(P))-Bw .
$$

Taking the limit superior of the right side, then taking finite $F$ capturing all but arbitrarily small mass of $x|_{\Gamma_0}$, gives $\liminf w\ge L/(L+B)>.9$.

Let $j$ be the first level with $A_j\ge1/2$ along this sequence. It exists eventually and $j\to\infty$. With $k=2$, the $U$ in (1) for this cut has measure at least $1/3$ eventually. On $\Gamma_{>j}=\bigcup_{n>j}\Gamma_n$, no marker of level at most $j$ contributes. Only marker terms of combined norm at most $B(w-A_j)$ can cancel the corrections. By (2) and the disjoint supports of the $H_n$,

$$
 \|(R(f,P))|_{\Gamma_{>j}}\|_1 \ge (L/3-B)(w-A_j).
$$

The left side tends to zero by norm convergence and $j\to\infty$, so $w-A_j\to0$. The restriction to $\Gamma_j$ likewise differs from $L H_j$ by marker terms of norm at most $B(w-A_j)$, so $\|H_j\|_1\to0$. Since $A_{j-1}<1/2$ and $\liminf w>.9$, we have $\liminf w_j>.4$. Now apply (1)–(2) at cut $j-1$ with any fixed $k\ge2$, using $n=j$ in (2). The bound $w_j|U|\le\|H_j\|_1$ forces $|U|\to0$. Since $A_{k-1}\to0$, this gives $\limsup A_{j-1}\le\sum_{n\ge k}\eta_n$ for every fixed $k$. Hence $A_{j-1}\to0$: all other levels have total weight $o(1)$.

Let $v=v(P)$ have maximal weight $b=w_{j,v}$ at level $j$. Among the correction coordinates in $\Gamma_j$, look at those used as tags by at least one nonsqueezed interval. There are at most $m_j$ of them, and the uniform terms $w_{j,v'}u_{j,v'}$ have total weight at most $b$ on those coordinates, since each coordinate has weight at most $b/m_j$. On the complement they have weight at least $w_j-b$, while the negative correction has total weight at most $\eta_j$ there, since only squeezed intervals can contribute. Consequently $\|H_j\|_1\ge w_j-b-\eta_j$. It follows that $w-b\to0$, with $b$ bounded away from zero. For the chosen packet, the fraction of its tags never used by the partition is at most $\|H_j\|_1/b$ (each unused tag contributes $b/m_j$ to the positive correction on its own coordinate). This fraction tends to zero.

### 4. Off-packet tags cannot survive; exact recovery

An off-packet interval whose tag maps under $\beta$ to $S_{j,v}$ is one of at most $2j$ intervals. Its interior cannot contain a used tag of $D_{j,v}$, since such a tag already belongs to another interval. Therefore every level-$j$ cell whose closure lies inside such an interior is one of the cells with an unused tag of $D_{j,v}$. In total their lengths are at most the fraction of unused tags. At most $4/m_j$ length is lost per interval in discarding boundary cells. This proves

$$
 H_0(S_{j,v})\le \frac{\#\{\text{unused tags of }D_{j,v}\}}{m_j}+\frac{8j}{m_j}=o(1).
$$

Here $H_0(A)$ denotes the sum of its nonnegative coordinates on $A$. For any fixed finite $F\subset\Gamma_0$, restrict sums to $\Gamma_0\setminus(S_{j,v}\cup F)$. The dominant marker has no coordinates there, the other markers have total norm at most $B(w-b)=o(1)$, and $H_0(F)\le 2|F|h(P)$. Hence $\limsup L(1-w)\le\|x|_{\Gamma_0\setminus F}\|_1$. Taking the finite set $F$ increasing through support approximations gives $w\to1$ and thus $b\to1$. The norms of all correction terms tend to zero, since $\|H_j\|_1\to0$, $\sum_{n\ne j,\ n\ge2}\|H_n\|_1\le 2(w-w_j)\to0$, and $\|H_0\|_1=1-w\to0$. The non-dominant markers disappear too. We conclude $J_{j,v}v\to x$.

If a coordinate $\gamma\in\Gamma_0$ of $x$ is nonzero, convergence forces its eventual presence in $S_{j,v}$, since $J_{j,v}v$ is zero on the complement in $\Gamma_0$. Hence $J_{j,v}$ fixes every fixed finite subset of the support of $x$ eventually: in $\Gamma_0$ by this observation and in the other slices because $j\to\infty$. Approximation by finite support and the isometry property now give $J_{j,v}x\to x$. Thus

$$
 \|v-x\|_1=\|J_{j,v}v-J_{j,v}x\|_1\longrightarrow0 .
$$

The values $v$ belong to the original $K$, so closedness gives $x\in K$. This is literal equality $I(f)=K$, not equality up to isometry.

Conversely any bounded $f$ gives a bounded $I(f)$, and $I(f)=\bigcap_{m\ge1}\overline{\{R(f,P):h(P)<1/m\}}$ gives closedness (the reverse inclusion follows by choosing one increasingly accurate partition per $m$).

## Related Work

[Nakamura–Amemiya (1966), §2](https://eprints.lib.hokudai.ac.jp/repo/huscap/all/56074/JFSHIU_19_N3-4_135-145.pdf#page=4) obtain a two-point limit set, and [Kadets–Kadets (1997), §2, Remark 1](https://link.springer.com/content/pdf/bbm:978-3-0348-9196-7/1#page=8) note examples of every finite cardinality before posing the question above. The present result permits arbitrary bounded closed sets, with no separability or compactness assumption and no replacement by an isometric copy. The auxiliary correction near closely spaced tags draws on the finite-set examples, while the coordinate injections are needed to retain the prescribed set inside the original ambient space.

[Artstein–Kadets (2025), Theorem 3.1](https://doi.org/10.68381/jca32005) characterize when Minkowski averages approach their convex hulls in Hausdorff distance; that result is not a realization theorem for individual norm-limit sets. [Slobodianiuk, arXiv:2308.03178v1 (2023)](https://arxiv.org/abs/2308.03178) treats multifunctions and convergence in Hausdorff distance. Neither notion is used in the proof above.

## AI Usage

OpenAI Dot (GPT-6.3 Astra, Max reasoning) developed the construction, located the sources, and drafted the proof.

## AI Reviewers

A separate OpenAI Dot review independently checked the dyadic tag construction, concentration estimates, and recovery of the prescribed limit in the original coordinates.
