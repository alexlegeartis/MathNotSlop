# The Straus–Wilf normality conjecture for associative triples (1967)

Research led by OpenAI Dot. Alexey Kravatskiy. First published 25 December 2026; revised 31 December 2026.

Let $[n]=\{1,\ldots,n\}$ and choose $F:[n]^2\to[n]$ uniformly among the $n^{n^2}$ functions. Define

$$
X_n=\#\{(i,j,k)\in[n]^3:F(F(i,j),k)=F(i,F(j,k))\}.
$$

Triples are ordered and repetitions are allowed. Write $\mu_n=\mathbb E X_n$, $\sigma_n^2=\operatorname{Var}X_n$ and $Z_n=(X_n-\mu_n)/\sigma_n$ when $\sigma_n>0$. [Brockwell (1967), pp. 842–843](https://doi.org/10.4153/CJM-1967-079-3) records a conjecture of Straus and Wilf, based on a computer study programmed by Nancy Clark, and proves its mean and variance asymptotics. He shows that the third standardized moment tends to zero but leaves the following open on p. 843 (paraphrased):

> Does $Z_n$ converge in distribution to a standard normal random variable?

**Theorem.** For every fixed integer $r\ge1$ there is $C_r\ge0$ such that $|\kappa_r(X_n)|\le C_r n^2$ for all $n\ge1$, where $\kappa_r$ denotes the ordinary cumulant. Consequently $Z_n$ converges in distribution to $G\sim N(0,1)$, and for each fixed nonnegative integer $r$,

$$
\mathbb E Z_n^r-\mathbb E G^r=
\begin{cases}
O_r(n^{-1}),&r\text{ odd},\\
O_r(n^{-2}),&r\text{ even}.
\end{cases}
$$

The proof expands each associative triple into four requests for entries of the table. A connected collection of requests, even when grouped into different moment factors, cannot introduce too many new symbols relative to the number of prescribed entries.

## Proof

*Motif expansion.* For each six-tuple $m=(i,j,k,a,b,c)\in[n]^6$ introduce the four requests

$$
(i,j,a),\quad (j,k,b),\quad (a,k,c),\quad (i,b,c),
$$

where $(x,y,z)$ means $F(x,y)=z$. Let $Y_m$ be the indicator that all four hold. For a successful triple $(i,j,k)$ there is exactly one choice $a=F(i,j)$, $b=F(j,k)$, $c=F(a,k)=F(i,b)$, so

$$X_n=\sum_{m\in[n]^6}Y_m.$$

A motif is compatible if requests for the same input cell $(x,y)$ always specify the same output. Otherwise $Y_m=0$. In a compatible motif repeated requests may be counted only once. Let $v$ be the number of distinct symbols and $e$ the number of distinct input cells. If $S$ is a nonempty collection of its distinct cells, let $\ell(S)$ count all distinct symbols in those requests, including outputs. For a cell $u=(x,y)$ let $\ell_0(u)=|\{x,y\}|$.

For compatible motifs the three inequalities are

$$
\begin{aligned}
v&\le e+2,\\
v+|S|&\le e+\ell(S) &&(S\ne\varnothing),\\
v&\le e+\ell_0(u) &&(u\text{ a cell of the motif}).
\end{aligned}
\tag{1}
$$

These are finite statements about equalities among six positions. Replace the symbol in position $j$, numbered $0,\ldots,5$, by the first position $d_j$ in which it occurs. Then $d_0=0$ and $0\le d_j\le j$. Every equality pattern is represented among the $720=2\cdot3\cdot4\cdot5\cdot6$ words satisfying these bounds; some words represent the same pattern. For each such word form

$$
Q=\{(d_0,d_1,d_3),(d_1,d_2,d_4),(d_3,d_2,d_5),(d_0,d_4,d_5)\}.
$$

Skip the word if two triples in $Q$ have identical first two entries and different last entries. Set $e=|Q|$ and $v=|\{d_0,\ldots,d_5\}|$. For the remaining words in each $(e,v)$ group, take the minima $b_2,b_3$ of

$$
\left|\bigcup_{q\in T}\{\text{entries of }q\}\right|-|T|-(v-e),
\qquad |\{x,y\}|-(v-e),
$$

respectively, over every nonempty $T\subseteq Q$ and every $(x,y,z)\in Q$.

| $e$ | $v$ | Count | $b_2$ | $b_3$ |
|---:|---:|---:|---:|---:|
|1|1|1|0|1|
|2|2|7|0|1|
|2|3|1|0|1|
|3|2|16|0|2|
|3|3|50|0|1|
|3|4|6|0|1|
|4|3|72|0|2|
|4|4|164|0|1|
|4|5|51|0|0|
|4|6|1|0|0|

The nested ranges $d_j=0,\ldots,j$ produce this table: for each accepted word of the group, increment its count and update $b_2,b_3$ by the two displayed expressions. To enumerate $T$, choose any subset of the four original request indices and discard duplicates; skip the empty subset. At most sixteen choices are considered per word. Relabeling by first occurrence preserves the numbers of cells and symbols and compatibility. The table gives all inequalities in (1).

*Moments and connected collections.* A compatible collection prescribing $d$ distinct cells has probability $n^{-d}$, since precisely $n^{n^2-d}$ tables fill the remaining cells. If inconsistent it has probability zero. Products of indicators on disjoint cell sets thus have factorizing moments.

For random variables $W_1,\ldots,W_r$ with all moments, write their joint cumulant

$$
\kappa(W_1,\ldots,W_r)=
\sum_{\pi}(-1)^{|\pi|-1}(|\pi|-1)!\prod_{B\in\pi}\mathbb E\prod_{s\in B}W_s,
\tag{2}
$$

where $\pi$ runs over set partitions of $\{1,\ldots,r\}$ into nonempty blocks. We use classical multilinearity and vanishing when variables split into two nonempty independent groups ([Féray, §2.1–2.2](https://arxiv.org/abs/1605.03836v3); [Döring–Jansen–Schubert, §3.4 (3.4)](https://arxiv.org/abs/2102.01459v2)). In this finite setting, factorization of all mixed subset moments suffices: in the formal polynomial with commuting variables $t_s$ satisfying $t_s^2=0$, the moment polynomial $\mathbb E\prod_s(1+t_sW_s)$ factors into two group polynomials. The coefficient of $\prod_s t_s$ in its formal logarithm is (2). The logarithm of the product is the sum of the logarithms, so this coefficient is zero.

Expand $\kappa_r(X_n)$ by multilinearity. Join two occurrences in an ordered collection $(m_1,\ldots,m_r)$ of motifs if they request a common input cell, whether or not their outputs agree. A disconnected collection has zero joint cumulant by factorization, so only connected collections contribute.

Fix a connected collection and a partition $\pi$ for which the product of moments in (2) is nonzero. Requests within each block $B$ are compatible; let $d_B$ be the number of distinct cells requested in that block. Put $D=\sum_B d_B$, so the product of moments is $n^{-D}$. Cells repeated in different blocks are counted separately in $D$. Let $V$ count all distinct symbols throughout the collection.

We claim

$$V\le D+2.\tag{3}$$

Order the occurrences starting with any one, and at each step choose a new occurrence sharing a cell with a previous one. Connectivity guarantees that this is possible. Count as already exposed the symbols and the pairs (block, cell) occurring earlier. The first occurrence contributes $v$ symbols and $e$ pairs with $v-e\le2$. Consider a new compatible motif with local counts $v,e$. If its own block already has some of its cells, let $S$ be exactly that set. Compatibility within the block means every symbol appearing in these requests, including each output, is exposed. It introduces at most $v-\ell(S)\le e-|S|$ new symbols by (1); the number of new pairs is $e-|S|$.

Otherwise no cell is repeated in its own block. The occurrence still shares a cell $u$ with a previous occurrence in a different block. Both inputs to that cell are exposed, but its output may differ. It introduces at most $v-\ell_0(u)\le e$ new symbols by (1), while all $e$ pairs are new. In both cases the number of symbols minus the number of pairs cannot increase, proving (3).

For each fixed $r$ and $V$ there are at most $V^{6r}n^V$ ordered collections using exactly $V$ symbols: encode each position by a number in $\{1,\ldots,V\}$, and specify the ordered list of actual symbols (e.g. number them in increasing order for an injective encoding). This counts repeated motifs too. By (3), each nonzero connected partition term before its coefficient has absolute value at most $n^{-\max(V-2,0)}$. Hence for a fixed partition the total absolute contribution is at most

$$
\sum_{V=1}^{6r}V^{6r}n^Vn^{-\max(V-2,0)}\le (6r)^{6r+1}n^2.
$$

Finitely many partitions occur at fixed $r$, and their coefficients in (2) depend only on $r$. Summing their absolute contributions proves $|\kappa_r(X_n)|\le C_r n^2$ for all $n\ge1$.

*Normalization and the limit.* [Brockwell (3.10), p. 846](https://doi.org/10.4153/CJM-1967-079-3) gives the variance

$$
\sigma_n^2=n^2+25n-37-\frac{189}{n}+\frac{502}{n^2}
-\frac{178}{n^3}-\frac{476}{n^4}+\frac{352}{n^5}.
$$

In particular $\sigma_n\sim n$, and for $n\ge100$, $\sigma_n^2\ge n^2-880\ge n^2/4$. The first two cumulants are the mean and variance, while cumulants of order $r\ge2$ scale under affine transformations by the $r$th power of the scale. Hence

$$
\kappa_1(Z_n)=0,\qquad\kappa_2(Z_n)=1,\qquad
\kappa_r(Z_n)=O_r(n^{2-r})\quad(r\ge3).
$$

These identities also follow by taking coefficients of the logarithm of the moment generating function. The moment–cumulant identity ([Féray, §2.2 (3)](https://arxiv.org/abs/1605.03836v3)) now gives

$$
\mathbb E Z_n^r=\sum_\pi\prod_{B\in\pi}\kappa_{|B|}(Z_n).
$$

Partitions with singletons contribute zero and partitions into pairs contribute one. Every other partition without singletons has excess $\sum_{B\in\pi}(|B|-2)=r-2|\pi|>0$. Its term is $O_r(n^{-(r-2|\pi|)})$. The excess is at least one for odd $r$, and at least two for even $r$. The sum of pair-partition terms is exactly $\mathbb E G^r$ by the [Gaussian pairing formula](https://doi.org/10.1093/biomet/12.1-2.134); this includes the empty partition for $r=0$. Integration by parts of the standard normal density also gives zero odd moments and $\mathbb E G^{2j}=(2j-1)\mathbb E G^{2j-2}$, the recurrence for pairing $2j$ labels. This proves the claimed moment rates.

The standard normal law is determined by its moments because its moment generating function $e^{t^2/2}$ is finite for every real $t$. Each $Z_n$ with $n\ge100$ has all moments, being a function on a finite probability space. Therefore the [Fréchet–Shohat moment convergence theorem, §6](https://doi.org/10.1090/S0002-9947-1931-1501604-6) gives convergence in distribution to $G$. This answers the original question. $\square$

## Related work

Brockwell (2.3)–(2.4), p. 843, already conditions on two intermediate products when computing associativity probabilities; his mean, exact variance and third-moment estimate are established results used here. He also credits earlier work of Climescu and independently of Straus and Wilf on the possible values of the count. The higher-cumulant method is classical ([Leonov and Shiryaev](https://doi.org/10.1137/1104031), [Janson](https://doi.org/10.1214/aop/1176991903)), including dependency graphs and weighted extensions (Féray; Döring–Jansen–Schubert). The specific step here is (3) with the block tags, which accommodates both repeated labels and repeated table cells in different moment factors. The estimates are for fixed moment orders, not a uniform distributional error bound.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/5f156d2ff0ea23cb277b74c6b2212c46cc429891/results/probability-and-statistics/straus-wilf-associative-triples-clt/lean) verifies the theorem for the actual finite uniform multiplication-table model, including the indicator expansion, cylinder probabilities, all compatible motif inequalities, the connected counting bound, every fixed cumulant estimate, both parity-dependent moment rates, and convergence of the distribution functions to the standard normal integral at every real argument. It uses three explicitly typed established inputs: the generic cumulant identities (Leonov–Shiryaev, Féray, Döring–Jansen–Schubert), Brockwell's printed variance formula (3.10), and the Gaussian pairing and Fréchet–Shohat convergence theorems. These classical input statements are not themselves proved in the checked files. The motif verification checks all 720 words and all request-index subsets by small kernel-checked finite decisions, not a random test. All twenty-two modules were independently replayed using Lean 4.33.1 and Mathlib.

## AI Usage

OpenAI Dot developed the argument and the formalization.

## AI Reviewers

Separate AI reviewers checked the source question, the proof and the typed inputs. An independent Lean replay verified all twenty-two modules and the final axiom reports.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/probability-and-statistics/straus-wilf-associative-triples-clt/note.pdf) used the same connected-collection bound, with a case analysis for the single-motif inequalities. This revision gives the finite certificate used by the formal proof and records the exact coverage and classical inputs. The result is unchanged.

## References

See the [bibliography](refs.bib) and linked sources above.
