# The Lower Assouad Dimension Need Not Be Attained by Any Fully Supported Measure (2016)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

We construct a perfect compact set $F\subset[0,1]$ with lower and upper Assouad dimension equal to $\log_5 3$, but for which every finite Borel measure $\mu$ of full support satisfies $\dim_L\mu<\log_5 3$. The construction uses a rooted tree in which paths in each component may escape periodically into a full ternary subtree. A measure with positive lower dimension must assign only a small fraction of its mass to each escape cylinder in sufficiently large components; the surviving cylinders then force a strict gap in its lower dimension. This gives an affirmative answer to Question 5.4 of Käenmäki and Lehrbäck (2016/2017) and its Euclidean reformulation, Question 17.2.1 of Fraser (2020).

## Original question

For a metric space $X$, write $N_r(E)$ for the least number of closed balls of radius $r$ with centers in $X$ that cover $E\subset X$. The lower Assouad dimension $\dim_L X$ is the supremum of $t\ge0$ for which there is $c>0$ such that

$$
 N_r(B(x,R))\ge c(R/r)^t
 \qquad(x\in X,\ 0<r<R<\operatorname{diam}X).
$$

The upper Assouad dimension $\dim_A X$ is the infimum of $t\ge0$ for which the corresponding upper bound holds. Using sets of diameter $r$ instead of balls changes only fixed scale factors in these definitions.

For a finite positive Borel measure $\mu$ with full support on $X$, the lower regularity dimension, also denoted by $\dim_L\mu$, is the supremum of $t\ge0$ admitting a constant $C\ge1$ such that

$$
 \frac{\mu(B(x,r))}{\mu(B(x,R))}
 \le C(r/R)^t
 \qquad(x\in X,\ 0<r<R<\operatorname{diam}X). \tag{1}
$$

All denominators are positive by full support. This is the convention in [Käenmäki–Lehrbäck (2017), Section 2, equation (2.1)](https://doi.org/10.4310/ARKIV.2017.v55.n1.a8); on a compact metric space their Borel regular measures finite on bounded sets are finite.

Käenmäki and Lehrbäck, first posted in September 2016, ask whether the following is possible:

> Does there exist a complete, finitely doubling, uniformly perfect metric space $X$ such that $\dim_L\mu<\dim_L X$ for every measure $\mu$ supported on $X$?
>
> [Käenmäki–Lehrbäck (2016), p. 12, Question 5.4](https://arxiv.org/pdf/1609.03325v1#page=12); [2017 published version, p. 183](https://intlpress.com/site/pub/files/_fulltext/journals/arkiv/2017/0055/0001/ARKIV-2017-0055-0001-a008.pdf#page=19).

Here support on $X$ means full support, as required by (1). [Fraser (2020), Question 17.2.1, p. 245](https://arxiv.org/pdf/2005.03763#page=257) explicitly asks the Euclidean version: whether a compact set $F\subset\mathbb R^d$ can have $\dim_L\mu<\dim_L F$ for every doubling measure fully supported on $F$. This was still listed as an open problem in the [author's Chapter 17 update of 8 January 2025](https://jonathan-fraser.github.io/homepage/Chapter17.pdf#page=2). We answer both questions even for $d=1$ and without imposing doubling on the measures.

**Theorem.** There is a nonempty perfect compact set $F\subset[0,1]$ with

$$
 \dim_L F=\dim_A F=\log_5 3
$$

such that $\dim_L\mu<\log_5 3$ for every finite positive Borel measure $\mu$ of full support on $F$.

## The underlying tree

Let $A=\{1,2,3\}$. Define a prefix tree $T$ of finite words over $A$ as follows. Its distinguished spine consists of the words $1^h$ for $h\ge0$, with $1^0$ the empty word. Each spine vertex allows the two children $1$ and $2$: the former continues the spine and the latter enters a component. Write

$$
 v_n=1^{n-1}2,\qquad n\ge1,
$$

for the root of component $n$.

Inside component $n$, start in a low state. As long as the path stays low, its successive digits after $v_n$ are grouped into blocks of length $n$. In each such block, the first $n-1$ digits may be any of $1,2,3$, while the last digit must be $1$ or $2$. There are $D_n=2\cdot3^{n-1}$ allowed block words. The distinguished word $1^n$ escapes permanently into a full ternary subtree. Every other allowed word starts another low block. In a full ternary subtree all vertices have the three children $1,2,3$. The same rule works for $n=1$, with $1$ escaping and $2$ starting another low block.

Let $X$ be the set of all infinite rays. Every permitted finite word extends to a ray, since each vertex has two or three children. For distinct $x,y\in X$ define $d(x,y)=5^{-\ell(x,y)}$, where $\ell(x,y)$ is the length of their common initial word, and set $d(x,x)=0$. This ultrametric induces the product topology, and $X$ is closed in the compact product $A^{\mathbb N}$. Thus $X$ is compact and complete. Its diameter is one; it has no isolated points.

Write $[v]$ for the cylinder of rays starting with $v$. For $k\ge1$ and $5^{-k}\le R<5^{-(k-1)}$, the closed ball $B_d(x,R)$ equals $[x|_k]$, where $x|_k$ denotes the prefix of length $k$. The radius-one ball is the root cylinder. Halving a radius increases its prefix depth by at most one, so each ball is covered by at most three balls of half its radius. Moreover, for every $0<R<1$, one can choose $y$ with the same prefix of length $k$ as $x$ and a different next digit. Then

$$
 R/5<d(x,y)=5^{-k}\le R.
$$

These properties give finite doubling and uniform perfectness.

## Dimensions of the tree boundary

Write $s=\log_5 3$ and $a=2/3$. For a vertex $v$ and integer $L\ge0$, let $N(v,L)$ be the number of its descendants exactly $L$ levels below it. Clearly $N(v,L)\le3^L$.

Suppose $v$ belongs to component $n$. In the next $L$ levels at most $L/n+1$ positions can be the last step of a low block. Indeed all still-low paths have a synchronized block phase, and any path that has escaped has three children at every subsequent step. At a potentially deficient position every vertex has at least two children; at other positions it has three. Therefore

$$
 N(v,L)\ge3^L a^{L/n+1}=a(3a^{1/n})^L. \tag{2}
$$

This holds even if $v$ is partway through a low block or has already escaped.

Fix $0<t<s$. Choose an integer $n_0\ge1$ such that $3a^{1/n}\ge5^t$ for all $n\ge n_0$. By (2), $N(v,L)\ge a5^{tL}$ in these components. In any component $n<n_0$, every vertex has a descendant in a full ternary subtree at distance at most $2n$: finish the current partial block, and, if still low, choose $1^n$ in the next block. Put $B=2n_0$. For $L\ge B$ this gives
$$
 N(v,L)\ge3^{L-B}\ge3^{-B}5^{tL}.
$$
For $L<B$ the same lower bound follows from $N(v,L)\ge1$.

A spine vertex $1^h$ can enter a component of index $n\ge n_0$ in $j\le n_0$ steps by following the spine as needed and then choosing $2$. If $L\ge j$, the large-component estimate gives $N(v,L)\ge a5^{t(L-j)}$. If $L<j$, use $N(v,L)\ge1$. Consequently there is one $c_t>0$, independent of $v$ and $L$, such that

$$
 c_t5^{tL}\le N(v,L)\le3^L
 \quad\text{for all vertices }v\text{ and all }L\ge0. \tag{3}
$$

For example, $c_t=a3^{-2n_0}5^{-tn_0}$ suffices.

For $0<r<R\le1$, let $k$ and $j$ be the prefix depths corresponding to radii $r$ and $R$, respectively (depth zero for radius one). Then $k\ge j$ and the least number of radius-$r$ balls covering the radius-$R$ cylinder $[v]$ is exactly $N(v,k-j)$: its depth-$k$ subcylinders partition it, and a radius-$r$ ball cannot meet two distinct such subcylinders. Since

$$
 5^{k-j-1}\le R/r\le5^{k-j+1},
$$

(3) implies a uniform lower covering bound at every $t<s$ and an upper covering bound at $s$. Thus

$$
 \dim_L X=\dim_A X=s. \tag{4}
$$

Here $\dim_L X\le\dim_A X$ follows directly by comparing the defining inequalities at a fixed positive $R$ as $r\to0$. We have proved the estimates also when $R=1$, which will be useful below.

## The obstruction for measures

Let $\mu$ be a finite positive Borel measure of full support on $X$. If $\dim_L\mu=0$, the desired strict inequality is immediate. Otherwise fix any admissible $t_0>0$ and constant $C$ in (1). Choose $n$ sufficiently large that $q=C5^{-nt_0}<1/3$.

Consider a low block start $v$ in component $n$. Its escape cylinder $[v1^n]$ and parent cylinder $[v]$ are concentric balls at radii $5^{-|v|-n}$ and $5^{-|v|}$, respectively, about any point of the smaller cylinder. The outer radius is strictly less than one because $|v|\ge n\ge1$. Hence

$$
 \frac{\mu([v1^n])}{\mu([v])}\le q. \tag{5}
$$

In particular the remaining $D_n-1$ block descendants, which stay low, have total mass at least $(1-q)\mu([v])$.

Starting at $v_n$, iterate (5). After $k$ blocks the disjoint surviving cylinders have total mass at least $(1-q)^k\mu([v_n])$. This is an induction over blocks, using (5) separately at each surviving parent; it requires no independence or homogeneity of $\mu$. There are exactly $(D_n-1)^k$ such cylinders, at most $D_n^k$. One of them, say $[u_k]$, satisfies

$$
 \frac{\mu([u_k])}{\mu([v_n])}
 \ge \left(\frac{1-q}{D_n}\right)^k.
$$

On the other hand, for any admissible exponent $t$ in (1), its constant $C_t$ gives

$$
 \frac{\mu([u_k])}{\mu([v_n])}\le C_t5^{-knt},
$$

since their prefix depths differ by $kn$. Taking $k$th roots and letting $k\to\infty$ yields

$$
 t\le \frac{\log_5D_n-\log_5(1-q)}{n}
 =s+\frac{\log_5(2/3)-\log_5(1-q)}{n}
 <s.
$$

The right-hand side is independent of the admissible exponent $t$: the component $n$ and $q$ were fixed using $t_0$ and $C$. Taking the supremum in $t$ proves $\dim_L\mu<s$.

If the dimension is defined using any fixed upper radius cutoff $R_0>0$ instead of the diameter, choose $n$ still larger so that $5^{-n}<R_0$; all applications above then remain valid.

## A compact set on the real line

Define
$$
 f(x)=\sum_{j=1}^\infty2(x_j-1)5^{-j},
 \qquad F=f(X)\subset[0,1].
$$

If $x,y$ first differ at digit $j=\ell(x,y)+1$, their leading difference has absolute value between $2\cdot5^{-j}$ and $4\cdot5^{-j}$; the greatest possible cancellation or addition from all later digits is $4\sum_{i>j}5^{-i}=5^{-j}$. Hence

$$
 d(x,y)/5\le e(x,y):=|f(x)-f(y)|\le d(x,y). \tag{6}
$$

The map is a bi-Lipschitz homeomorphism onto the nonempty perfect compact set $F$. Identifying $(X,e)$ with $F$, we have

$$
 B_d(x,R)\subset B_e(x,R)\subset B_d(x,5R).
$$

For $0<r<R<\operatorname{diam} F\le1$ with $5r<R$, any radius-$r$ cover in $e$ of $B_e(x,R)$ induces a radius-$5r$ cover in $d$ of $B_d(x,R)$. The lower estimate from (3) gives the lower bound at every $t<s$ in the metric $e$, with a factor $5^{-t}$ in the constant. When $5r\ge R$, the trivial lower bound one suffices. Conversely a radius-$r$ cover in $d$ of $B_d(x,\min(5R,1))$ is a radius-$r$ cover in $e$ of $B_e(x,R)$. The upper estimate at $s$, including radius one, gives an upper bound with a factor $5^s$ in the constant. Thus by (4) both dimensions of $F$ equal $s$.

Finally let $\nu$ be a finite positive Borel measure fully supported on $F$, and let $\mu$ denote its pullback to $X$. Suppose $t$ is an admissible exponent in (1) for $\nu$ in the metric $e$. For $0<r<R/5$, $R<1$, (6) gives

$$
 \frac{\mu(B_d(x,r))}{\mu(B_d(x,R))}
 \le\frac{\nu(B_e(x,r))}{\nu(B_e(x,R/5))}
 \le C_t(5r/R)^t .
$$

The outer radius $R/5$ is strictly less than $\operatorname{diam} F$, since (6) gives $\operatorname{diam} F\ge1/5$. For $R/5\le r<R$ monotonicity instead bounds the quotient by $1\le5^t(r/R)^t$. Thus every admissible exponent for $\nu$ is admissible for $\mu$ in the ultrametric. The preceding section shows that $\dim_L\nu\le\dim_L\mu<s$.

This proves the theorem. The space $X$ gives the metric-space example in Question 5.4; its compact Euclidean image answers Fraser's Question 17.2.1. In fact (6) also transfers uniform perfectness, and compact subsets of the real line are doubling.

## Related work

Variational formulas for regularity dimensions originate in [Bylund–Gudayol (2000)](https://arxiv.org/abs/math/9804070). [Käenmäki–Lehrbäck (2017), Theorems 3.2 and 3.4](https://doi.org/10.4310/ARKIV.2017.v55.n1.a8) establish approximate attainment of the lower dimension, including by doubling measures. [Fraser (2020), Theorem 4.1.3, pp. 60–61](https://arxiv.org/pdf/2005.03763#page=72) expresses the lower dimension of a compact set as the supremum of the lower regularity dimensions of its fully supported doubling measures. Nonattainment of the upper regularity dimension infimum, also discussed in the 2017 article, is a different phenomenon.

[Suomala (2020), Theorem 4.1](https://doi.org/10.1515/agms-2020-0106) proves attainment of every strictly interior lower exponent for complete metric spaces of finite upper Assouad dimension. [Hare–Mendivil–Zuberman (2020), Theorem 4.1](https://arxiv.org/pdf/1908.04592v1#page=13) obtain simultaneous prescribed upper and lower dimensions on compact subsets of the line, again with strict inequalities at the endpoints. These theorems do not give a measure attaining the lower endpoint.

[Hare–Mendivil (2025), Theorems 4 and 6, Corollary 7](https://arxiv.org/pdf/2503.20575v1) establish lower-endpoint attainment in their random Moran model when probability weights may depend on the contraction ratios. Their Theorem 9 exhibits a gap under the additional restriction that weights be independent of contraction ratios. The [2026 sequel](https://arxiv.org/abs/2604.09899) considers analogous attainable ranges and gaps for large $\Phi$-dimensions. Our example concerns the ordinary lower dimension and all fully supported measures on a single deterministic set, with no restriction on the dependence of weights.

In particular the strict gap in our theorem is specific to each measure, not uniform over all measures. The known variational formula still gives supremum $s$.

## AI Usage

OpenAI Dot developed the construction, searched the related literature, and prepared this note.

## AI Reviewers

A separate OpenAI Dot reviewer independently checked the original questions, the tree and all-scale covering estimates, the conditional mass argument for arbitrary measures, the Euclidean realization, and the related literature. This is AI review, not human peer review or formal verification.
