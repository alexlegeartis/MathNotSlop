# The lower Assouad dimension need not be attained by any fully supported measure (2016)

Alexey Kravatskiy

Research led by OpenAI Dot

First published 30 December 2026; revised 1 January 2027

## Abstract

We prove that a perfect compact set $F\subset[0,1]$ can have equal lower and upper Assouad dimensions $\log_5 3$, yet have $\dim_L\mu<\log_5 3$ for every finite Borel measure $\mu$ fully supported on $F$. This answers the question of Käenmäki and Lehrbäck (2016) and its Euclidean reformulation by Fraser (2020). The construction has periodically deficient branching, but permits escape into full ternary subtrees. The mass of any escape cylinder is small in sufficiently long blocks if the measure has positive lower dimension; along a surviving path the remaining mass then forces a strict gap.

For a metric space $X$, let $N_r(E)$ be the least number of closed balls of radius $r$, centered in $X$, covering $E\subseteq X$. The lower Assouad dimension $\dim_L X$ is the supremum of $t\ge0$ for which there exists $c>0$ with

$$
N_r(B(x,R))\ge c(R/r)^t\quad(x\in X,\ 0<r<R<\operatorname{diam}X).
$$

The upper Assouad dimension $\dim_A X$ is the infimum of $t\ge0$ giving the corresponding uniform upper bound. Replacing balls by sets of diameter $r$ changes only fixed scale factors in these definitions. For a finite positive Borel measure $\mu$ of full support on $X$, its lower regularity dimension $\dim_L\mu$ is the supremum of $t\ge0$ admitting a $C\ge1$ with

$$
\frac{\mu(B(x,r))}{\mu(B(x,R))}\le C(r/R)^t\quad(x\in X,\ 0<r<R<\operatorname{diam}X).\tag{1}
$$

The denominator is positive by full support. These are the definitions in ([Käenmäki–Lehrbäck (2017)](https://doi.org/10.4310/ARKIV.2017.v55.n1.a8), Section 2, equation (2.1)), with our notation for the lower dimension; their measures are finite on bounded sets, hence finite here.

Approximation of the lower dimension by measures is due to Bylund and Gudayol ([Bylund–Gudayol (2000)](https://doi.org/10.1090/S0002-9939-00-05405-8)); see Käenmäki and Lehrbäck ([Käenmäki–Lehrbäck (2017)](https://doi.org/10.4310/ARKIV.2017.v55.n1.a8), Theorem 3.2 and the proof of Theorem 3.4). They ask whether attainment can fail.

> Does there exist a complete, finitely doubling, uniformly perfect metric space $X$ for which $\dim_L\mu<\dim_L X$ for every measure $\mu$ fully supported on $X$?
> — [Käenmäki–Lehrbäck (2016), Question 5.4, p. 12](https://arxiv.org/pdf/1609.03325v1#page=12) and [2017 journal p. 183](https://intlpress.com/site/pub/files/_fulltext/journals/arkiv/2017/0055/0001/ARKIV-2017-0055-0001-a008.pdf#page=19) (paraphrased).

Fraser ([Fraser (2020)](https://arxiv.org/pdf/2005.03763v1), Question 17.2.1, p. 245) asks the Euclidean version for compact $F\subseteq\mathbb R^d$ and all fully supported doubling measures; the question also appears in his January 2025 update of Chapter 17 ([Fraser (2025)](https://jonathan-fraser.github.io/homepage/Chapter17.pdf)). We answer both, without requiring the measures to be doubling.

**Theorem 1.** There exists a nonempty perfect compact set $F\subset[0,1]$ with

$$
\dim_L F=\dim_A F=\log_5 3,
 \qquad \dim_L\mu<\log_5 3
$$

for every finite positive Borel measure $\mu$ of full support on $F$. The set is uniformly perfect and doubling.

*Proof.* The geometric construction must have almost full ternary growth at every sufficiently large local scale, but also have a family of arbitrarily long blocks with restricted branching. Escape subtrees ensure the lower dimension is not reduced by the latter. We show that no measure of positive lower dimension can place enough mass in every escape cylinder to offset the restricted branching.

**The tree.** Let $T$ be the prefix tree of permitted finite words on $A=\{1,2,3\}$ defined as follows. Its spine consists of $1^h$ for $h\ge0$, with $1^0$ the empty word. Each spine vertex allows children $1$ (continue on the spine) and $2$ (enter a component). Label the root of component $n\ge1$ by $v_n=1^{n-1}2$.

The component starts in a low state. As long as the path stays low, its successive digits after $v_n$ are grouped into blocks of length $n$. In each such block the first $n-1$ digits may be any of $1,2,3$, while the last digit must be $1$ or $2$. Thus the number of allowed block words is

$$
D_n=2\cdot3^{n-1}.
$$

The word $1^n$ escapes permanently into a full ternary subtree; every other allowed block word starts another low block. At every vertex of a full ternary subtree all three children are allowed. The rule also works for $n=1$, in which $1$ escapes and $2$ starts the next low block.

Let $X$ be the set of all infinite rays. Every permitted finite word extends to a ray, since each vertex has two or three children. For distinct $x,y\in X$, define $d(x,y)=5^{-\ell(x,y)}$, where $\ell(x,y)$ is their common-prefix length, and put $d(x,x)=0$. This ultrametric induces the product topology, and $X$ is closed in the compact product $A^{\mathbb N}$, hence compact and complete. Its diameter is one; it has no isolated points. Write $[v]$ for the cylinder of rays starting with $v$. For $k\ge1$ and $5^{-k}\le R<5^{-(k-1)}$, the closed ball $B_d(x,R)$ equals $[x|_k]$ (the length-$k$ prefix). The radius-one ball is the root cylinder. Halving a radius increases its required prefix depth by at most one, so each ball is covered by at most three balls of half its radius. For $0<R<1$, choose $y$ with the same length-$k$ prefix as $x$ and a different next digit. Then

$$
R/5<d(x,y)=5^{-k}\le R.
$$

This is the uniform perfectness condition.

**Uniform descendant counts.** Put $s=\log_5 3$ and $a=2/3$, and let $N(v,L)$ be the number of descendants of a vertex $v$ exactly $L$ levels below it. Certainly $N(v,L)\le3^L$. If $v$ is in component $n$, at most $L/n+1$ of the next $L$ positions can finish a low block, because all still-low paths have a synchronized phase. At those positions every vertex has at least two children; at the others every vertex has three. Escaped paths have three throughout. Hence

$$
N(v,L)\ge 3^L a^{L/n+1}=a(3a^{1/n})^L .\tag{2}
$$

Fix $0<t<s$. Choose $n_0\ge1$ such that $3a^{1/n}\ge5^t$ for all $n\ge n_0$. Equation (2) gives $N(v,L)\ge a5^{tL}$ in these components. In any component $n<n_0$, every vertex can reach a full ternary subtree at distance at most $2n$: finish the current partial block, and, if still low, choose $1^n$ in the next block. Put $B=2n_0$. For $L\ge B$ this gives $N(v,L)\ge3^{L-B}\ge3^{-B}5^{tL}$. For $L<B$ the same lower bound follows from $N(v,L)\ge1$.

A spine vertex $1^h$ can enter a component of index $n\ge n_0$ in $j\le n_0$ steps by following the spine as needed and then choosing $2$. If $L\ge j$, the large-component estimate gives $N(v,L)\ge a5^{t(L-j)}$; otherwise use $N(v,L)\ge1$. Consequently there is one $c_t>0$, independent of $v,L$, such that

$$
c_t5^{tL}\le N(v,L)\le3^L\quad(v\in T,\ L\ge0).\tag{3}
$$

For example $c_t=a3^{-2n_0}5^{-tn_0}$ suffices.

If $0<r<R\le1$, let $k,j$ be the prefix depths corresponding to $r,R$ (with depth zero at radius one). Then $k\ge j$, and the least number of radius-$r$ balls covering the radius-$R$ cylinder $[v]$ is exactly $N(v,k-j)$: its depth-$k$ subcylinders partition it, and a radius-$r$ ball cannot meet two of them. Since $5^{k-j-1}\le R/r\le5^{k-j+1}$, (3) gives a uniform lower covering bound at every $t<s$ and an upper bound at $s$. Comparing the two inequalities at fixed $R>0$ as $r\to0$ shows $\dim_L X\le\dim_A X$. Thus both dimensions equal $s$.

**Euclidean realization.** Define

$$
f(x)=\sum_{j=1}^\infty 2(x_j-1)5^{-j},\qquad F=f(X)\subset[0,1].
$$

If $x,y$ first differ at digit $j=\ell(x,y)+1$, their leading difference has absolute value between $2\cdot5^{-j}$ and $4\cdot5^{-j}$. The sum of the later terms contributes in absolute value at most $4\sum_{i>j}5^{-i}=5^{-j}$. It follows that

$$
d(x,y)/5\le e(x,y):=|f(x)-f(y)|\le d(x,y).\tag{4}
$$

The map is a bi-Lipschitz homeomorphism onto the nonempty perfect compact set $F$. A cylinder of depth $k$ lies in its base-five interval of length $5^{-k}$, and any two distinct depth-$k$ cylinders are separated by at least $5^{-k}$. These cylinders are nonempty and partition $F$ at every depth.

Identifying $F$ with $(X,e)$, (4) gives $B_d(x,R)\subseteq B_e(x,R)\subseteq B_d(x,5R)$. For $0<r<R<\operatorname{diam} F\le1$ with $5r<R$, any radius-$r$ cover in $e$ of $B_e(x,R)$ induces a radius-$5r$ cover in $d$ of $B_d(x,R)$. The lower estimate from (3) applies, with a factor $5^{-t}$ in its constant. For $5r\ge R$ use the trivial bound one. Conversely, a radius-$r$ cover in $d$ of $B_d(x,\min(5R,1))$ is a radius-$r$ cover in $e$ of $B_e(x,R)$. The upper estimate at $s$, including radius one, applies with a factor $5^s$ in its constant. Thus $\dim_L F=\dim_A F=s$. Compact subsets of the line are doubling. To see uniform perfectness directly, for $0<R<\operatorname{diam}F$ the ultrametric annulus supplies $R/5<d(x,y)\le R$; (4) yields $R/25<e(x,y)\le R$.

**Escape and survival of mass.** Let $\mu$ be a finite positive Borel measure fully supported on $F$, and write $m(v)=\mu(f([v]))$. For a permitted extension $vw$ with $|v|,|w|\ge1$, center a ball at any point in $f([vw])$. The radius $r=5^{-|vw|}$ ball contains $f([vw])$, and the radius $R=5^{-|v|}/2$ ball lies in $f([v])$ by cylinder separation. Here $r<R<\operatorname{diam}F$, since $5^{-|w|}\le1/5$, $R\le1/10$ and (4) implies $\operatorname{diam}F\ge1/5$. Consequently every admissible exponent $t$ in (1), with its constant $C_t$, satisfies

$$
\frac{m(vw)}{m(v)}\le C_t(2\cdot5^{-|w|})^t.\tag{5}
$$

Denominators are positive, because each nonempty cylinder contains a relative open ball in $F$.

If $\dim_L\mu=0$, the strict inequality is immediate. Otherwise choose one admissible $t_0>0$ and its constant $C_{t_0}$. Take $n$ sufficiently large that $q=C_{t_0}(2\cdot5^{-n})^{t_0}<1/3$. For every low block start $v$ in this fixed component, (5) gives $m(v1^n)\le q m(v)$. The $D_n-1$ other descendants, which stay low, have total mass at least $(1-q)m(v)$ since the block cylinders partition the parent. Therefore one surviving child has mass at least $(1-q)m(v)/D_n$.

Iterate this choice starting at $v_n$. After $k$ blocks the resulting low cylinder $[u_k]$ is $kn$ levels below $v_n$ and

$$
\frac{m(u_k)}{m(v_n)}\ge\left(\frac{1-q}{D_n}\right)^k .
$$

This greedy step uses the escape bound at each selected parent; it requires neither independence nor a homogeneous rule for $\mu$. Applying (5) to the same descendant at any admissible exponent $t$ gives

$$
\left(\frac{1-q}{D_n}\right)^k\le C_t 2^t5^{-knt}.
$$

Take $k$th roots and let $k\to\infty$. Since $1-q>2/3$, we get

$$
t\le \frac{\log_5 D_n-\log_5(1-q)}{n}
 =s+\frac{\log_5(2/3)-\log_5(1-q)}{n}<s.
$$

The upper bound is independent of the admissible exponent $t$: the component and $q$ were fixed using $t_0$. Taking the supremum over admissible exponents proves $\dim_L\mu<s$, not merely failure of the endpoint estimate.

The same conclusion holds on $X$. Indeed, (4) and the inclusions of concentric balls imply that admissible exponents transfer in both directions under the measure pushforward/pullback along $f$. In the forward direction compare the balls of $d$-radii $5r,R$ for $e$-radii $r,R$ and $5r<R$; in the reverse direction compare the balls of $e$-radii $r,R/5$ for $d$-radii $r,R$ and $5r<R$. If $5r\ge R$, the ratio is at most one. For the reverse comparison the outer radius $R/5$ is smaller than $\operatorname{diam} F$ by (4). Thus only the multiplicative constant changes, and full support is preserved by the homeomorphism. If a fixed positive upper radius cutoff is used instead of the diameter, decrease the allowable outer radius to a common smaller cutoff. On a bounded space the admissible exponents are unchanged by this change: for radii beyond the smaller cutoff compare first with a fixed radius below it, or use the trivial bound one when $r$ is beyond that fixed radius. This proves the claimed nonattainment in both metrics and answers the original questions. ◻

## Related work and scope

The variational identity for the lower dimension (Bylund--Gudayol ([Bylund–Gudayol (2000)](https://doi.org/10.1090/S0002-9939-00-05405-8)); see Fraser ([Fraser (2020)](https://arxiv.org/pdf/2005.03763v1), Theorem 4.1.3, pp. 60--61)) still gives supremum $s$ on our compact set. The proved gap is specific to each measure, not uniform over all measures. Nonattainment of the infimum for upper regularity dimension, and the separated inhomogeneous self-similar examples in ([Käenmäki–Lehrbäck (2017)](https://doi.org/10.4310/ARKIV.2017.v55.n1.a8)), are different phenomena. In fact their Proposition 5.3 explains why those examples cannot be used directly for the lower dimension.

Suomala ([Suomala (2020)](https://arxiv.org/pdf/2001.11306v1), Theorem 4.1) obtains every strictly interior lower exponent on complete metric spaces of finite upper Assouad dimension. Hare, Mendivil and Zuberman ([Hare–Mendivil–Zuberman (2020)](https://arxiv.org/pdf/1908.04592v1), Theorem 4.1) simultaneously prescribe strict interior lower and upper exponents on compact subsets of the line. Neither result gives endpoint attainment in general.

Hare and Mendivil ([Hare–Mendivil (2025)](https://arxiv.org/pdf/2503.20575v1), arXiv v1, Theorems 4 and 6, Corollary 7) establish lower-endpoint attainment for their random Moran model with probability weights allowed to depend on contraction ratios; their Theorem 9 shows that a gap can occur in the class with independent weights. Their subsequent work ([Hare–Mendivil (2026)](https://arxiv.org/pdf/2604.09899v1)) considers analogous attainable ranges and gaps for large $\Phi$-dimensions. Our example concerns the ordinary lower dimension and all fully supported measures on one deterministic compact set, with no restriction on dependence of weights.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/f4d4bdf1ee7e123528912fb177af6b08eb3cd3be/results/geometry/kaenmaki-lehrback-lower-assouad-dimension-nonattainment/lean) verifies the exact tree, descendant and escape counts, the compact perfect real set given by the digit intervals and its equality to the infinite series image, the all-scale covering bounds and both dimension identities, and the measure obstruction for arbitrary finite fully supported Borel measures. It additionally constructs the ultrametric, the bi-Lipschitz homeomorphism, and the equality of measure dimensions under transport, with doubling, uniform perfectness and cutoff invariance. The main theorems use only the standard Lean foundations and no external mathematical premises. A separate companion declaration concerning the already known variational identity explicitly takes the approximate-attainment theorem as an input; neither original answer depends on it. All sixteen modules were independently replayed.

## AI Usage

OpenAI Dot developed the construction, investigated related literature, and prepared the proof and formalization.

## AI Reviewers

Separate OpenAI Dot agents checked the mathematical argument, the exact source questions, the literature and the formalization; the latter was independently replayed. This is AI review, not human peer review.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/geometry/kaenmaki-lehrback-lower-assouad-dimension-nonattainment/note.pdf) established the same result. This revision gives the greedy survivor argument directly on the Euclidean cylinders and relates it to the checked ultrametric construction, without changing the theorem.

## References

1. Per Bylund and Jaume Gudayol. On the existence of doubling measures with certain regularity properties. *Proc. Amer. Math. Soc.* 128(11):3317–3327, 2000. [DOI](https://doi.org/10.1090/S0002-9939-00-05405-8) · [arXiv:math/9804070v1](https://arxiv.org/abs/math/9804070v1).
2. Jonathan M. Fraser. *Assouad Dimension and Fractal Geometry.* Cambridge Tracts in Mathematics 222, Cambridge University Press, 2020. [DOI](https://doi.org/10.1017/9781108778459) · [arXiv:2005.03763v1](https://arxiv.org/abs/2005.03763v1).
3. Jonathan M. Fraser. [Assouad dimension and fractal geometry: updates on open problems](https://jonathan-fraser.github.io/homepage/Chapter17.pdf), 2025.
4. Kathryn E. Hare and Franklin Mendivil. Attainable Assouad-like dimensions of randomly generated Moran sets and measures. *Real Analysis Exchange* 50(2):359–376, 2025. [DOI](https://doi.org/10.14321/realanalexch.1743487270) · [arXiv:2503.20575v1](https://arxiv.org/abs/2503.20575v1).
5. Kathryn E. Hare and Franklin Mendivil. The attainable almost sure large dimensions, 2026. [arXiv:2604.09899v1](https://arxiv.org/abs/2604.09899v1).
6. Kathryn E. Hare, Franklin Mendivil and Leandro Zuberman. Measures with specified support and arbitrary Assouad dimensions. *Proc. Amer. Math. Soc.* 148(9):3881–3895, 2020. [DOI](https://doi.org/10.1090/proc/15001) · [arXiv:1908.04592v1](https://arxiv.org/abs/1908.04592v1).
7. Antti Käenmäki and Juha Lehrbäck. Measures with predetermined regularity and inhomogeneous self-similar sets. *Arkiv för Matematik* 55(1):165–184, 2017. [DOI](https://doi.org/10.4310/ARKIV.2017.v55.n1.a8) · [arXiv:1609.03325v1](https://arxiv.org/abs/1609.03325v1).
8. Ville Suomala. Intermediate value property for the Assouad dimension of measures. *Analysis and Geometry in Metric Spaces* 8(1):106–113, 2020. [DOI](https://doi.org/10.1515/agms-2020-0106) · [arXiv:2001.11306v1](https://arxiv.org/abs/2001.11306v1).
