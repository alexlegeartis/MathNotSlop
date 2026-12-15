# The maximum directed girth of a pair-dominating graph

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

Korándi and Sudakov asked how large the directed girth of an $n$-vertex digraph can be if every pair of vertices has a common predecessor. We construct such graphs of girth greater than $\log_2\log_2 n-3$ for every sufficiently large $n$. Together with their upper bound this determines the order of growth. More generally, for every fixed $k\ge 2$, requiring a common predecessor for every $k$ vertices gives maximum girth $\Theta(\log_k\log_2 n)$. The construction records the colors reachable at each of the first few distances and forbids an arc that would close a short cycle.

## 1. The question

A loopless digraph has property $S_k$ if, for every set $X$ of $k$ vertices, some vertex outside $X$ sends an arc to every vertex of $X$. Its directed girth is the length of a shortest directed cycle. Write $g_k(n)$ for the largest directed girth among $n$-vertex digraphs satisfying $S_k$, whenever such graphs exist. Throughout $n\ge k\ge 2$, so every smaller nonempty set also has a common predecessor. In particular every vertex has positive indegree and a directed cycle exists.

Balister and Bollobás [2] constructed pair-dominating oriented graphs without directed triangles. Anbalagan et al. [3] proved existence for any prescribed $k$ and girth lower bound using additive number theory. The question of Korándi and Sudakov [1, immediately before Theorem 4] asks for the dependence of the largest possible girth on the number of vertices when $k=2$.

**Theorem 1.** For every $n\ge 2^{64}$,
$$
\log_2\log_2 n-3 < g_2(n)\le 2\lceil\log_2\log_2 n\rceil.
$$
More generally, for each fixed $k\ge 2$ and all sufficiently large $n$,
$$
\log_k\log_2 n-O_k(1)<g_k(n)\le 2\lceil\log_k\log_2 n\rceil.
$$
The bounds hold also if opposite arcs are prohibited.

Thus the order of growth is determined, but the leading constant and the exact maximum are not. We give the lower construction first and include the upper argument of [1] with explicit rounding.

## 2. Color lists

**Lemma 2.** For integers $k\ge 2$, $h\ge 3$, put $m=1+k+\cdots+k^h$. There is an oriented graph with property $S_k$, directed girth greater than $h$, and order
$$
N(k,h)=m\prod_{j=1}^{h-1}\binom{m}{k^j}.
$$

**Proof.** Each vertex $u$ consists of a color $c(u)\in[m]$ and sets $T_j(u)\subseteq[m]$ of size exactly $k^j$ for $1\le j<h$. Take all such choices and abbreviate $T_0(u)=\{c(u)\}$. Put $u\to v$ precisely when
$$
T_j(v)\subseteq T_{j+1}(u)\quad(0\le j<h-1),
\qquad
c(u)\notin\bigcup_{j=0}^{h-1}T_j(v).
$$

For any $k$ given vertices $v_1,\ldots,v_k$, choose $T_{j+1}(u)$ to contain the union of their $T_j(v_i)$, filling arbitrarily to size $k^{j+1}$. The union has size at most $k\cdot k^j$. Independently choose $c(u)$ outside all the lists of the given vertices, including their zeroth lists. At most $k(1+k+\cdots+k^{h-1})=m-1$ colors are excluded. This produces a common predecessor distinct from all the $v_i$.

Along any directed path $u_0\to\cdots\to u_s$ of length $s<h$, successive inclusions give
$$
\{c(u_s)\}=T_0(u_s)\subseteq T_1(u_{s-1})\subseteq\cdots\subseteq T_s(u_0).
$$
An arc $u_s\to u_0$ would contradict the exclusion condition. This also covers $s=0$ and $s=1$, ruling out loops and opposite arcs. $\square$

**Lemma 3.** For every $n\ge N(k,h)$ there is an $n$-vertex oriented graph satisfying $S_k$ with directed girth greater than $h$.

**Proof.** Replace each vertex by a nonempty independent set, choosing the sizes to sum to $n$. Replace each arc by all arcs in the same direction between the two corresponding sets. Any $k$ vertices project to between one and $k$ vertices. Extend their projections to a $k$-set in the original graph and take any copy of a common predecessor of this set. This works in particular for two copies of the same original vertex. A directed cycle projects to a nonempty closed directed walk, which contains a directed cycle of no greater length. $\square$

## 3. Counting and the upper bound

**Proof of Theorem 1.** Use $\binom{m}{a}\le (em/a)^a$ and $m<2k^h$, and include the factor $m$ as the term $j=0$. With $r=h-j$,
$$
\begin{aligned}
\log_2 N(k,h)
&\le \sum_{j=0}^{h-1} k^j\log_2(em/k^j)\\
&\le k^h\sum_{r\ge1}k^{-r}\big(r\log_2 k+\log_2(2e)\big)\\
&= k^h\left(\frac{k\log_2 k}{(k-1)^2}+\frac{\log_2(2e)}{k-1}\right).
\end{aligned}
$$
For $k=2$ the parenthesis is less than $5$. If $n\ge 2^{64}$, set $h=\lfloor\log_2\log_2 n\rfloor-3\ge3$. Then $\log_2 N(2,h)\le 5\cdot 2^h<\log_2 n$. Lemma 3 gives girth at least $h+1>\log_2\log_2 n-3$. For fixed $k$ one likewise subtracts a constant depending only on $k$ from $\lfloor\log_k\log_2 n\rfloor$.

For the upper bound let $r=\lceil\log_k\log_2 n\rceil\ge1$ and suppose a digraph $D$ as above has directed girth greater than $2r$. Draw $x\to y$ in a new digraph if some directed walk in $D$ from $x$ to $y$ has positive length at most $r$. No loop or opposite pair is possible. Complete this digraph to a tournament by orienting missing pairs arbitrarily.

Every nonempty set of at most $k^r$ vertices has a common predecessor in this tournament. Indeed, group its vertices into blocks of at most $k$ and replace each block by a common predecessor in $D$. Repeat for $r$ rounds, taking a predecessor even for a singleton block. The final vertex reaches each original vertex by a walk of length $r$ and is itself outside the original set.

On the other hand, a tournament has a dominating set of at most $\lceil\log_2 n\rceil$ vertices: repeatedly choose a vertex of maximum outdegree among the remaining vertices and remove it and its outneighbors. Each step leaves strictly fewer than half of the current vertices. This dominating set has size at most $k^r$ and cannot have a common predecessor, since every vertex outside it receives an arc from it. This is the required contradiction. $\square$

## AI Usage

OpenAI Dot developed the color-list construction, checked the proof and drafted this note. Alexey Kravatskiy directs the OpenSmallProblems project and curates its results.

## References

1. D. Korándi and B. Sudakov, [Domination in 3-tournaments](https://arxiv.org/pdf/1602.01697#page=3). Journal of Combinatorial Theory, Series A 146 (2017), 165–168. See the question preceding Theorem 4.
2. P. Balister and B. Bollobás, [Pair dominating graphs](https://www.memphis.edu/msci/people/pbalistr/pairdom.pdf). European Journal of Combinatorics 27 (2006), 322–328.
3. Y. Anbalagan, H. Huang, S. Lovett, S. Norin, A. Vetta and H. Wu, [Large supports are required for well-supported Nash equilibria](https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2015.78). APPROX/RANDOM 2015, LIPIcs 40, 78–84.
