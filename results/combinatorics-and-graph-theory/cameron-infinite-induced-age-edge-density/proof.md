# Nonconvergent edge density in the induced age of an infinite graph (1989/2011)

## Question
Cameron posed Problem BCC12.5 at the 1989 British Combinatorial Conference [Cameron (2001), p. 3](https://webspace.maths.qmul.ac.uk/p.j.cameron/bcc/allprobs.pdf#page=3). The word subgraphs in that list is ambiguous. His 2011 restatement [Cameron (2011), Problem 1, p. 12](https://kam.mff.cuni.cz/kamserie/clanky/2011/s995.pdf#page=12) asks whether the average edge density of labelled graphs in the age of an infinite graph has a limit; his accompanying May 2011 exposition [Cameron's May 2011 exposition](https://cameroncounts.wordpress.com/2011/05/19/graph-limits-and-random-graphs/) explicitly defines the age using induced subgraphs. It also asks about convergence of the frequencies of all finite induced graphs.

> **Paraphrase of the original question.** Does the average edge density of distinct labelled induced $n$-vertex subgraphs of every infinite graph converge as $n$ tends to infinity?
>
> [Original source](https://kam.mff.cuni.cz/kamserie/clanky/2011/s995.pdf#page=12)

For a countably infinite simple graph $G$, let $\mathcal A_n(G)$ be the set of distinct graphs on $[n]$ that embed inducedly in $G$. Set
$$
 d_n(G)=\frac{1}{|\mathcal A_n(G)|}\sum_{H\in\mathcal A_n(G)}
 \frac{|E(H)|}{\binom n2}.
$$
Relabelling invariance makes this exactly the probability of edge $12$ in a uniformly chosen member of $\mathcal A_n(G)$.

**Theorem.** There is a countably infinite graph $G$, a disjoint union of finite graphs, such that $\liminf_n d_n(G)=0$ and $\limsup_n d_n(G)>0$.


## Construction and counting
Let $\mathcal R(n,g)$ be the set of labelled $4$-regular simple graphs on $[n]$ of girth greater than $g$. McKay, Wormald and Wysocka [McKay–Wormald–Wysocka (2004), Corollary 2](https://doi.org/10.37236/1819) give, for fixed $g\ge3$,
$$
 |\mathcal R(n,g)|\sim
 \frac{(4n)!}{(2n)!\,2^{2n}(4!)^n}
 \exp\left(-\sum_{r=1}^g\frac{3^r}{2r}\right).
$$
Stirling's formula implies that there is an absolute $C_0>0$ such that, for every fixed $g$, all sufficiently large $n$ satisfy
$$
 |\mathcal R(n,g)|\ge e^{-C_0n}n^{2n}.
$$
The threshold may depend on $g$.

Choose recursively strictly increasing integers $n_0=3,n_1,n_2,\ldots$. Stage $j$ consists of disjoint copies of all graphs in $\mathcal R(n_j,n_{j-1})$ when $j$ is odd, and of their complements when $j$ is even. Isomorphic duplicates may be omitted. Let $G$ be the disjoint union of these stages. At each step choose $n_j$ sufficiently large in terms of $n_{j-1}$, as specified below. In particular enforce the regular-graph lower bound with $n=n_j$, $g=n_{j-1}$. The current stage by itself then implies
$$
 |\mathcal A_{n_j}(G)|\ge e^{-C_0n_j}n_j^{2n_j}.
$$

Fix a stage, and abbreviate $n=n_j$, $M=n_{j-1}$. An induced embedding of $H\in\mathcal A_n(G)$ partitions its vertices according to the host finite blocks. Call a part active if its host belongs to stage $j$, and inactive otherwise. Earlier hosts have order at most $M$. A later host is a graph of girth greater than $n$ or its complement, so any restriction to at most $n$ vertices is a forest or a complement of a forest. Thus the inactive parts are small graphs (order at most $M$), forests, or complements of forests. Active parts have maximum degree at most $4$ at odd stages; their complements have maximum degree at most $4$ at even stages. There are no edges between parts. This classification needs no uniqueness of the embedding.

On a fixed labelled $k$-set, the number of maximum-degree-$4$ graphs or of their complements is bounded by $A^k k^{2k}$ for an absolute $A\ge1$: a graph has at most $2k$ edges, and
$\sum_{r\le2k}\binom{\binom k2}{r}\le A^k k^{2k}$ by the standard binomial estimate, enlarging $A$ for small $k$.
The number of forests is at most $(k+1)^{k-1}\le e k^k$: choose a root for each tree and adjoin a single vertex adjacent to those roots to obtain a labelled tree. A complement has the same count. For $k\le M$ arbitrary graphs number at most $2^{Mk/2}$. Hence inactive possibilities are bounded by $B_M^k k^k$, with $B_M=3\max(e,2^{M/2})$. Require $B_M\le\sqrt{n_j}$ when choosing $n_j$; this is compatible with the regular-graph lower bound, since $M$ is fixed then.

Suppose a witness embedding has $t$ inactive vertices, $q=n-t$ active vertices, and ordered active and inactive block sizes $k_1,\ldots,k_a$ and $\ell_1,\ldots,\ell_b$ (positive, with respective sums $q,t$). Empty lists are permitted. For fixed lists the number of represented labelled graphs is at most
$$
\begin{aligned}
 & \frac{n!}{\prod_i k_i!\prod_s\ell_s!}
 \prod_i A^{k_i}k_i^{2k_i}\prod_s B_M^{\ell_s}\ell_s^{\ell_s}\\
 &\qquad\le e^n A^nB_M^t n^{2n-t}
 \prod_i(k_i/n)^{k_i},
\end{aligned}
$$
using $n!\le n^n$ and $r!\ge(r/e)^r$.
There are at most $2^n(n+1)$ pairs of lists and choices of $t$, since each list is a composition. Dividing by the lower bound on $|\mathcal A_n(G)|$ and absorbing the fixed exponential factors proves that for any nonempty designated collection $\mathcal S$ of lists, the uniform probability of graphs admitting any witness in $\mathcal S$ is at most
$$
 e^{Cn}\max_{\mathcal S}
 \left[n^{-t/2}\prod_i(k_i/n)^{k_i}\right],
$$
where $C$ is absolute. An empty collection has probability zero. The product for an empty list is $1$. This union bound is over representations of labelled graphs, and is valid even when a graph has many witnesses.

## Two density regimes
For fixed $\varepsilon>0$, the estimate above bounds the probability of admitting a witness with $t\ge\varepsilon n$ by $e^{Cn}n^{-\varepsilon n/2}=o(1)$ as $j\to\infty$.

At odd stages, outside this exceptional event, any witness gives
$$
 |E(H)|\le 2n+\binom{t}{2}\le 2n+\frac{\varepsilon^2 n^2}{2}.
$$
Since density is bounded by $1$, taking means gives $\limsup_{j\ {\rm odd}}d_{n_j}\le\varepsilon^2$ for every $\varepsilon>0$. Thus $d_{n_j}\to0$ on odd stages.

At even stages fix $\delta\in(0,1)$ small enough that $\delta^{1/2}<e^{-C-2}$. Consider lists with all $k_i\le\delta n$. If $t\ge n/2$, the probability bound above is at most $e^{Cn}n^{-n/4}=o(1)$. Otherwise $\sum_i k_i>n/2$, so the product is at most $\delta^{n/2}$, and the bound is at most $e^{-2n}$. With probability tending to one, therefore, no witness has all active parts of size at most $\delta n$. Since a witness exists, it has an active part of size $k>\delta n$. Its complement has maximum degree at most $4$, so it has at least $\binom k2-2k$ edges. Consequently
$$
 \frac{|E(H)|}{\binom n2}\ge\frac{k(k-5)}{n(n-1)}
 \ge \frac{\delta^2}{2}
$$
for all sufficiently large $n$. Taking means yields $\liminf_{j\ {\rm even}}d_{n_j}\ge\delta^2/2>0$. The two subsequences prove the theorem.

Each stage is finite and their union is countable. Its induced age has the joint embedding property, as required for Cameron's formulation. Thus the theorem also refutes convergence of all finite induced-graph frequencies, already for the single edge.

## Related Work
Hatami, Janson and Szegedy [Hatami–Janson–Szegedy (2018)](https://doi.org/10.1002/jgt.22152) obtain convergence under uniqueness of the maximum-entropy limiting graphon. Their theorem is a sufficient condition and is consistent with the construction above. The related planar question posed in 2015 [Zaimi (2015)](https://mathoverflow.net/questions/215750) concerns the normalization by $n$, not by $\binom n2$; a separate submitted counterexample dated December 23, 2026 is indexed at [Left to Solve](https://lefttosolve.com/p/mo-215750). In the present normalization every planar age has limiting density zero by the planar edge bound. We answer only the explicitly induced-age formulation of Cameron's question, not the ordinary non-induced-subgraph interpretation of the earlier wording.

## AI Usage
An OpenAI research agent developed the construction and counting proof and checked the sources and relevant literature.

## AI Reviewers
An independent OpenAI Dot agent checked the original 2011 formulation, the high-girth enumeration, the partition count, the two limiting arguments, and related literature. No Lean formalization is claimed.
