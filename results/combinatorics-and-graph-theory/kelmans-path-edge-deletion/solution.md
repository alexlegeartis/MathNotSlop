# Deleting a Path and an Edge Can Destroy Every Three-Vertex Path Factor

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

Kelmans asked whether deleting a three-vertex path and a further edge from a cubic graph of order divisible by six can destroy every three-vertex path factor, even when the graph is cyclically $5$-edge-connected. We give an $18$-vertex counterexample of smallest possible order. In the graph after deletion, successive leaves force one of four short sequences of paths, each of which leaves an isolated vertex.

## 1. The question

A *$P_3$-factor* partitions the vertices of a graph into triples, each of which contains a two-edge path. The paths are not required to be induced. In Problem 3.3 of his 2009 preprint, Kelmans [1] asks whether deleting the vertices of a three-vertex path $P$ and an edge $e$ that is not one of the path edges always leaves a $P_3$-factor in a cubic $3$-connected graph without triangles or squares. The divisibility assumption from the preceding discussion is that the order is a multiple of six. He also asks whether the answer is positive under the stronger requirement of cyclic $5$-edge-connectivity. Here a graph is cyclically $5$-edge-connected when every edge cut with a cycle on both sides has size at least five.

**Theorem 1.** There is a simple cubic $3$-connected graph $G$ of order $18$, girth $5$ and cyclic edge-connectivity $5$, with a three-vertex path $P$ and a disjoint edge $e$, for which $G-V(P)-e$ has no $P_3$-factor.

This refutes both versions of Problem 3.3. It does not resolve the existence question without deletions (Kelmans's Problem 1.10), or its equivalent forms in his Theorem 3.1.

## 2. The graph and its connectivity

Let $V(G)=\{0,1,\ldots,17\}$. The table lists the neighbors larger than each vertex.

$$
\begin{array}{r|l@{\qquad}r|l@{\qquad}r|l@{\qquad}r|l}
0 & 1,2,8 & 5 & 12,17 & 10 & 11 & 15 & 16,17\\
1 & 7,13 & 6 & 10,14 & 11 & 12 & 16 & \varnothing\\
2 & 10,16 & 7 & 12 & 12 & \varnothing & 17 & \varnothing\\
3 & 5,8,13 & 8 & 14 & 13 & 15 & &\\
4 & 6,7,9 & 9 & 11,16 & 14 & 17 & &
\end{array}
$$

All vertices have degree three. The list has no adjacent pair with a common neighbor and no pair with two common neighbors, excluding $3$- and $4$-cycles.

For a vertex set $S$, let $\delta(S)$ be the edges with exactly one endpoint in $S$. The following are the exact minima of $|\delta(S)|=3|S|-2|E(G[S])|$ over sets of each indicated size:

$$
\begin{array}{c|rrrrrrr}
|S|&3&4&5&6&7&8&9\\ \hline
\min|\delta(S)|&5&6&5&6&5&6&5
\end{array}
$$

The entries follow by enumerating all subsets of these sizes from the explicit adjacency list. The accompanying verifier performs this computation by counting induced edges for each subset. For sizes one and two the minima are three and four, respectively. Since $\delta(S)=\delta(V(G)\setminus S)$, every cut with both sides of size at least three has size at least five. The cut about the cycle $(4,6,10,11,9,4)$ has size five and leaves the cycle $(3,5,17,15,13,3)$ on the other side. The graph therefore has girth $5$ and cyclic edge-connectivity $5$.

If deleting up to two vertices disconnects $G$, all remaining components together have at most six edges to the deleted vertices. Each component has a boundary of at least three, so there would be two components with boundary three. Each must be a singleton, which cannot account for all remaining vertices. Thus $G$ is $3$-connected. The verifier also checks all deletions directly.

## 3. The path-factor obstruction

Take $P=(1,0,8)$ and $e=\{14,17\}$. Write $H=G-V(P)-e$. In $H$, vertex $14$ is a leaf whose neighbor $6$ has only $4$ and $10$ as other neighbors. Its path in a factor must therefore be either $(14,6,4)$ or $(14,6,10)$. Deleting that path exposes a leaf: $7$ in the first case, with neighbor $12$, or $2$ in the second case, with neighbor $16$. The next path must contain the leaf and its neighbor. The table shows the resulting four sequences, written in the order in which their paths are removed.

$$
\begin{array}{c|c|c|c}
\text{First path}&\text{Second path}&\text{Forced third path}&\text{Isolated vertex}\\ \hline
14,6,4&7,12,5&3,13,15&17\\
14,6,4&7,12,11&10,2,16&9\\
14,6,10&2,16,9&4,7,12&11\\
14,6,10&2,16,15&13,3,5&17
\end{array}
$$

In each row the first vertex of the third path is a leaf in the remaining graph, and its neighbor has just one other neighbor. The listed third path is thus forced. It leaves an isolated vertex, which cannot be covered by a three-vertex path. This exhausts all possibilities and proves the theorem.

## 4. Minimality

A nonempty cubic graph without triangles or squares has at least ten vertices: the root, its three neighbors, and their six other neighbors are all distinct. Consequently, among positive orders divisible by six below $18$, only order $12$ needs to be checked.

To exhaust the graphs of order $12$, label the root $0$, its neighbors $1,2,3$, their other neighbors $(4,5),(6,7),(8,9)$ respectively, and the remaining two vertices $10,11$. This fixes nine edges. Every cubic graph without triangles or squares admits such a labeling, without any connectivity assumption. Vertices $0,1,2,3$ already have degree three. At each vertex $x=4,\ldots,11$, in order, add just enough edges to later vertices to reach degree three. Never add an edge to a saturated vertex, or join endpoints already joined by a path of length at most three. Every valid completion follows one branch.

There are $136$ labeled completions. Each has $12\binom{3}{2}=36$ three-vertex paths and $18-2=16$ choices of $e$ not one of the path edges; edges incident with the path are included. The minimality verifier checks all $78\,336$ cases. It recursively covers the smallest uncovered vertex with each available path triple. Every case has a factor. Thus $18$ is the smallest counterexample order even without the cyclic connectivity requirement.

## AI Usage

OpenAI Dot found the example, checked it and drafted the note. Alexey Kravatskiy directs the OpenSmallProblems project and curates its results.

## Reference

[1] A. Kelmans, *Packing 3-vertex paths in cubic 3-connected graphs*, arXiv:0910.2766 ([2009](https://arxiv.org/pdf/0910.2766v1#page=10); [revised 2011](https://arxiv.org/pdf/0910.2766v2#page=10)), Problem 3.3, p. 10.
