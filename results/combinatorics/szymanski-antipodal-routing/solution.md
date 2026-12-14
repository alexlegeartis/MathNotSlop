# Routing Six Exceptions to the Antipodal Permutation of a Hypercube

**Alexey Kravatskiy · 14 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

In the bidirected hypercube, suppose every vertex has a different destination and all but at most six vertices must go to their antipodes. We prove that all requests can be routed simultaneously without repeating a directed edge. More generally, for $k\ge3$ exceptions it suffices to check dimensions at most $k-1$. The reduction uses small routing tables on pairs of opposite fibers and a separate argument for the last dimension. The case of five exceptions follows from the known four-dimensional theorem. A reproducible finite check in dimension five establishes the case of six.

## The problem

In $Q_d=\{0,1\}^d$ each edge is available in both directions. Write $\bar x$ for the bitwise complement of $x$. Szymanski's conjecture [3, 4] asks whether every permutation $\pi$ of $Q_d$ admits directed paths from $x$ to $\pi(x)$, one for every $x$, with no directed edge used twice. Paths may share vertices and may traverse an edge in opposite directions. Paths of length zero are allowed. We call such a permutation *routable*. It is enough to construct arc-disjoint walks, since closed portions can be erased.

Write $\pi(x)=\overline{\sigma(x)}$. The exceptional starts are the support of the permutation $\sigma$. We may mark any set $S$ containing this support; then $\sigma(S)=S$. Let $R(d,k)$ mean that every permutation with at most $k$ exceptional starts in $Q_d$ is routable.

**Theorem 1.** For every $k\ge3$, if $R(d,k)$ holds for $1\le d\le k-1$, then it holds in all dimensions.

**Theorem 2.** In every dimension, a permutation differing from the antipodal map at six or fewer starts is routable.

Baudon, Fertin and Havel [1] established unrestricted routability in dimension four; dimensions one through three go back to Szymanski. A recent note by Davis and OpenAI Codex [2] reduces the bounded-support problem to dimension at most $2^{k-1}-1$ by merging repeated coordinate patterns. It proves the four-exception case while changing at most seven additional paths of a routing in a common coordinate order. We allow unrestricted changes to the other paths. We do not resolve the full conjecture or require shortest paths.

A basic routing sends each vertex to its antipode by flipping all coordinates in a common order. Each arc appears exactly once: its coordinate determines its position in the order, and undoing all earlier flips at its tail recovers its unique starting vertex.

## Lifting a projection

Suppose $Q_d=Q_r\times Q_m$, with $r\ge1$, and the projection to $Q_r$ is injective on $S$. Write the marked points as $(p,u_p)$, one for each marked position $p$. At unmarked positions choose $u_p$ arbitrarily. Let $\tau$ be the permutation of $Q_r$ induced by $\sigma$ on marked positions and the identity elsewhere. Our aim is to route all requests by using a routing of $p\mapsto\overline{\tau(p)}$ in one layer of the larger cube.

**Lemma 3.** If $m\ge2$ and $p\mapsto\overline{\tau(p)}$ is routable, then $\pi$ is routable.

*Proof.* First take $m=2$ or $3$. For each position $p$ choose a bijection $a_p:Q_m\to Q_m$ with $a_p(u_p)=0$. We need a prefix from $x$ to $a_p(x)$ in the fiber over $p$ and a suffix from $a_p(x)$ to $\bar x$ in the fiber over $\bar p$, for every $x\in Q_m$. The prefixes for $p$ and suffixes for $\bar p$ must be mutually arc-disjoint in the fiber over $p$, and conversely. We give the choices below.

Perform all prefixes. In layer $0$, route the projected requests $p\mapsto\overline{\tau(p)}$. In every other layer use the basic antipodal routing on $Q_r$. Then attach the suffixes at their prescribed starting points. Since the layer maps are permutations, each suffix is used once. Every unmarked token from $(p,x)$ goes to $(\bar p,\bar x)$: this includes the token with $x=u_p$ when $p$ is unmarked. A marked token goes to $(\overline{\tau(p)},\overline{u_{\tau(p)}})$, as required. Layer arcs change a different set of coordinates from fiber arcs.

Here are the choices for a pair $p,\bar p$. Number the vertices of $Q_m$ from $0$ to $2^m-1$, with bit $0$ least significant. Each list has one word per vertex $x$ in this order. The digits before the hyphen are the coordinates to flip starting at $x$ to get $a_p(x)$; those after it are the suffix flips in the opposite fiber. The second list swaps the roles of the fibers. The parameters $u,v$ are $u_p,u_{\bar p}$.


```text
m u v  First list                                 Second list
2 0 0  -01 -01 -01 -01                            -01 -01 -01 -01
2 0 1  -10 -10 0-1 0-1                            0-1 0-1 -10 -10
2 0 3  -10 01- 01- -10                            0-1 1-0 -10 01-
2 1 1  0-1 0-1 -01 -01                            0-1 0-1 -01 -01
2 1 2  1-0 0-1 01- -10                            0-1 10- 1-0 -01
2 1 3  1-0 0-1 01- -10                            0-1 1-0 -10 01-
2 3 3  0-1 01- 0-1 01-                            0-1 01- 0-1 01-
3 0 7  -210 021- 10-2 -210 0-21 021- 0-21 01-2    0-21 01-2 0-21 021- 0-21 1-20 -201 021-
3 1 6  1-02 0-12 01-2 012- 021- -012 -012 -201    0-21 1-20 -201 102- 01-2 -012 12-0 0-12
```


For an explicit check, in the row $(2,0,3)$ the two middle permutations, in order of input, are $(0,2,1,3)$ and $(1,3,2,0)$. In the first fiber the prefixes use the arcs

$$
 1\to0,\quad 0\to2,\quad 2\to3,\quad 3\to1.
$$

The suffixes from the second list use the reverse four arcs. In the second fiber the two arc sets are exchanged. In each row the same tests apply: the middle values are distinct, the marked value is zero, and in each fiber the prefix and opposite suffix lists partition the directed arcs. The accompanying `verify.py` checks every word.

Swapping the fibers and permuting bit positions cover all ordered pairs for $m=2$, and all complementary pairs for $m=3$. If two three-bit marks agree in one bit, apply the two-bit construction on the other bits, identically in both layers of the common bit. If its common value is one, flip that bit on every prefix before the two-bit construction; if zero, flip it on every suffix at the end. Both marked middle values are then zero, with no repeated arcs.

Finally every $m\ge2$ is a sum of twos and threes. Restore the deleted coordinates one block at a time. Each intermediate projection still separates the marks, so the preceding construction applies at every step. ∎

## The last coordinate

**Lemma 4.** Any $s\ge1$ distinct binary rows can be separated by at most $s-1$ coordinate columns.

*Proof.* Start with no columns. While two rows still agree in projection, add a column distinguishing them. The number of equivalence classes increases at each step, from one to at most $s$. ∎

*Proof of Theorem 1.* The ordinary antipodal permutation needs no marks. If $d\ge k+1$, retain exactly $k-1$ columns, including a separating set from Lemma 4. At least two columns remain to be restored, so Lemma 3 applies. For $d=k$ the same reasoning works if the marks can be separated by $k-2$ columns. We are left with exactly $k$ marks requiring $k-1$ columns. Write the marks as $(p,b_p)$ for a separating projection to $Q_{k-1}$ and one remaining bit.

For each pair of positions $p,\bar p$, choose a common value $c(p)=c(\bar p)$ in $\{0,1\}$. At positions with $c(p)=1$ both starting tokens flip their remaining bit before horizontal routing. At positions with $c(p)=0$ both arriving tokens flip it afterwards. This uses the two vertical arcs at each position exactly once, in opposite directions. Each horizontal layer has exactly one token at each position.

If no two marks in the full cube are antipodal, we may impose $c(p)=b_p$ on all marked positions: two marks with opposite projections necessarily agree in the last bit. This sends the marked tokens into layer zero. Route the projected permutation $p\mapsto\overline{\tau(p)}$ there by hypothesis, and use the antipodal map in layer one. A token that reaches $\bar q$ in layer zero exits with bit $1-c(\bar q)=1-c(q)$, exactly the complement of the chosen bit at $q$. The remaining tokens exit with the complementary bits to their own, since their horizontal destinations are their antipodes.

Suppose now that two marks are antipodal. Each of the $k-1$ retained columns is indispensable: some two projected marks differ only there. Choose one such edge for each direction. These edges form a forest, since a cycle in a cube uses every direction an even number of times. With $k-1$ edges on $k$ vertices this is a tree. Its two antipodal projected vertices are at distance $k-1$, so the path between them uses every edge. Translate by one full endpoint and reorder the retained coordinates. The projected marks are now the prefixes

$$
 P_j=1^j0^{k-1-j},\qquad 0\le j\le k-1,
$$

with $b_{P_0}=0$ and $b_{P_{k-1}}=1$.

Set $c(P_j)=b_{P_j}$ for the internal prefixes and extend by $c(p)=c(\bar p)$. This is consistent since no two internal prefixes are complementary. Use the basic antipodal routing in both horizontal layers, flipping the retained coordinates from left to right. Each token reaches its own antipode, and the resulting paths partition the arcs. Each internal marked path visits $(0,0)$ just after its first $j$ horizontal flips. The first endpoint starts there and the last ends there. Cut the marked paths at this common vertex and attach to the prefix from $x$ the suffix formerly belonging to $\sigma(x)$. Every segment is used once, including when a prefix or suffix is empty. This gives the required routing after erasing any closed subwalks. ∎

## A finite verification in dimension five

*Proof of Theorem 2.* Theorem 1 with $k=5$ and the published results through dimension four handle up to five exceptions in every dimension. Applying it again with $k=6$ leaves exactly six exceptions in $Q_5$. We give the finite verification explicitly; `verify.py` performs the search and independently checks all the resulting routes using only integer operations and the Python standard library.

Identify $Q_5$ with $\{0,\ldots,31\}$. Translate a marked vertex to zero by bitwise XOR. This leaves $\binom{31}{5}=169\,911$ candidate supports. For every unprocessed support $S$, take it as a representative and mark as processed all images obtained by translating any member of $S$ to zero and permuting coordinates. These operations are cube automorphisms that commute with complementation. This gives $472$ representatives. For each representative, try all $265$ derangements $\sigma$ of its six members. Thus $125\,080$ cases suffice.

For a fixed coordinate order, free the six basic paths starting in $S$ and leave all other paths in place. In their union enumerate simple directed paths from each $x\in S$ to $\overline{\sigma(x)}$. Backtrack over these lists, requiring disjoint arc sets. If no order succeeds, also free the path of one more vertex $z\notin S$ with $\sigma(z)=z$, trying all orders and all choices of $z$. The number of successful cases was

$$
 \begin{array}{lr}
 \text{six freed paths} &124\,987\\
 \text{seven freed paths} &93\\ \hline
 \text{total} &125\,080 .
 \end{array}
$$

The check does not rely on the search rejecting any particular choice. For each positive certificate, it reconstructs the walks of all $32$ tokens from their starting vertices, checks their targets and rejects any repeated ordered arc. It identifies each such arc by its tail and the coordinate flipped. This completes the finite case and hence the proof. ∎

The extra-path counts refer only to the five-dimensional verification. No uniform bound on changes outside the exceptional set is asserted after lifting.

## AI Usage
OpenAI Dot developed the reduction, constructed the routing tables, ran the finite verification and drafted this note. Alexey Kravatskiy directs the OpenSmallProblems project and curates its results.

## References

1. O. Baudon, G. Fertin and I. Havel, [Routing permutations and 2–1 routing requests in the hypercube](https://dept-info.labri.fr/~baudon/Articles/PermutationsHn-versionDAM.pdf), Discrete Applied Mathematics **113** (2001), 43–58.
2. C. Davis and OpenAI Codex, [Szymanski: every four-start perturbation of the antipode is routable](https://itsdavis.com/solved-conjectures/results/szymanski-almost-all/four-start/), Solved Conjectures, December 2026.
3. T. Szymanski, [On the permutation capability of a circuit-switched hypercube](https://experts.mcmaster.ca/scholarly-works/135591), Proceedings of the International Conference on Parallel Processing, vol. 1 (1989), I-103–I-110.
4. D. B. West, [Szymanski's conjecture: routing permutations in hypercubes](https://dwest.web.illinois.edu/regs/szymanski.html), REGS, 2008.
