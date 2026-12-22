# Original questions

For a simple graph $G$, write $L(G)$ for its line graph and $h(G)$ for the least $j\ge0$ such that the $j$-fold iterated line graph of $G$ is Hamiltonian. A dominating closed trail, or DCT, is a closed trail whose vertices meet every edge of $G$. A single vertex counts as a closed trail. A graph is $N_1^2$-locally connected if, for every vertex $v$, the vertices at distances one or two from $v$ induce a connected subgraph.

In Section 3 of their 2008 technical report, published in 2009, Holub and Xiong (Holub and Xiong 2009) made three conjectures:

1.  Every connected $N_1^2$-locally connected graph has a DCT.

2.  Every connected $N_1^2$-locally connected graph has $h(G)\le1$.

3.  Every $2$-connected graph in which each edge is on a cycle of length at most five has $h(G)\le1$.

> … every edge of $G$ belongs to a cycle of length at most $5$, then $G$ has a DCT. *[Holub and Xiong’s 2013 REGS restatement of Conjecture 3](https://dwest.web.illinois.edu/regs/domtrail.html).*

# Related Work

Harary and Nash-Williams (Harary and Nash-Williams 1965) proved that, for a graph with at least three edges, a DCT exists exactly when the line graph is Hamiltonian. Lai (Lai 1991) proved the DCT assertion with four in place of five. Holub and Xiong (Holub and Xiong 2009, Theorem 6) proved $h(G)\le2$ under the length-five hypothesis; the construction below shows that this bound is sharp. Lai, Li, Shao, and Xiong (Lai et al. 2010) proved the existence of a connected even $[2,4]$-factor under the additional claw-free hypothesis.



**Theorem 1**. *There is a connected, simple, $2$-connected graph $H$ on twelve vertices that is $N_1^2$-locally connected, has every edge on a $5$-cycle, and has no dominating closed trail. It has $h(H)=2$.*





*Proof.* Start with the path $0$–$1$–$2$–$3$. Add two length-three paths from $0$ to $2$ and two length-three paths from $1$ to $3$, using distinct new internal vertices for all four paths. Call these the ears. Each ear and the corresponding two edges of the original path form a $5$-cycle, and these four cycles include every edge.



See the diagram in the PDF.



To check $N_1^2$-local connectivity at a vertex $v$, it suffices to connect its neighbors in the punctured radius-two ball, since any vertex at distance two has a neighbor at distance one. In particular, if two edges incident to $v$ lie on a common cycle of length at most five, their other endpoints are connected inside this ball: the complementary path has length at most three, and every internal vertex on it is adjacent to one of these endpoints.

At an internal vertex of an ear, its two incident edges lie on a common $5$-cycle. At $0$, the neighbor $1$ is linked to both ear neighbors by the two $5$-cycles on the $0$–$2$ side. At $1$, the neighbors $0$ and $2$ are linked by the $5$-cycle using either $0$–$2$ ear, and its two ear neighbors are each linked to $2$ by the corresponding $1$–$3$ cycle. Reflection of the path treats $2$ and $3$. This proves $N_1^2$-local connectivity. A cut vertex would have neighbors in different components after its deletion, impossible by this local connectivity; hence $H$ is $2$-connected.

Suppose a DCT exists. It is not a single vertex, since the four ear middle edges are disjoint. To dominate any ear’s middle edge, it visits one of its two internal vertices. That vertex has degree two in $H$, so the trail uses both its incident edges. Applying the same argument to the other internal vertex shows that the trail uses the whole ear. Thus all four ears are used. Their union already has even degree at every vertex, so the set of original path edges used by the trail must also have even degrees. No nonempty subset of the edges of a path has this property. The trail is therefore exactly the four ears, which form two vertex-disjoint $6$-cycles. This contradicts connectedness.

Finally, $h(H)>1$: neither a Hamiltonian cycle in $H$ nor one in $L(H)$ is possible (the former is itself a DCT, and the latter implies a DCT by (Harary and Nash-Williams 1965)). Holub and Xiong’s length-five bound gives $h(H)\le2$. ◻



# AI Usage

One OpenAI Dot research agent found a larger counterexample using a forced odd-degree hub. A separate agent found the twelve-vertex construction used here, and the first agent established its punctured-ball connectivity and prepared the note.

# AI Reviewers

The two agents cross-checked the ear-parity proof, the punctured-ball argument, and the correspondence with the three numbered conjectures. The priority check also compared the 2008 technical report with the 2013 REGS reformulation.





Harary, Frank, and C. St. J. A. Nash-Williams. 1965. “On Eulerian and Hamiltonian Graphs and Line Graphs.” *Canadian Mathematical Bulletin* 8 (6): 701–9. <https://doi.org/10.4153/CMB-1965-051-3>.





Holub, Přemysl, and Liming Xiong. 2009. “On Distance Local Connectivity and the Hamiltonian Index.” *Discrete Mathematics* 309 (9): 2798–2807. <https://iti.mff.cuni.cz/series/2008/406.pdf#page=19>.





Lai, Hong-Jian. 1991. “Graphs Whose Edges Are in Small Cycles.” *Discrete Mathematics* 94: 11–22. <https://doi.org/10.1016/0012-365X(91)90302-I>.





Lai, Hong-Jian, Mingchu Li, Yehong Shao, and Liming Xiong. 2010. “Spanning Eulerian Subgraphs in $N^2$-Locally Connected Claw-Free Graphs.” *Ars Combinatoria* 94: 191–99. <https://math.bit.edu.cn/docs/2019-03/277a930fe3424c26aad313b3acd8180c.pdf>.




