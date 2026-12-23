# Original question

A unichain in a product of two posets is a chain with one fixed coordinate. Tovey and West (Tovey and West 1985, 52) asked whether there is always a minimum chain decomposition such that

> every chain is the union of two unichains, with the top of one being the bottom of the other.

Reading a chain in increasing order, call it *one-turn* if its successive steps change a single coordinate at a time and the coordinate being changed switches at most once. This admits singleton chains and individual unichains, and is equivalent to the proposed form. We refute the claim even for coverings, which may have overlapping chains.

# A product with cover numbers six and seven

Let $P$ have Hasse edges $0<1<2<3$, $2<5$, $1<4$, and let $Q$ have Hasse edges $0<1<2$, $1<3$. Write $ij$ for $(i,j)\in P\times Q$. The following partition into six chains is listed in increasing order: $$\begin{array}{c|l}
1&02,12,22,32\\
2&03,13,43\\
3&01,11,21,23,53\\
4&40,41,42\\
5&00,10,20,30,31,33\\
6&50,51,52
\end{array}$$ Assign the strictly order-increasing levels $(0,1,2,3,2,3)$ in $P$ and $(0,1,2,2)$ in $Q$. The sum levels 3 and 4 give the six-element antichains $$A=\{12,13,21,41,30,50\},\qquad B=\{22,23,42,43,31,51\}.$$ Thus six is optimal for ordinary chains. All chains in the display except chain 3 already have at most one turn. Splitting off its last point $53$ gives a seven-chain one-turn partition.

Suppose that six one-turn chains cover the product. Each contains one member of $A$ and one of $B$, and each member is used exactly once. The four elements $32,33,52,53$ form another antichain, so they require four chains. The chains through $42$ and $43$ cannot meet these four elements because first coordinate 4 is incomparable with 3 and 5. Thus every chain through $22,23,31,51$ also meets the four-element antichain.

The only ways to continue $30$ and $50$ into $B$ are to $31$ and $51$, respectively. Consequently $21$ must continue to $22$ or $23$, and its chain then continues to the four-element antichain. These two steps change the second coordinate and then the first: the second coordinate at $22$ or $23$ is maximal. The chain through $21$ therefore cannot also include $11$, since doing so adds a preceding first-coordinate step and forces two turns. These statements also hold for subsequences of a chain: if two comparable points agree in one coordinate, all intermediate points agree in that coordinate too.

The other five chains cannot cover $11$ either. The anchors $30$ and $50$ are incomparable with $11$. For $j=2,3$, the point $0j$ is comparable with only $1j$ in $A$, and is incomparable with $11$. Thus the chains through $12$ and $13$ each contain a point incomparable with $11$. Finally $40$ is comparable with only $41$ in $A$, and is incomparable with $11$. The point $11$ would be uncovered, proving optimality of the seven-chain partition.

# An unbounded deficit with connected factors

For $k\geq1$ let $P_k$ consist of $k$ disjoint copies of $P$ with a new common least point. Both $P_k$ and $Q$ are rooted tree posets. A chain cannot meet two different copies of $P\times Q$ inside $P_k\times Q$. Restriction to one copy preserves the one-turn property, since any deleted points occur only at the beginning. Thus the ordinary and one-turn covering numbers are at least $6k$ and $7k$.

For equality take the displayed partitions in all copies, using the split form in the one-turn case. For each second-coordinate value $j$, prepend the pair consisting of the new minimum and $j$ to the chain starting at $0j$ in the first copy. These four chains already start with a first-coordinate step, so no additional turn is created. This gives partitions attaining both lower bounds on $24k+4$ points.

# Related work and scope

Tovey and West’s weaker question $d=a$ asks for a minimum decomposition whose steps change one coordinate at a time, with no bound on the number of switches (Tovey and West 1985, Theorem 1 and p. 52). Our displayed minimum decomposition already has this property, so the weaker question is not answered here. The separate Saks–West semiantichain conjecture compares maximum semiantichains with minimum covers by unichains, not with one-turn chains. Bosek, Felsner, Knauer and Matecki had already refuted that conjecture (Bosek et al. 2016). The result here concerns the stronger chain-decomposition question explicitly stated on p. 52.

# AI Usage

OpenAI Dot screened the published question and related literature, used an exact finite cover search to find the small product, and replaced that search by the antichain proof and connected amplification above. The theorem does not depend on the computation.

# AI Reviewers

A separate OpenAI research agent checked the original question, the six-chain partition, both forced antichain matchings, the two-turn obstruction, and the exact connected extension.





Bosek, Bartłomiej, Stefan Felsner, Kolja Knauer, and Grzegorz Matecki. 2016. “On the Duality of Semiantichains and Unichain Coverings.” *Order* 33 (1): 29–38. <https://doi.org/10.1007/s11083-015-9348-x>.





Tovey, Craig A., and Douglas B. West. 1985. “Networks and Chain Coverings in Partial Orders and Their Products.” *Order* 2 (1): 49–60. <https://www.dwest.web.illinois.edu/pubs/netwch.pdf>.




