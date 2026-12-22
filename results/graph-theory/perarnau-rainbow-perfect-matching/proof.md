# Perarnau's Rainbow Perfect Matching Question (2016)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

## Original question

> Does every $d$-regular bipartite graph whose edge colouring uses each colour at most $d/100$ times admit a rainbow perfect matching? *Paraphrase of [Perarnau, Problem 12 (2016), p. 3](https://web.math.princeton.edu/~pds/barbados2016/openproblems.pdf#page=3).*

## Related Work

At the 2016 Barbados Graph Theory Workshop, Perarnau asked whether a $d$-regular bipartite graph whose colour classes have size at most $d/100$ must have a rainbow perfect matching (Perarnau 2016, Problem 12). The colour bound is global, not at each individual vertex. Cano, Perarnau and Serra also asked the corresponding question with at most two edges of each colour (Cano, Perarnau, and Serra 2017, Question (a), p. 3). By contrast, the positive result of Coulson and Perarnau (Coulson and Perarnau 2019) applies to balanced bipartite graphs with minimum degree at least half the size of one side. The examples below have $d^2+1$ vertices on each side.



**Theorem 1**. *For every integer $d\geq2$, there is a connected simple $d$-regular bipartite graph with a proper edge-colouring in which no colour occurs more than twice and no perfect matching is rainbow.*



## Proof

Take $d$ disjoint copies of $K_{d,d}$, indexed by $i\in\{1,\ldots,d\}$. In copy $i$, delete an edge $a_i b_i$, with $a_i$ on the left and $b_i$ on the right. Add a new left vertex $x$, a new right vertex $y$, and the edges $xb_i$ and $a_i y$ for each $i$. There is no edge $xy$. The two new vertices have degree $d$, and every deleted incidence is restored by one new edge. The graph is simple, connected and $d$-regular. Give the pair $xb_i,a_i y$ a new colour $i$ and use a distinct fresh colour for every other edge. Each repeated colour is on two disjoint edges, so the colouring is proper.

Let $F$ be any perfect matching. It matches $x$ to $b_i$ in some copy $i$. The remaining vertices of that copy consist of $d$ left vertices and $d-1$ right vertices. The only other edge leaving the copy is $a_i y$, so $F$ must also contain $a_i y$. Both edges have colour $i$, and $F$ is not rainbow.

This proves the claim. In particular $2\leq d/100$ for $d\geq200$. In the opposite direction, if each colour appears at most once, any perfect matching is rainbow, and Hall’s theorem ensures a perfect matching for every positive-degree regular bipartite graph.

## AI Usage

OpenAI Dot developed the construction by using the equality of the two boundary-edge indicators of a balanced block in a perfect matching. The proof uses no computation.

## AI Reviewers

An independent OpenAI Dot reviewer checked the original two colour bounds, the simplicity, regularity and proper colouring of the constructed graph, and the balanced-block argument forcing a repeated colour in every perfect matching.

## References




Cano, Pilar, Guillem Perarnau, and Oriol Serra. 2017. “Rainbow Spanning Subgraphs in Bounded Edge-Colourings of Graphs with Large Minimum Degree.” <https://upcommons.upc.edu/bitstream/handle/2117/111531/journal_rainbow.pdf#page=3>.





Coulson, Matthew, and Guillem Perarnau. 2019. “Rainbow Matchings in Dirac Bipartite Graphs.” *Random Structures & Algorithms* 55 (2): 271–89. <https://doi.org/10.1002/rsa.20835>.





Perarnau, Guillem. 2016. “Problem 12 in Open Problems for the Barbados Graph Theory Workshop 2016.” Workshop problem list, p. 3. <https://web.math.princeton.edu/~pds/barbados2016/openproblems.pdf#page=3>.
