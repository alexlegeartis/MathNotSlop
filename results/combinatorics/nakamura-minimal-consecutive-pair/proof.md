# Original question

A permutation contains a pattern consecutively if one of its consecutive blocks has the relative order of that pattern. Write $\operatorname{av}_n(\mathcal B)$ for the number of permutations of $[n]$ avoiding every pattern in $\mathcal B$ consecutively. In Conjecture 4 of (Nakamura 2011, sec. 5, p. 12 of arXiv v1), Brian Nakamura asked whether $$P=12\cdots(k-2)\,k\,(k-1),\qquad
 R=12\cdots(k-3)\,(k-1)\,k\,(k-2)$$ satisfy $\operatorname{av}_n(\{P,R\})\le\operatorname{av}_n(\mathcal B)$ for every two-element set $\mathcal B\subset S_k$ and every $n$.



**Theorem 1**. *Let $k\ge6$ and $$Q=1\,3\,4\,2\,5\,6\cdots(k-2)\,k\,(k-1),$$ with the substring from $5$ to $k-2$ empty for $k=6$. The pair $\{P,R\}$ minimizes avoidance for every $n<2k-1$. At $n=2k-1$, the minimum is attained by $\{P,Q\}$ and equals $$n!-2k\,\frac{n!}{k!}+4k.$$ At this length $\operatorname{av}_n(\{P,R\})-\operatorname{av}_n(\{P,Q\})=k(k-1)$.*





*Proof.* Two overlapping occurrences must induce the same order on their shared positions. Every proper prefix of $P$ or $R$ increases, while every suffix of length at least two of either ends in a descent. Thus occurrences in $\{P,R\}$ cannot overlap in two or more positions. The same holds for $\{P,Q\}$. A proper suffix of $Q$ starting at position two or three is not smallest at its first position; every prefix of $P$ or $Q$ is. Every other proper suffix of $Q$, like every proper suffix of $P$, increases except for the terminal swap of its two largest entries. This cannot match an increasing prefix of $P$, an increasing prefix of $Q$ of length two or three, the prefix $1342$ of length four, or a longer proper prefix of $Q$, whose descent is at position three.

If $n<2k-1$, every pair of distinct possible occurrence windows has at least two positions in common. Occurrence events for $\{P,R\}$ are therefore disjoint, and the union bound shows $\{P,R\}$ minimizes avoidance. This also covers $n<k$, for which there are no windows.

Now set $n=2k-1$. There are $k$ starts, and $n!/k!$ permutations per specified pattern and start. For either displayed pair, two occurrences can coexist only at starts $1$ and $k$, so there are no triple intersections. In general, if the first window has terminal rank $a$ and the last window has initial rank $b$, the number of simultaneous occurrences at these starts is $$M(a,b)=\binom{a+b-2}{a-1}\binom{2k-a-b}{k-a}.$$ The two factors interleave the chains below and above the single shared position. Since every pattern used here has initial rank $1$, the four two-event intersections sum to $4k$ for $\{P,Q\}$, whose terminal ranks are both $k-1$. They sum to $2[k+\binom{k+1}{2}]$ for $\{P,R\}$, whose terminal ranks are $k-1,k-2$. This proves the claimed difference.

It remains to show that no other pair yields a smaller avoidance count at this length. Fix any two distinct patterns of length $k$, and let $N$ count their occurrence starts in a permutation. There is at most one pattern per start, so the exact excess of the avoidance count over $n!-2kn!/k!$ is $\sum(N-1)_+$, summed over the $n!$ permutations.

Call an ordered pair of patterns exceptional if their terminal and initial ranks $(a,b)$ are $(1,k)$ or $(k,1)$. For all other ordered pairs $M(a,b)\ge k$. If both ranks are internal, this follows from $\binom{x+y}{x}\ge x+1$ for $x,y\ge1$, giving $M(a,b)\ge a(k-a+1)\ge k$. If either rank is extreme, one chain of length $k-1$ interleaves with a nonempty chain on one side of the shared position unless the pair is exceptional. In the exceptional cases $M(a,b)=1$.

In each permutation draw the edge between starts $1,k$ if both are occurrence starts. Draw either of the edges $1,k-1$ and $2,k$ if its two starts carry an exceptional ordered pair. The three possible edges form a path on four vertices, so at most $(N-1)_+$ edges can be drawn. An exceptional ordered pair always has a common suffix and prefix order on two positions: both decrease for $(1,k)$, both increase for $(k,1)$. The orders on the two windows then glue, by interleaving their private chains separately in the gaps of the shared order. Thus each exceptional ordered pair contributes at least $2k-1$ permutations at each of the two shorter-shift edges, because the one unused position can be inserted at any rank. At each edge the four ordered pattern types give disjoint cases. If $e$ of these types are exceptional, the total number of drawn edges over all permutations is at least $$k(4-e)+e+2(2k-1)e\ \ge\ 4k.$$ The pair $\{P,Q\}$ has exactly this excess and therefore attains the global minimum. ◻



For example, at $k=6,n=11$, the conjectured pair $\{123465,123564\}$ has $39{,}251{,}574$ avoiders; the pair $\{123465,134265\}$ has $39{,}251{,}544$.

# Related work and scope

Overlap compatibility and the counting of orders extending overlapping patterns are standard ingredients of the cluster method (Goulden and Jackson 1979; Nakamura 2011). The proof uses the union bound and a path of three coexistence tests to obtain a sharp lower bound for all competing pairs at one exact length. Sellitto (Sellitto 2026) refuted the separate *maximal*-pair Conjecture 3 by a Lean-certified example. We address only Conjecture 4 and do not claim a minimum formula at later lengths or classify all minimizing pairs.

# AI Usage

OpenAI Dot selected and traced the question to the original preprint, developed the terminal-rank construction and the path bound, and wrote the proof. Neither the counterexample nor the minimum uses a machine search or a formal proof.

# AI Reviewers

A separate OpenAI reviewer independently checked the original quantifiers, the overlap exclusion and interleaving counts, and the path bound including the two exceptional endpoint cases.





Goulden, Ian P., and David M. Jackson. 1979. “An Inversion Theorem for Cluster Decompositions of Sequences with Distinguished Subsequences.” *Journal of the London Mathematical Society* s2-20 (3): 567–76. <https://doi.org/10.1112/jlms/s2-20.3.567>.





Nakamura, Brian. 2011. “Computational Approaches to Consecutive Pattern Avoidance in Permutations.” *Pure Mathematics and Applications* 22 (2): 253–68. <https://arxiv.org/abs/1102.2480>.





Sellitto, Mike. 2026. “A Counterexample to Nakamura’s Conjecture on the Maximal Pair of Consecutive Patterns.” Palomar Registry, PALOMAR-2026-11-30-000016. <https://github.com/mikesellitto/consecutive-pattern-pairs>.




