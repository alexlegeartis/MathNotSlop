# Original Question

A caterpillar is a tree having a path containing at least one endpoint of every edge. Its nonleaf vertices induce a path, a singleton, or the empty graph. A decomposition partitions edges into connected caterpillar trees, and the caterpillar-thickness $\theta_{\mathbf C}(G)$ is the smallest number of pieces. Liu and West conjectured that $\theta_{\mathbf C}(G)\le\lfloor n/g\rfloor$ for 2-connected graphs of order $n$, girth $g$, and $n\ge\max\{6,g^2/2\}$ (Liu and West 2008, abstract and introduction).

# Related Work

Liu and West proved the conjectured bound for 2-connected outerplanar graphs and gave examples of equality there (Liu and West 2008, Theorem 7 and Example 4). They also showed how the spine of a caterpillar limits its use of branches in a subdivided star (Liu and West 2008, Example 3). The counterexamples below are 2-connected but not outerplanar. They address the exact integer bound, not a possible ceiling replacement or the best asymptotic coefficient.

# Parallel Paths

Let $T_k$ consist of $k$ internally vertex-disjoint $u$-$v$ paths of length three. The $i$-th branch is $u a_i b_i v$. For $k\ge2$ it has $2k+2$ vertices and girth six, since every cycle uses two complete branches. It is 2-connected: deleting a hub leaves the remaining branches attached to the other hub, and deleting any internal vertex leaves an intact branch connecting the hubs and the surviving part of the broken branch attached to one hub.



**Theorem 1**. *For $k\ge4$, $\theta_{\mathbf C}(T_k)=\lceil k/3\rceil$. In particular, if $k=3r+1$ and $r\ge3$, then $n=6r+4>6^2/2$, but $\theta_{\mathbf C}(T_k)=r+1>\lfloor n/6\rfloor=r$.*



Mark the $k$ middle edges $a_i b_i$. A caterpillar containing neither hub lies in one residual branch and contains at most one mark. With only one hub, say $u$, each marked edge must connect through $u a_i$. Three such edges would give $u$ three nonleaf neighbors, incompatible with a caterpillar.

If a caterpillar contains both hubs, its unique $u$-to-$v$ path is one complete branch, and hence contributes one mark and one nonleaf neighbor at each hub. No other branch can occur in full. Every other marked edge must attach to one hub, and at most one additional mark can attach at each hub: otherwise the hub would again have three nonleaf neighbors. In all cases a caterpillar contains at most three marks, so at least $\lceil k/3\rceil$ pieces are necessary.

For the matching upper bound, partition the branches into $\lceil k/3\rceil$ groups of at most three. In each group put one full branch, the first two edges of the second branch if present, and the last two edges of the third branch if present into one path. For each truncated branch put its remaining outer edge in the next group’s path, taking the groups cyclically. There are at least two groups. Each transferred edge attaches a new leaf at a hub of the receiving path, so each piece is a caterpillar. Every edge is used exactly once, completing the proof.

# AI Usage

An OpenAI research agent found the two-hub counterexample, the bound on marked edges per piece, and the attaining decomposition. The proof uses no computer search.

# AI Reviewers

A separate OpenAI researcher independently checked the original 2-connected conjecture and the connected caterpillar definition, the girth and connectivity of the examples, the count of marked edges, and the explicit optimal decomposition.





Liu, Qi, and Douglas B. West. 2008. “Tree-Thickness and Caterpillar-Thickness Under Girth Constraints.” *Electronic Journal of Combinatorics* 15 (1): R93. <https://doi.org/10.37236/817>.




