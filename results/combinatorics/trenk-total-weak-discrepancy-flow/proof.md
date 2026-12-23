# Original question

For a finite poset $P$ on $V$, its total weak discrepancy is $$\operatorname{tw}(P)=
  \min_{\substack{f:V\to\mathbb Z\\ a<b\Rightarrow f(b)-f(a)\ge1}}
     \ \sum_{\{a,b\}:\,a\parallel b}|f(a)-f(b)| .$$ Incomparability is denoted by $a\parallel b$; the sum is over unordered distinct pairs.

> Find a fast algorithm to compute total weak discrepancy without using linear programming. *REGS 2010, Problem 4, presented by David Howard on the problem page crediting Trenk, Fishburn and Tanenbaum (Trenk, Fishburn, and Tanenbaum 2010).*



**Theorem 1**. *Given the cover arcs and incomparable pairs explicitly, one can compute $\operatorname{tw}(P)$ and an optimal integer labeling in deterministic time $M^{1+o(1)}$, where $M=|V|+\#\{\text{covers}\}+2\#\{\text{incomparable pairs}\}$. For a full comparison table the same result holds in time $(|V|^2)^{1+o(1)}$. No generic linear program is required.*





*Proof.* Write $q$ for the number of incomparable pairs. For each cover $a<b$ use an arc $a\to b$ with cost $-1$ and capacity $q+1$. For each incomparable pair use two opposite arcs, each of cost zero and capacity one. Compute a minimum-cost circulation $x$.

Every cover is forward-residual. Indeed, take a topological ordering of the cover DAG, and a prefix cut separating the endpoints of that cover. No cover arc enters the prefix, so conservation bounds all outgoing cover flow across the cut by the total incoming incomparable capacity, at most $q$. The same argument applies if all comparisons are used as arcs.

The residual network has no negative cycle because $x$ is optimal. Add a new source with a zero-cost arc to each vertex, let $d(v)$ be its shortest-path distances, and set $f(v)=-d(v)$. The distances are finite and integral, and every residual arc $a\to b$ of cost $c$ satisfies $$c+f(b)-f(a)\ge0 .$$ Forward residual cover arcs give feasible labels. Positive flow on a cover creates a reverse residual arc and forces label difference exactly one. For an incomparable pair with $f(a)<f(b)$, the flow from $a$ to $b$ is zero and the flow from $b$ to $a$ is one: the alternative in either case would make a residual arc with strictly negative reduced cost. If the labels coincide, neither direction contributes to the sum below.

Conservation gives $\sum_{a\to b}x_{ab}(f(b)-f(a))=0$. The cover contribution is $\sum_{\mathrm{cover}}x_{ab}$; the incomparable contribution is the negative of the objective at $f$. Thus the objective equals $-\operatorname{cost}(x)$. For any feasible labeling $g$, the same conservation identity has cover contribution at least $\sum_{\mathrm{cover}}x_{ab}$, and an incomparable pair contributes at least $-|g(b)-g(a)|$. So the objective at $g$ is at least $-\operatorname{cost}(x)$. This gives an exact network certificate for the labels.

Use the deterministic exact minimum-cost flow algorithm (Brand et al. 2023) and the deterministic negative-weight shortest-path algorithm (Haeupler, Jiang, and Saranurak 2025). The costs and capacities are polynomially bounded, and the residual graph has $O(M)$ arcs. With the full comparison table we can use all comparisons directly. There is no claim about obtaining all incomparable pairs from a Hasse diagram within the same bound. ◻



# Related work and implementation

Shuchat, Shull and Trenk gave the constrained circulation dual in (Shuchat, Shull, and Trenk 2011, sec. 2, equation (2.5)), and already noted that covers suffice. Their opposing incomparable flows sum to one. Retaining separate unit capacities suffices: for $x,y\in[0,1]$ replace them by $(1+x-y)/2$ and $(1-x+y)/2$, preserving the net flow and objective. The improvement here is to use the ordinary network and recover labels by shortest paths, not a new duality.

The almost-linear minimum-cost flow algorithm uses an interior-point framework internally. For a purely combinatorial implementation use the Goldberg–Tarjan cycle-canceling algorithm (Goldberg and Tarjan 1989) and Bellman–Ford instead. Their bound specializes to $O(|V|M\log^2(2|V|))$ for the present costs. Both implementations answer Problem 4; no total linear discrepancy result is asserted.

# AI Usage

OpenAI Dot reduced the older side-pair constraints to ordinary capacities, derived the residual-distance certificate, and checked the relevant algorithmic running-time bounds.

# AI Reviewers

A separate OpenAI Dot research agent checked the original scope, the cut argument and optimality certificate, and the distinction from the existing circulation dual.





Brand, Jan van den, Li Chen, Rasmus Kyng, Yang P. Liu, Richard Peng, Maximilian Probst Gutenberg, Sushant Sachdeva, and Aaron Sidford. 2023. “A Deterministic Almost-Linear Time Algorithm for Minimum-Cost Flow.” In *IEEE Symposium on Foundations of Computer Science*. <https://arxiv.org/abs/2309.16629>.





Goldberg, Andrew V., and Robert E. Tarjan. 1989. “Finding Minimum-Cost Circulations by Canceling Negative Cycles.” *Journal of the ACM* 36 (4): 873–86. <https://doi.org/10.1145/76359.76368>.





Haeupler, Bernhard, Yonggang Jiang, and Thatchaphol Saranurak. 2025. “Deterministic Negative-Weight Shortest Paths in Nearly Linear Time via Path Covers.” <https://arxiv.org/abs/2511.08551>.





Shuchat, Alan, Randy Shull, and Ann N. Trenk. 2011. “The Total Weak Discrepancy of a Partially Ordered Set.” *Ars Mathematica Contemporanea* 4: 95–109. <https://doi.org/10.26493/1855-3974.159.1f8>.





Trenk, Ann, Peter Fishburn, and Paul Tanenbaum. 2010. “Linear and Weak Discrepancy in Posets.” <https://www.dwest.web.illinois.edu/regs/discrep.html>.




