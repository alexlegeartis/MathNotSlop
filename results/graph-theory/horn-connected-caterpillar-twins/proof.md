# Original question

Paul Horn presented the following as Problem 5 at REGS 2012 (Horn 2012):

> How large of a pair of isomorphic edge-disjoint connected subgraphs is guaranteed to occur in an $n$-vertex caterpillar? *REGS 2012, Problem 5; presented by Paul Horn. (Horn 2012)*

A caterpillar is a tree obtained from a path, its spine, by attaching leaves. Call two connected, isomorphic, edge-disjoint subgraphs *twins*; they are allowed to share vertices. Let $t(C)$ be their maximum common number of edges in a caterpillar $C$, and $f(n)=\min_{|V(C)|=n}t(C)$.

# Related Work

The REGS 2012 results page credits Lawrence (Lars) Erickson and Paul Horn with bounds $c(m/\log m)^{2/3}$ and $C m^{2/3}(\log m)^{1/3}$ for the corresponding $m$-edge extremum (West 2012a); the participant report gives the same bounds (West 2012b, 27). Since $m=n-1$, these establish the exponent up to logarithmic factors. Unrestricted edge-disjoint isomorphic subgraphs were studied by Lee, Loh and Sudakov (Lee, Loh, and Sudakov 2013); their extremum does not require connectedness. For our upper bound we use the classical Erdős–Turán construction (Erdős and Turán 1941).



**Theorem 1**. *For every $n\ge 3$, $f(n)\ge(n/16)^{2/3}$. For every $n\ge729$, $f(n)\le19n^{2/3}$. In particular $f(n)=\Theta(n^{2/3})$.*



# Lower bound

Write $v_1,\ldots,v_s$ for the spine of a caterpillar $C$, and let $a_i$ count the leaves attached to $v_i$. Put $W=\max_i a_i$, $L=\sum_i a_i=n-s$, and $t=t(C)$. Splitting the spine path and the largest attached star into twins yields $$t\ge\lfloor(s-1)/2\rfloor,\qquad t\ge\lfloor W/2\rfloor.$$ Also $t\ge1$ if $n\ge3$, since any two edges give such a pair. It follows that $s\le2t+2\le4t$ and $W\le2t+1\le3t$. If $W=0$ or $L<4W$, then $n\le16t$.

Otherwise let $k$ be the first index at which the prefix leaf mass reaches $L/2$. The leaf masses $L_-$ on indices at most $k$ and $L_+$ on the other indices satisfy $L_-\ge L/2$ and $L_+\ge L/2-W\ge L/4$. For each $d=1,\ldots,s-1$, the indices $i$ satisfying $1\le i\le k<i+d\le s$ form an interval $I_d$, which may be empty. The subpaths indexed by $I_d$ and $I_d+d$ lie on different sides of the cut. For each corresponding pair add $\min(a_i,a_{i+d})$ attached leaves to each subpath. Whenever $I_d\ne\varnothing$, this gives connected, isomorphic, vertex-disjoint subgraphs. Therefore $$(s-1)t\ge \sum_{d=1}^{s-1}\sum_{i\in I_d}\min(a_i,a_{i+d})
\ge \frac1W\sum_{i\le k<j}a_i a_j
=\frac{L_-L_+}{W}\ge\frac{L^2}{8W},$$ using $\min(x,y)\ge xy/W$ when $0\le x,y\le W$. Thus $L\le \sqrt{96}\,t^{3/2}$, and in either case $n\le16t^{3/2}$.

# Upper bound

For $n\ge729$, choose by Bertrand’s postulate an odd prime $p$ with $\lfloor n^{1/3}\rfloor\le p\le2\lfloor n^{1/3}\rfloor$. Use a spine of $s=2p^2<n$ vertices indexed $0,\ldots,s-1$. Distribute exactly $n-s$ leaves as evenly as possible among the $p$ centers $$b_i=2pi+(i^2\bmod p),\qquad 0\le i<p.$$ The centers are increasing since $b_{i+1}-b_i\ge p+1$. There are at most $W=\lceil(n-s)/p\rceil\le2n^{2/3}+1$ leaves at each center and no attached leaves elsewhere.

All positive differences of centers are distinct (Erdős and Turán 1941). Indeed, if $b_i-b_j=b_k-b_l>0$, then $i-j=k-l$, because the difference of the residual terms has absolute value at most $2p-2$. Reducing modulo $p$ and canceling $i-j\ne0\bmod p$ gives $i+j\equiv k+l\pmod p$. Since $p$ is odd, $i=k$ and $j=l$. It follows that sums of unordered pairs of centers, including repetitions, are distinct as well: equality between different unordered pairs would give the same positive difference from two different ordered pairs.

The vertices of degree at least two in a connected subgraph $H$ form its *core*. The core lies on the spine, and if nonempty it is an interval: the path between any two core vertices lies in $H$ and all of its internal vertices have degree at least two. If the core is empty, $H$ has at most one edge. If it has just one vertex, $H$ is a star with at most $W+2$ edges. Now let $H,H'$ be twins with at least two vertices in each core. Their intervals share at most one vertex, since two common vertices would give a shared spine edge. An isomorphism preserves degree and on the two intervals is either a translation or a reflection. A translation is nonzero and matches at most one pair of centers by distinct differences. A reflection matches at most one unordered pair of centers by distinct sums, and cannot match a pair in both orders, since that would require both centers to lie in both intervals.

Thus at most one center of $H$ maps to a center of $H'$. At most $W$ attached leaves of $H$ can map to attached leaves of $H'$, since their support centers must correspond. By injectivity, at most $s$ further attached leaves can map to original spine vertices. The subgraph $H$ itself contains at most $s$ original spine vertices. As $H$ is a tree, it has at most $2s+W-1$ edges. The same bound holds in the empty and singleton core cases. Using $s\le8n^{2/3}$ and the displayed bound on $W$ proves the stated upper bound.

# AI Usage

An OpenAI Dot research agent found the balanced-cut averaging argument and the construction using Erdős–Turán positions, and drafted the proof with explicit finite-size estimates.

# AI Reviewers

A second OpenAI Dot agent independently checked the original question and the previously reported bounds, the balanced-cut count, the prime construction, and the isomorphism and leaf count in the upper bound.





Erdős, Paul, and Paul Turán. 1941. “On a Problem of Sidon in Additive Number Theory, and on Some Related Problems.” *Journal of the London Mathematical Society* s1-16 (4): 212–15. <https://doi.org/10.1112/jlms/s1-16.4.212>.





Horn, Paul. 2012. “Large Isomorphic Edge-Disjoint Subgraphs, Problem 5.” Problem presented at Summer 2012 REGS in Combinatorics, University of Illinois.





Lee, Choongbum, Po-Shen Loh, and Benny Sudakov. 2013. “Self-Similarity of Graphs.” *SIAM Journal on Discrete Mathematics* 27 (2): 959–72. <https://doi.org/10.1137/120861436>.





West, Douglas B. 2012a. “Results: Combinatorics REGS 2012.”





———. 2012b. “Summer 2012 Combinatorics REGS.”




