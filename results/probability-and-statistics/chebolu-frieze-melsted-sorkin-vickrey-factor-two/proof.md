# Original question and result

Section 6 of the 2009 manuscript (Chebolu et al. 2009, 15) asks about minimum spanning out-arborescences, perfect matchings in the complete undirected graph, and traveling salesman tours in either the complete undirected graph or the complete digraph. In each of these four cases, under independent uniform $[0,1]$ or rate-one exponential edge costs, the authors conjecture that the expected total Vickrey–Clarke–Groves payment is asymptotically twice the expected minimum cost.



**Theorem 1**. *Write $C_n$ for minimum cost and $V_n$ for total Vickrey payment in any of the four models, taking even $n$ for perfect matchings. For independent uniform $[0,1]$ costs, $$0\le \mathbb E V_n-2\mathbb E C_n=O(e^{-cn})$$ for a constant $c>0$. For independent rate-one exponential costs there is a constant $c>0$ such that $$0\le \mathbb E V_n-2\mathbb E C_n
 \le 5n^{-1/3}\mathbb E C_n+O(e^{-c n^{2/3}}).$$ In each case $\mathbb E C_n$ is bounded below away from zero, so $\mathbb E V_n/\mathbb E C_n\longrightarrow2$. The arborescence assertion holds with a fixed root or with the root chosen as part of the solution.*



# Thresholds and conditional payments

For an edge or arc $e$, let $A_e$ be the optimum without it and $B_e$ the cheapest cost with it included but its own cost omitted. Its threshold is $t_e=(A_e-B_e)_+$; set $t_e=0$ if it cannot be used. For all sufficiently large $n$ every edge can be avoided. The threshold is independent of the continuously distributed cost $X_e$. The optimal structure uses $e$ exactly when $X_e<t_e$, almost surely, and then pays $t_e$ for it, as in (Chebolu et al. 2009, sec. 1.1).

For uniform $X_e$, the conditional excess of the payment over twice the actual cost contribution is $(t_e-1)_+$. Indeed these conditional expectations before subtraction are $t_e\min(t_e,1)$ and $\min(t_e,1)^2$. For exponential $X_e$, put $$I(t)=1-(1+t)e^{-t},\qquad g(t)=t(1-e^{-t})-2I(t).$$ Here $I$ is the conditional cost contribution and $g$ the excess at threshold $t$. As $g(0)=0$ and $g'(t)=I(t)$ is nonnegative and increasing, $$\label{eq:g}
 0\le g(t)\le t I(t), \qquad g(t)\le t.$$ It therefore suffices to control the forced-edge thresholds, not just the weights of edges in an unconstrained optimum.

# Replacing an arbitrary forced edge

Call an edge or arc *cheap* when its cost is at most $\delta$. Suppose for some integer $r\ge2$ that the cheap graph has minimum degree at least $10r$ (both in- and out-degree in the directed case), and that every two vertex sets of size $r$ have a cheap non-loop edge between them, directed from the first to the second if appropriate. The sets may overlap.

Under these conditions, any feasible structure containing a specified $e$ can avoid it by inserting at most five cheap edges and removing some existing edges, including $e$. Apply this to a structure realizing $B_e$ and use nonnegativity of the removed costs. Then $$\label{eq:threshold}
  t_e\le 5\delta .$$

#### Out-arborescence.

If $e$ enters $v$, find a cheap path from the tree’s root to $v$ avoiding $e$. Choose $r$ out-neighbors of the root and $r$ in-neighbors of $v$, disjoint from each other and the two endpoints, and link them with a cheap arc. The resulting three-arc path avoids $e$. Replace the incoming tree arc of each nonroot vertex on the path by its path arc. Each such vertex now reaches the root along its new parent chain; every other vertex follows its old chain until it meets the path or the root. This preserves the root and gives the required tree.

#### Perfect matching.

Write $e=\{u,v\}$ and $\pi$ for the original partner map. Choose $r$ cheap neighbors $A$ of $u$ outside $\{u,v\}$ and $r$ cheap neighbors $B$ of $v$ outside $\{u,v\}\cup A\cup\pi(A)$. A cheap edge $\{\pi(a),\pi(b)\}$ exists for some $a\in A,b\in B$. Replace the three disjoint edges $\{u,v\},\{a,\pi(a)\},\{b,\pi(b)\}$ by $\{u,a\},\{v,b\},\{\pi(a),\pi(b)\}$.

#### Hamiltonian tour.

For an undirected tour orient it in either direction and treat every cheap edge as two allowed arcs. Write cyclic order $v_0,\ldots,v_{n-1}$, with the forced arc $v_0\to v_1$. Cutting index $i$ deletes $v_i\to v_{i+1}$ (indices mod $n$). Let $\sigma$ send each cut to the next cut in cyclic order. For a permutation $\phi$ of the cut indices, reconnect tail $v_i$ to head $v_{\phi(i)+1}$. Following this arc and then the original segment arrives at cut $\sigma(\phi(i))$. The reconnection is therefore a Hamiltonian tour exactly when $\sigma\phi$ is one cycle.

Reserve the first $2r$ cuts after zero as $J$ and the last $2r$ cuts as $K$. Among the remaining nonzero indices let $A$ consist of indices $a$ with $v_0\to v_{a+1}$ cheap and $B$ of indices $b$ with $v_b\to v_1$ cheap. Both sets have at least $5r$ indices. Let $\alpha$ be the $r$-th smallest index of $A$.

If at least $r$ members of $B$ exceed $\alpha$, find a cheap arc $v_a\to v_{b+1}$ between an $r$-set of $A$ at or below $\alpha$ and an $r$-set of such $B$ heads. On cuts $0<a<b$, take $\phi(0)=a,\ \phi(a)=b,\ \phi(b)=0$. Then $\sigma\phi$ is $(0,b,a)$, and all three new arcs are cheap.

Otherwise fix $r$ indices $b\in B$ at or below $\alpha$ and $r$ indices $a\in A$ above it. Fewer than $r$ members $j\in J$ lack a cheap arc $v_j\to v_{b+1}$ to these $B$ heads. Fewer than $r$ members $k\in K$ lack a cheap incoming arc $v_a\to v_{k+1}$ from these $A$ tails. The cheap-cut condition gives an arc $v_k\to v_{j+1}$ between the eligible sets; take the corresponding witnesses $a,b$. On cuts $0<j<b<a<k$ set $$\phi(0)=a,\quad \phi(j)=b,\quad \phi(b)=0,\quad
 \phi(a)=k,\quad \phi(k)=j .$$ Then $\sigma\phi$ is $(0,k,b,j,a)$ and all inserted arcs are cheap. In both cases the forced arc is absent. This proves the threshold identities in the last two models.

# Averaging over the cheap graph

For either cost law $p_\delta=\Pr(X_e\le\delta)\ge\delta/2$ when $0<\delta\le1$. In the exponential case take $\delta=n^{-1/3}$ and $r=\lfloor n^{2/3}/100\rfloor$. For uniform costs take $\delta=1/10$ and $r=\lfloor\delta n/100\rfloor$. Chernoff’s inequality bounds the probability that any degree is below $10r$ by $2n e^{-c n\delta}$. For two specified $r$-sets there are at least $(r^2-r)/2$ distinct candidate edges, even in the undirected case with overlap. A union bound gives $$\Pr(\text{some required cut has no cheap edge})
 \le \binom nr^2 \exp\big(-p_\delta(r^2-r)/2\big).$$ The combined exceptional probability is $O(e^{-c n^{2/3}})$ for exponential costs and $O(e^{-cn})$ for uniform costs. The good event gives the threshold identities simultaneously for every edge, including those in arbitrary forced solutions.

For every $e$ there is a deterministic feasible object avoiding it and using at most $n$ edges. Its cost bounds $t_e$ above and has second moment $O(n^2)$. Cauchy–Schwarz thus bounds the summed expected thresholds on the exceptional event by $O(n^3\Pr(\text{exception})^{1/2})$. Apply the conditional threshold identities first, then split their expectations by the cheap-graph event; the event itself does not need to be independent of any cost. In the uniform case the excess vanishes on the good event since $5\delta<1$. In the exponential case the exponential increment bound bounds its contribution by $5\delta\sum_e\mathbb E I(t_e)=5\delta\mathbb E C_n$. This proves both error bounds.

Finally, half the sum of all cheapest incident edges gives a lower bound on $C_n$ in the undirected cases; sum the cheapest outgoing arcs in the directed tour, or the cheapest incoming arcs at all nonroot vertices in the arborescence. The mean of each minimum is $1/n$ for uniform and $1/(n-1)$ for exponential costs. With a free root, at most the maximum of the incoming minima is omitted, with expectation $O(\log n/n)$ by a union bound on its tail. This provides the required positive lower bounds and proves the theorem.

# Related Work

Chebolu et al. (Chebolu et al. 2009) proved the factor of two for different models, including shortest paths, undirected minimum spanning trees and bipartite assignment. Janson and Sorkin (Janson and Sorkin 2013) established the general lower bound for independent uniform costs and exact equality for suitable matroids. Their threshold framework underlies the conditional comparison here. Bell and Frieze (Bell and Frieze 2026) study the costs of edges of optimal random asymmetric tours. Our uniform bound instead controls every forced-edge threshold, by a replacement applicable to any tour. There is no claim of finite-size equality.

# AI Usage

OpenAI Dot developed the cheap-edge replacement criterion, including the three- and five-cut reconnections for tours, and combined it with conditional threshold integration to prove the four random-cost comparisons.

# AI Reviewers

A separate OpenAI review checked the exact original scope, all replacement maps, the cheap-graph probability bounds, and the conditional payment and exceptional-event estimates.





Bell, Tolson, and Alan M. Frieze. 2026. “Solving a Random Asymmetric TSP Exactly in Quasi-Polynomial Time W.H.P.” *Random Structures & Algorithms* 68 (2): e70052. <https://doi.org/10.1002/rsa.70052>.





Chebolu, Prasad, Alan Frieze, Páll Melsted, and Gregory B. Sorkin. 2009. “Average-Case Analyses of Vickrey Costs.” In *Approximation, Randomization, and Combinatorial Optimization: Algorithms and Techniques*, 5687:434–47. Lecture Notes in Computer Science. Springer. <https://doi.org/10.1007/978-3-642-03685-9_33>.





Janson, Svante, and Gregory B. Sorkin. 2013. “VCG Auction Mechanism Cost Expectations and Variances.” arXiv:1310.1777. <https://arxiv.org/abs/1310.1777>.




