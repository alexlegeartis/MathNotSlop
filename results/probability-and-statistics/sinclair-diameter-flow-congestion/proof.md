# Original questions

For a finite irreducible reversible chain with stationary law $\pi$, let $c_{\{i,j\}}=\pi_i p_{ij}=\pi_j p_{ji}$ be the capacity of an unordered edge, or use $q_{ij}$ in place of $p_{ij}$ in continuous time. For each source $a$, let $f_a$ be an antisymmetric flow with divergence $\delta_a-\pi$. Its family congestion is $$\psi(f)=\max_e \frac{\sum_a\pi_a|f_a(e)|}{c_e}.$$ This is the quantity in Aldous and Fill’s Lemma 4.21 (Aldous and Fill 2002), not the path-length-weighted canonical-path quantity. Write $\tau_2$ for the inverse spectral gap in continuous time, with discrete chains continuized at unit rate, and $\Delta$ for the ordinary diameter of the support graph.

Equation (4.49) of the monograph is $\inf_f\psi(f)\le K\tau_2\log n$. Aldous and Fill record two questions of Sinclair:

> “(i) Is there a simple proof of (4.49) in general? (ii) Does (4.49) hold with the diameter $\Delta$ in place of $\log n$?” *[Open Problem 4.49, p. 155](https://www.stat.berkeley.edu/users/aldous/RWG/book.pdf#page=155) (Aldous and Fill 2002)*

We answer (ii) in the negative even with uniform $\pi$.



**Theorem 1**. *There is a sequence of simple regular graphs on $n$ vertices with $\Delta=2$, $\tau_2=O(1)$, and $\inf_f\psi(f)=\Theta(\log n)$.*



# Regular graphs of diameter two

Take a fixed-degree family of simple $d$-regular expander graphs $H$ on $N$ vertices, with a uniform lower bound on their spectral gaps; see, for example, (Friedman 2008). Set $L=N^2$ and use vertex set $V(H)\times[L]$. Join $(i,j)$ to $(i',j')$ for all $j,j'$ whenever $i,i'$ are adjacent in $H$. In addition, join $(i,j)$ to $(i',j)$ for distinct nonadjacent $i,i'$. These disjoint edge sets give a simple regular graph of degree $D+S$, where $D=dL$ and $S=N-1-d$.

Given $(i,j)$ and $(k,l)$, choose a neighbor $m$ of $k$ in $H$. The step from $(i,j)$ to $(m,j)$ uses one of the two edge sets, or is omitted if $m=i$. The second step to $(k,l)$ is an edge of the first set. Distinct vertices of the same fiber are not adjacent, so the diameter is exactly two.

The walk using only the first edge set has transition matrix $P_H\otimes J_L/L$, where $J_L$ is the all-ones matrix. Its nonconstant eigenvalues consist of the nonconstant eigenvalues of $P_H$ and zero. The full walk mixes the first-set and the second-set transition matrices with weights $D/(D+S)$ and $S/(D+S)$. Both walks are reversible with uniform stationary law, so their Dirichlet forms are nonnegative. The full gap is at least $D/(D+S)$ times the first-set gap, and is bounded away from zero.

Put $\epsilon=S/(D+S)=O(1/N)$, the fraction of total capacity on the second edge set. For $a=(i,j)$, put $$r=\left\lfloor\frac{\log N}{2\log d}\right\rfloor,
 \qquad F_a(k,l)=\min\{r,\operatorname{dist}_H(i,k)\}.$$ This function is zero at $a$, and changes by at most one on each first-set edge and at most $r$ on each second-set edge. The ball of radius $r-1$ around $i$ contains at most $d^r\le\sqrt N$ vertices. Thus, writing $w_e=1$ or $r$ on the respective edge sets, summation by parts gives $$r(1-N^{-1/2})\le\pi(F_a)-F_a(a)
 \le\sum_e |f_a(e)|\,w_e.$$ Average with weights $\pi_a$. The sum of the undirected edge capacities is $1/2$, and the capacity-weighted average of $w_e$ is $1+(r-1)\epsilon$. Therefore $$\psi(f)\ge
 \frac{2r(1-N^{-1/2})}{1+(r-1)\epsilon}.$$ Since $n=N^3$, this is of order $\log n$. The matching upper bound follows from the next section.

# The general logarithmic bound

The optimum of $\psi$ equals the minimum congestion for fractionally routing ordered demands $\pi_a\pi_b$ along paths, with capacities $c_e$. Indeed, sum the signed path flows from $a$ and divide by $\pi_a$ to produce $f_a$. Conversely, orient each $f_a$ by its sign, remove cycles, and decompose the resulting flow into paths from $a$ to its sinks. The finite path linear-programming dual is $$\inf_f\psi(f)=
 \sup_{\substack{w_e\ge0\\\sum_e c_e w_e\le1}}
 \sum_{a,b}\pi_a\pi_b\,d_w(a,b),
 \tag{1}$$ where $d_w$ is shortest-path distance with edge lengths $w_e$. For a commodity, the dual variable is bounded by the length of every path joining its endpoints, so its optimal value for fixed $w$ is the shortest distance.

Applying the gap inequality to indicators and integrating their level sets gives, for any real $F$, $$\sum_{a,b}\pi_a\pi_b |F(a)-F(b)|
 \le 2\tau_2\sum_e c_e |F(e^+)-F(e^-)|.
 \tag{2}$$ The inequality for $A=\{F>t\}$ is $\pi(A)\pi(A^c)\le\tau_2\sum_{e\in\partial A}c_e$. Integrating in $t$ gives (2), with a factor of two for ordered pairs.

Here is the classical random-subset argument of Bourgain (Bourgain 1985; Linial, London, and Rabinovich 1995), in the form needed for (1). For $j=1,\ldots,J=\lceil\log_2 n\rceil$, sample $A_j$ by retaining each vertex independently with probability $2^{-j}$. Put $F_j(x)=d_w(x,A_j)$, setting $F_j=0$ when the set is empty. Each $F_j$ is $1$-Lipschitz. For $d_w(x,y)=d>0$, let $R_j$ be $d/4$ or, if smaller, the first radius at which the union of closed balls about $x,y$ contains $2^j$ vertices. Then $R_1=0$ and $R_{J+1}=d/4$.

If $R_{j+1}>R_j$, one closed inner ball of radius $R_j$ has at least $2^{j-1}$ vertices, while the opposing open ball of radius $R_{j+1}$ has fewer than $2^{j+1}$. These balls are disjoint since both radii are at most $d/4$. The probability of hitting the first and missing the other is at least $(1-e^{-1/2})/16$. Indeed, for $p=2^{-j}$ the hit probability is at least $1-(1-p)^{1/(2p)}$ and the miss probability is at least $(1-p)^{2/p}$. On this event $|F_j(x)-F_j(y)|\ge R_{j+1}-R_j$. Summing and telescoping gives $$\sum_{j=1}^J\mathbb E|F_j(x)-F_j(y)|
 \ge \tfrac{1-e^{-1/2}}{64}\,d_w(x,y).$$ The bound is automatic when the pseudodistance is zero. Sum (2) over $j$, take expectations, and use $|F_j(e^+)-F_j(e^-)|\le w_e$. By (1), $\inf_f\psi(f)=O(\tau_2\log n)$, with a universal constant and no assumption on $\pi$.

# Related Work

Aldous and Fill attribute (4.49) to Sinclair’s use of the Leighton–Rao flow theorem (Aldous and Fill 2002). The proof above instead uses classical finite-metric embedding and the indicator form of the gap inequality (Bourgain 1985; Linial, London, and Rabinovich 1995). Aldous and Fill also add small-weight edges to a cycle after Corollary 4.22, for a different proposed inequality comparing the variation threshold and the flow quantity. Our example for Problem 4.49(ii) is unweighted and regular, with bounded relaxation and logarithmic optimal congestion.

# AI Usage

OpenAI Dot developed the regular diameter-two construction and its congestion lower bound, and wrote the general upper-bound derivation using classical flow duality and metric embedding.

# AI Reviewers

A separate OpenAI research agent checked the original flow and diameter conventions, the graph construction and lower bound, and the random-subset proof of the upper bound.





Aldous, David, and James Allen Fill. 2002. *Reversible Markov Chains and Random Walks on Graphs*. <https://www.stat.berkeley.edu/users/aldous/RWG/book.pdf>.





Bourgain, Jean. 1985. “On Lipschitz Embedding of Finite Metric Spaces in Hilbert Space.” *Israel Journal of Mathematics* 52: 46–52.





Friedman, Joel. 2008. “A Proof of Alon’s Second Eigenvalue Conjecture and Related Problems.” *Memoirs of the American Mathematical Society* 195 (910). <https://arxiv.org/abs/cs/0405020>.





Linial, Nathan, Eran London, and Yuri Rabinovich. 1995. “The Geometry of Graphs and Some of Its Algorithmic Applications.” *Combinatorica* 15: 215–45. <https://doi.org/10.1007/BF01200757>.




