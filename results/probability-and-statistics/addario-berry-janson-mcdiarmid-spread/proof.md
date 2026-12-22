# Original questions

The spread of a connected graph is the maximum variance, under a uniform vertex, of a real function whose values change by at most one across an edge. Let $H$ be the largest component of $G(n,c/n)$, and let $R=C_n\cup G(n,c/n)$ be the small-world graph obtained by adding independent random shortcuts to a fixed cycle. Addario-Berry, Janson and McDiarmid ask whether large fixed $c$ makes the spread of each graph arbitrarily close to $1/4$. For the giant, their question is:

> “Is it the case that for each $\varepsilon>0$, there exists $c_0$ such that for each $c\geq c_0$ w.h.p. $\operatorname{spread}(H_{n,c/n})<1/4+\varepsilon$?” *[Problem 6.1, 2009 preprint, p. 16](https://arxiv.org/pdf/0902.1156v1#page=16); [Problems 8.1–8.2, 2012 revision, p. 26](https://arxiv.org/pdf/0902.1156v2#page=26) (Addario-Berry, Janson, and McDiarmid 2014, 502)*

The corresponding question for $R$, first posed in 2012, is Problem 8.2 in the revision and the journal article.



**Theorem 1**. *There are absolute $c_*,C>0$ such that, for every fixed $c\ge c_*$, with probability tending to one as $n\to\infty$, both $H$ and $R$ satisfy $$\frac14+\frac{1}{24c}
  \ \le\ \operatorname{spread}(\,\cdot\,)
  \ \le\ \frac14+\frac{C}{c}.$$*



# The random core

Write $G_0=G(n,c/n)$, and $G=G_0\cup B$, where $B$ is the empty graph or the deterministic cycle. Use $Q=H$ in the first case and $Q=R$ in the second. Set $s=\lceil 30n/c\rceil$, $t=\lceil n/10\rceil$, $k=\lfloor c/4\rfloor$, and let $K$ be the vertex set of the $k$-core of $G_0$, formed using only random edges. Take $c$ sufficiently large throughout.

The following properties hold with high probability.

1.  Every disjoint $s$-set and $t$-set have a random edge between them: the failure probability is at most $3^n e^{-cst/n}$.

2.  No $s$-set has at most $ks$ random edges to its complement. For a fixed $s$-set, the binomial mean is at least $3cs/4$, so a Chernoff bound gives failure probability at most $e^{-cs/12}$. The union bound over $\binom ns\le(en/s)^s$ tends to zero.

3.  Every set $U$ of size $u\le2s$ has fewer than $cu/20$ random edges. Put $a=c/20$. For a specified $U$, the union bound over $\lceil au\rceil$ edges gives at most $(10e u/n)^{au}$ when $10e u/n<1$. After counting $U$, the bound at size $u$ is $$\left[e(10e)^a(u/n)^{a-1}\right]^u.$$ The bracket tends to zero uniformly up to $\sqrt n$ and is less than $1/2$ from $\sqrt n$ to $2s$, for large $c$ and $n$.

If the peeling process deleted $s$ vertices, the first $s$ would have fewer than $ks$ edges to the final complement of that set, contrary to property 2. Hence $|K|>n-s$. For $S\subset K$, $1\le |S|\le s$, write $U=N_{G_0[K]}[S]$ for its closed neighborhood in $G_0[K]$. If $|U|<2|S|$, then $U$ contains at least $k|S|/2$ edges by the internal minimum degree of $K$. This contradicts property 3, since $k/4\ge c/20$. Thus the closed neighborhood of every such $S$ has at least $2|S|$ vertices.

In particular, every core component has more than $s$ vertices. If one has at least $t$, property 1 rules out a second component. Otherwise group components until their union first has size at least $t$; it then has size less than $2t$, and at least $s$ vertices remain. This also violates property 1. Thus $K$ is connected, and $|K|>n-s>n/2$ puts it in $Q$.

# The vertices outside the core

Components of $G[V\setminus K]$ all have size less than $s$. Each such component $D$ has at most $k|D|$ random edges to its complement: all of them lead to $K$, and a vertex outside $K$ has fewer than $k$ neighbors in $K$.

For $1\le j<s$ let $J_j$ be the number of connected $j$-sets in $G$ with at most $kj$ random cross edges. The internal connectivity and the cut condition use disjoint random edges. The expected number of connected $j$-sets is at most $n[4(c+2)]^{j-1}$. Indeed, each connected set admits an injectively labeled rooted ordered spanning tree. There are at most $4^{j-1}$ shapes. The edge probabilities for distinct labels are bounded by weights $\mathbf 1_{\{u\sim_B v\}}+c/n$, with row sums at most $c+2$. Summing tree labelings from the leaves upwards bounds the expected count, even after allowing repeated labels in this nonnegative weighted sum. As the same Chernoff estimate applies for $j<s$, we have $$\mathbb E J_j\le n[4(c+2)]^{j-1}e^{-cj/12}
      \le n e^{-cj/24}.$$

For each fixed $j,c$, $\operatorname{Var}J_j=O_{j,c}(n)$. For intersecting pairs, joint connectivity makes the union connected and each union of size at most $2j-1$ accounts for a bounded number of pairs. For disjoint pairs, condition on the shared random edges between the two sets. The conditional cut probabilities are independent apart from dependence on these shared edges and are both constant on the event that all are absent. The covariance of the two cut indicators is therefore $O(j^2 c/n)$, since the exceptional event has at most that probability. The internal connectivity indicators are independent, and independent of those cut indicators. Multiplying by the connectivity probabilities and summing pairs gives $O_{j,c}(n)$ by the expected connected-set bound.

These estimates give, with high probability for each fixed $c$, $$\sum_D |D|^4 \le C_0 n e^{-c/24},$$ where the sum is over components of $G[V\setminus K]$ and $C_0$ is absolute. Indeed, the sum is bounded by $\sum_{j<s} j^4 J_j$. After division by $n$, any fixed truncation concentrates about its expectation, and the expected omitted tail is at most $\sum_{j>L}j^4 e^{-cj/24}$. Let $L$ grow after the probability limit in $n$ and use Markov’s inequality.

We also have $\sum_v d_G(v)^3=O((1+c)^3 n)$ with high probability. It suffices to sum $(d_{G_0}(v)+2)^3$. Binomial moments bound its expectation, and two degrees share just one Bernoulli edge, so the covariance of their cubes is $O_c(1/n)$. The variance of the sum is $O_c(n)$.

For each outside component $D$ in $Q$, choose an attachment $v_D\in K$. Every vertex of $D$ is at distance at most $|D|$ from $v_D$. Let $w_v=\sum_{D:v_D=v}|D|$. At most $d_G(v)$ components can be assigned to $v$, and Cauchy–Schwarz gives $$\sum_v w_v^2
 \le \sum_D d_G(v_D)|D|^2
 \le \left(\sum_v d_G(v)^3\right)^{1/2}
      \left(\sum_D |D|^4\right)^{1/2}.$$ Hence, whenever $f$ is 1-Lipschitz on $Q$ and some center $m_0$ satisfies $\sum_{v\in K}|f(v)-m_0|^4=O(n)$, $$\begin{aligned}
 \sum_{v\in Q\setminus K}|f(v)-m_0|^2
 &\le 2\sum_D |D|^3+2\sum_{v\in K}w_v|f(v)-m_0|^2\\
 &=O\bigl(n(1+c)^{3/4} e^{-c/96}\bigr).
\end{aligned}$$ This conditional deterministic inequality permits repeated attachments and requires no independence from $f$.

# Spread bounds

It suffices to consider an integer-valued maximizer $f$. This standard fact (Alon, Boppana, and Spencer 1998, Theorem 2.1) also follows directly: anchor $f$ to zero at a vertex. The feasible set is a bounded polytope, and variance is convex. At an extreme point the edges on which the Lipschitz bound is tight connect all vertices, since otherwise one could shift a component not containing the anchor in both directions. Along tight edges the difference is $\pm1$, so all values are integral.

Let $m$ be an integer median on $K$. The tails $\{f\le m-2\}$ and $\{f\ge m+2\}$ in $K$ each have fewer than $s$ vertices, because they cannot share an edge with the opposite median half, which has at least $t$ vertices. Within a tail of size at most $s$, counts at successive integer levels shrink by at least a factor of two: the closed neighborhood at the farther level is contained in the closer one. Thus the contributions of these two tails to the squared or fourth-power sum about $m$ are $O(s)$.

If both classes $\{f=m-1\}$ and $\{f=m+1\}$ in $K$ have fewer than $t$ vertices, the squared sum about $m$ is at most $2t+O(s)$ and the fourth-power sum is $O(n)$. Adding the outside contribution and dividing by $|Q|\ge |K|>n-s$ gives variance less than $1/4$ for sufficiently large $c$.

Otherwise one of these classes, say $\{f=m+1\}$, has at least $t$ vertices. By property 1 all values $\le m-1$ occur on fewer than $s$ core vertices. The values $\ge m+2$ have already been bounded the same way. The other case is symmetric. About the midpoint of the interval $[m,m+1]$ the squared sum is at most $|K|/4+O(s)$ and the fourth-power sum is $O(n)$ by the same geometric tail bound. Adding the outside contribution and dividing by $|Q|$ gives the upper bound $1/4+O(1/c)$.

For the lower bound, use Addario-Berry, Janson and McDiarmid’s general bound (Addario-Berry, Janson, and McDiarmid 2014, Proposition 5.1): a connected graph with average degree at most $d\ge2$ and at least $3d$ vertices has spread at least $1/4+1/(6d)$. Here $G_0$ has at most $cn$ edges with high probability. Consequently the giant of order at least $n/2$ has average degree at most $4c$, and the cycle union has average degree at most $2c+2\le4c$. There are at least $12c$ vertices for all sufficiently large $n$, giving the asserted lower bound.

# Related Work

Alon, Boppana and Spencer (Alon, Boppana, and Spencer 1998) introduced spread and proved integrality of a maximizer. Benjamini, Kozma and Wormald (Benjamini, Kozma, and Wormald 2014) give a decorated-expander description of the supercritical giant. The original paper (Addario-Berry, Janson, and McDiarmid 2014) develops related Lipschitz tail arguments and proves bounded spread for the giant and the small-world model at fixed $c$. Its Theorem 1.5 gives the limit $1/4$ for high-degree random regular graphs. Here the random core, asymmetric cuts and control of the outside components yield the sharp high-$c$ order for the two different models. Recent work of Addario-Berry, Reed and Yap (Addario-Berry, Reed, and Yap 2026) treats diameters and mixing times for giant components with prescribed degrees, not the spread estimate here. No fixed-$c$ limiting constant (Problem 8.3) or exact leading coefficient in $c$ is asserted.

# AI Usage

OpenAI Dot developed the random-core, asymmetric-cut and decoration-moment proof. An independent OpenAI research agent also derived a sharp-order refinement using integral maximizers and asymmetric cuts.

# AI Reviewers

The independent OpenAI research agent checked the original problem versions, the core estimates, the variance argument for decoration counts, repeated attachments and the sharp-order argument. This is AI review, not Lean verification.





Addario-Berry, Louigi, Svante Janson, and Colin McDiarmid. 2014. “On the Spread of Random Graphs.” *Combinatorics, Probability and Computing* 23 (4): 477–504. <https://doi.org/10.1017/S0963548314000248>.





Addario-Berry, Louigi, Bruce Reed, and Corrine Yap. 2026. “Diameters and Mixing Times for Giant Components of Random Graphs with Given Degrees.” arXiv:2605.16511. <https://arxiv.org/abs/2605.16511>.





Alon, Noga, Ravi Boppana, and Joel Spencer. 1998. “An Asymptotic Isoperimetric Inequality.” *Geometric and Functional Analysis* 8: 411–36.





Benjamini, Itai, Gady Kozma, and Nicholas C. Wormald. 2014. “The Mixing Time of the Giant Component of a Random Graph.” *Random Structures & Algorithms* 45 (3): 383–407. <https://arxiv.org/abs/math/0610459>.




