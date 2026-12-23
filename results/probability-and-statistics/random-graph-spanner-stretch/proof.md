# Questions and model

Let $Q=[0,1]^2$. The vertices have independent uniform locations $X_1,\ldots,X_n$ in $Q$; edges of $G(n,p)$ are drawn independently of the locations. An edge has length $|X_i-X_j|$. The stretch of a component is the maximum, over distinct vertex pairs, of weighted shortest-path length divided by their Euclidean distance. A singleton has stretch $1$, and whole-graph stretch $F(n,p)$ is infinity if the graph is disconnected. Component ties are resolved by labels, without looking at the locations.

O’Rourke’s 2009 CCCG question asks whether the largest component just above the $1/n$ threshold is a spanner for the points it connects (Demaine and O’Rourke 2010, Random Graph Spanners, Question 1). The usual fixed-multiple regime is $p=c/n$, $c>1$; the divergence result below also covers $p$ bounded away from $1$ whenever the largest component is large enough. This is separate from connectivity-threshold Question 2. Mehrabian and Wormald subsequently predicted a nontrivial limit for the distribution of $F(n,p)$ when $n(1-p)$ is held fixed (Mehrabian and Wormald 2013, arXiv version, p. 3).



**Theorem 1** (The sparse giant). *If $p_n\le 1-\delta$ for some $\delta>0$ and the largest component has size $M_n$ with $M_n/\log n\to\infty$ in probability, its stretch tends to infinity in probability. For every fixed $c>1$, at $p_n=c/n$ its stretch is $\Theta_{\mathbb P}(n\log n)$.*



Here $\Theta_{\mathbb P}$ means that for each error tolerance the ratio can be confined to a compact subinterval of $(0,\infty)$ with at least the corresponding probability for all sufficiently large $n$.



**Theorem 2** (The near-complete window). *If $n(1-p_n)\to c\in(0,\infty)$, then $F(n,p_n)$ converges in law to a random variable with distribution function $$H_c(t)=
  \begin{cases}
  0,&t\le1,\\
  \displaystyle\exp\!\left\{-\frac{2c}{t\sqrt{t^2-1}}\right\},&t>1.
  \end{cases}$$*



# The sparse giant

With probability tending to one, every label set of size $m\ge C_\delta\log n$ contains at least $\frac{\delta}{2}\binom m2$ missing edges. The binomial lower-tail bound for one set is $\exp(-c_\delta m^2)$; a union bound over at most $n^m$ sets of each size proves the assertion. Conditional on the graph, all $m$ locations in the largest component remain independent and uniform. For $r=m^{-3/4}$ count missing pairs of length at most $r$. The expectation is at least $c'_\delta m^2r^2$, since a sufficiently small disk centered in the square contains at least a quadrant inside the square. Disjoint pairs are independent; two pairs sharing a vertex are both close with probability at most $\pi^2 r^4$ by conditioning on the common location. Thus the variance is $O(m^2r^2+m^3r^4)$. For fixed $D>1$ the expected number of close pairs with a third component point within $Dr$ of their first endpoint is $O_D(m^3r^4)=o(m^2r^2)$, by the same conditioning. Chebyshev and Markov therefore supply a missing close pair with no such third point with probability tending to one, uniformly over the stated graphs as $m\to\infty$. Its first edge on any available path has length greater than $Dr$, so its stretch exceeds $D$.

For the upper order at $p=c/n$, the unweighted diameter theorem (Riordan and Wormald 2010) gives paths of at most $C_c\log n$ edges with probability tending to one. Each edge has length at most $\sqrt2$; a union bound shows the probability of any separation below $a/n$ is at most $\pi a^2/2$. Choose $a>0$ sufficiently small.

For the matching lower order the supercritical giant has at least $\alpha_c n$ vertices with probability tending to one. Given this graph, the count of all its pairs of length at most $K/n$ has mean at least $c_c'K^2$ and variance $O(K^2+K^4/n)$, by the same calculation. For fixed large $K$, the probability of no such pair is $O_c(K^{-2})+o(1)$. We show that, with probability tending to one, no close pair anywhere has a path of length at most $b\log n$, for a small fixed $b>0$.

For an ordered simple $k$-edge path the edge probability is $(c/n)^k$. For any $s>0$, the joint probability of the two location constraints is at most $$n^{sb}\frac{\pi K^2}{n^2}\, Q_s^{\,k-1},\qquad
 Q_s=\sup_{u\in Q}\int_Q e^{-s|u-v|}\,dv \le \frac{2\pi}{s^2}.$$ Bound the path-length indicator by $n^{sb}$ times the product of the exponential factors along the path. Integrate the last vertex over the disk of radius $K/n$ about the first and omit the last edge factor, which is at most one. Integrate the $k-1$ remaining factors in reverse path order. There are at most $n^{k+1}$ ordered paths, so the sum of their bounds is $$\pi K^2 n^{-1+sb}\sum_{k\ge1} c^kQ_s^{\,k-1}.$$ Choose $s$ with $cQ_s<1/2$ and set $b=(2s)^{-1}$. The probability tends to zero. A close giant pair thus has stretch at least $bn\log n/K$ on the required events. A shortest path can always be taken simple.

# The near-complete window

Fix $t>1$. Given endpoints $x,y$, put $d=|x-y|$, and let $E(x,y)$ be the ellipse $|x-z|+|y-z|\le td$. Its area is $a_t d^2$, where $a_t=\pi t\sqrt{t^2-1}/4$. The area $A=|E(x,y)\cap Q|$ satisfies $c_t d^2\le A\le a_t d^2$ for some $c_t>0$: the midpoint disk of radius $d\sqrt{t^2-1}/2$ contains a disk of radius $\gamma_t d\le1/2$, of which at least one quadrant lies in the square.

Call a pair bad if its stretch exceeds $t$, counting disconnected pairs as bad. Any intermediate on a path of length at most $td$ lies in the ellipse, by applying the triangle inequality to the two subpaths. Thus a missing edge with an empty ellipse is bad. A missing edge with an ellipse point connected to both endpoints is good. Conditional on the endpoints and their absent edge, the probability of a nonempty ellipse with no available two-edge path is $$(1-p_n^2 A)^{n-2}-(1-A)^{n-2}
 \le Cnq_n A e^{-b nA},\qquad q_n=1-p_n .$$ The intermediate labels use independent positions and incident edge pairs; the bound follows by the mean-value theorem and $p_n\to1$. Integrating it over endpoints gives $O(q_n/n)$, since the integral of $d^2 e^{-b c_t n d^2}$ in the difference variable over the plane is $O(n^{-2})$. Summing over pairs and multiplying by $q_n$ for edge absence makes the total error $O(nq_n^2)=o(1)$. It suffices to find the probability that the count $Z_n$ of missing edges with empty ellipses is zero.

Fix a positive integer $k$. In the $k$-th factorial moment, the $(n)_{2k}/2^k$ ordered tuples of distinct unordered pairs with disjoint endpoints each have missing-edge probability $q_n^k$. In the location integral put the endpoints of pair $i$ at $x_i$ and $x_i+z_i/\sqrt n$. This substitution gives a Jacobian $n^{-k}$. For almost every collection of distinct interior $x_i$ and fixed $z_i$, the ellipses are eventually interior and disjoint, and no specified endpoint lies in another pair’s ellipse. The probability that the remaining sample avoids the union then tends to $\exp(-a_t\sum_i|z_i|^2)$. The union’s area is at least the mean of the individual areas in the square; this bounds the joint integrand by an integrable Gaussian in the $z_i$, uniformly for $n\ge4k$. Integrating the limiting Gaussian gives $(\pi/a_t)^k$, and the disjoint-pair contribution tends to $(c\pi/(2a_t))^k$.

For a shared-endpoint pattern, let $v$ be its number of vertices and $h$ its number of connected components. There are $O(n^v)$ embeddings, the missing-edge probability is $q_n^k$, and the union-area bound gives a conditional avoidance probability at most $$\exp\!\left\{-b_{t,k}n\sum_{ij\ \text{in pattern}}|x_i-x_j|^2\right\}.$$ Dropping all edges except a spanning forest and integrating its leaves in succession bounds the location integral by $O(n^{-v+h})$. The pattern thus contributes $O(n^{h-k})=o(1)$, since any shared endpoint forces $h<k$. There are finitely many patterns for each $k$.

The limiting factorial moments are $\mu_t^k$ with $\mu_t=c\pi/(2a_t)$. Applying the alternating Bonferroni bounds to the count and then letting the truncation order tend to infinity gives $\mathbb P(Z_n=0)\to e^{-\mu_t}$. The probability of no bad pair differs by $o(1)$. The claimed distribution function approaches zero as $t\downarrow1$ and one as $t\to\infty$, proving convergence to the stated proper law.

# Related work

Mehrabian (Mehrabian 2011) already used a missing close pair with no nearby alternatives to rule out bounded stretch for the whole graph when $p$ stays away from one, in particular at the connectivity threshold. That result answers the separate CCCG Question 2 negatively. Our first theorem uses a graph-conditional form of the argument, and obtains the sparse weighted lower order by counting paths by total Euclidean length. The 2010 MathOverflow discussion (O’Rourke and Oliveira 2010) addresses the giant using graph-theoretic distances, not those weighted lengths. Mehrabian and Wormald (Mehrabian and Wormald 2013) prove nonconcentration in the near-complete window; the second theorem identifies the law. Frieze and Pegden (Frieze and Pegden 2023) study spanners that approximate the intrinsic distances of a randomly weighted graph, a different comparison.

# AI Usage

OpenAI Dot developed the graph-conditional close-pair argument and weighted path first-moment estimate for the sparse giant. It derived the near-complete distribution by isolating the empty-ellipse obstruction, bounding the two-edge error, and computing the factorial moments of the rare missing pairs.

# AI Reviewers

An independent OpenAI research agent checked the original problem statements, the sparse conditional counts and weighted path bound, and the ellipse geometry, two-edge error, factorial moments, and Bonferroni passage to the limit.





Demaine, Erik D., and Joseph O’Rourke. 2010. “Open Problems from CCCG 2009.” In *Proceedings of the 22nd Canadian Conference on Computational Geometry*. <https://erikdemaine.org/papers/CCCG2009Open/paper.pdf#page=2>.





Frieze, Alan, and Wesley Pegden. 2023. “Spanners in Randomly Weighted Graphs: Euclidean Case.” *Journal of Graph Theory* 104 (1): 87–103. <https://doi.org/10.1002/jgt.22950>.





Mehrabian, Abbas. 2011. “A Randomly Embedded Random Graph Is Not a Spanner.” In *Proceedings of the 23rd Canadian Conference on Computational Geometry*. <https://cccg.ca/proceedings/2011/papers/paper2.pdf>.





Mehrabian, Abbas, and Nicholas Wormald. 2013. “On the Stretch Factor of Randomly Embedded Random Graphs.” *Discrete & Computational Geometry* 49 (3): 647–58. <https://doi.org/10.1007/s00454-012-9482-9>.





O’Rourke, Joseph, and Roberto Imbuzeiro Oliveira. 2010. “Random Geometric Graphs and Spanners.” MathOverflow discussion. <https://mathoverflow.net/questions/28444/random-geometric-graphs-and-spanners>.





Riordan, Oliver, and Nicholas Wormald. 2010. “The Diameter of Sparse Random Graphs.” *Combinatorics, Probability and Computing* 19 (5–6): 835–926. <https://doi.org/10.1017/S096354831000026X>.




