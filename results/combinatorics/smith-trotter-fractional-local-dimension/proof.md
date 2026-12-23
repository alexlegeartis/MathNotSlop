# Original questions

A partial linear extension is a linear extension of an induced subposet. A fractional local realizer gives these extensions weights in $[0,1]$. The total weight witnessing each comparable pair (including a point with itself) in its true order, or each incomparable pair in each order, must be at least one. The load at a point is the total weight of extensions containing it. The fractional local dimension $\operatorname{fldim}(P)$ is the minimum maximum load.

> Determine the maximum fractional local dimension of an $n$-point poset. Is it of order $n/\log n$? With maximum comparability degree $d$ instead, is the existing upper bound essentially best possible? *Smith and Trotter, §§5–6 of the 2019 preprint (Smith and Trotter 2021), published in 2021.*



**Theorem 1**. *Write $F(n)=\max_{|P|=n}\operatorname{fldim}(P)$ and let $M(d)$ be the supremum of $\operatorname{fldim}(P)$ over finite posets in which each point is comparable with at most $d$ other points. Then $$F(n)\sim\frac{n}{4e\ln n},\qquad
 \left(\frac12-o(1)\right)\frac d{\ln d}\le M(d)
 \le (1+o(1))\frac d{\ln d}.$$*



# 1. Weighted reversal bounds

Take a two-level random poset with $m$ points in each level. Each of the $m^2$ potential low–high pairs is incomparable independently with probability $p$; otherwise it is comparable from low to high. Put $n=2m$. For a proposed ordered list of $s$ distinct labels, let $r$ be its number of high-before-low pairs. Validity as a partial extension has probability $p^r$. Set $\eta=(\ln n)^{-1/2}$. Since there are at most $n^s$ lists of length $s$, the probability that any valid one has $r>(1+\eta)s\ln n/(-\ln p)$ is at most $\sum_{s\ge1} n^{-\eta s}=o(1)$. Also, if $pm^2\to\infty$, the number $I$ of incomparable cross pairs is $(1-o(1))pm^2$ or larger with probability tending to one, by binomial concentration.

If a weighted local realizer has load at most $D$, its weights $w_L$ satisfy $$I\le \sum_L w_L r(L)
 \le \frac{(1+\eta)\ln n}{-\ln p}\sum_L w_L|L|
 \le \frac{(1+\eta)\ln n}{-\ln p}\,nD.$$ At $p=1/e$ this gives $F(n)\ge(1-o(1))n/(4e\ln n)$. For odd $n$, add an isolated point to a preceding even example: restriction of a weighted local realizer cannot increase its loads.

For the degree bound, use comparability probability $u=(\ln d)^{-1/2}$, $p=1-u$, and $m=\lfloor(1-d^{-1/4})d/u\rfloor$. Every degree is binomial with mean at most $d-d^{3/4}$. A Chernoff bound and a union bound show that no degree exceeds $d$ with probability tending to one. The same reversal bound applies, with $pm^2\to\infty$. Since $p(-\ln p)\sim u$ and $\ln(2m)\sim\ln d$, it yields $M(d)\ge(1/2-o(1))d/\ln d$. The other inequality is Smith and Trotter’s $M(d)\le 2+\operatorname{FLD}(d)$ (Smith and Trotter 2021, sec. 5), and their asymptotic $\operatorname{FLD}(d)\sim d/\ln d$.

# 2. Ordered regularity and inexpensive reversals

Fix one full linear extension of the input poset and give it weight one. Only demands to reverse incomparable pairs remain. If two disjoint sets $S,T$ are cross-incomparable, and every point of one comes first in the reference extension, one can reverse their block order while preserving internal order. In particular, for a source block $B$, grouping receivers by their incomparable neighborhoods in $B$ uses one partial extension per nonempty profile. Receiver load per block is at most one and source load at most $2^{|B|}$. If source and receiver sets interlace, separate profiles according to whether the source point precedes or follows the receiver; this costs at most two receiver occurrences and $2^{|B|}$ source occurrences.

Here is the ordered regularity decomposition from the companion integral result (Kravatskiy 2026). Divide the reference order into $h$ consecutive intervals of nearly equal size. Apply graph regularity to the comparability graph with this prepartition (Böttcher, Hladký, and Piguet 2012, Lemma 3). It gives $M\ge h$ equal clusters of size $q$, each in one interval, an exceptional set of size at most $\epsilon n$, and at most $\epsilon M^2$ irregular cluster pairs. The number $M$ is bounded at fixed $h,\epsilon$. Only pairs in distinct initial intervals are classified below. Call a regular pair medium if its incomparability density $p$ lies in $[\delta,1-\delta]$, with $4\epsilon<\delta$. The medium graph is triangle-free: if $A<B<C$ by interval and $AB,BC$ are regular with comparability density at least $\delta$, all but an $\epsilon$ fraction of $a\in A$ have at least an $\epsilon$ fraction of $B$ as successors; all but an $\epsilon$ fraction of $c\in C$ have a predecessor among these successors. The comparability density of $AC$ is thus at least $1-2\epsilon$ and $AC$ is not medium. Assign each medium edge a source and a receiver cluster with maximum receiver indegree $\lceil M/4\rceil$. Indeed, any edges supported on $s$ clusters number at most $s^2/4$ by Mantel, so Hall assigns each edge one of $\lceil M/4\rceil$ slots at an endpoint. Orient other pairs arbitrarily.

For a regular ordered pair, call a receiver atypical if its incomparable degree in the full source cluster is outside $[(p-\epsilon)q,(p+\epsilon)q]$ when the pair is medium. At extreme density, call it atypical if its minority degree exceeds $(\delta+\epsilon)q$. Each pair gives at most $2\epsilon q$ atypical receivers by regularity. Put in $E$ the regularity exception, clusters with more than $\sqrt\epsilon M$ irregular neighbors, and all points atypical for more than $\sqrt\epsilon M$ sources. Summing cluster degrees and atypical incidences gives $|E|\le(\epsilon+4\sqrt\epsilon)n$.

All but the typical medium demands can now be handled with ordinary weight-one profile extensions at total load $$O(1/h+\sqrt\epsilon+H_2(\alpha))\frac n{\ln n}
   +o(n/\ln n),
 \tag{1}$$ where $\alpha>0$ can be as small as desired. For completeness the budgets establishing (1) are as follows. Use $b=\lfloor\log_2 n-3\log_2\log_2 n\rfloor$ for the short blocks. Inside an initial interval, let each consecutive $b$-block send to later points and reverse outstanding within-block pairs individually. This costs $n/(hb)+O(2^b+b+1)$. Do the same within $E$, and use $E$ as the sole source for cross-pairs meeting $E$ just once; those costs are $O(|E|/b+2^b+b+1)$. For a retained receiver on irregular or atypical pairs, ordinary profiles cost at most $2\sqrt\epsilon M\lceil q/b\rceil$; source load across those pairs is $O(M2^b)$.

To handle typical extreme-density receivers, set $H=H_2(\alpha)$ and $K=\lfloor\log_2 n/(2H)\rfloor$. Choose $\delta$ so small that $2\delta<\alpha$ and $D_2(\alpha\Vert2\delta)>8H$, using binary relative entropy $D_2$. Randomly partition the full source cluster into $K$-blocks. Every typical receiver has minority degree at most $2\delta q$, so the hypergeometric exponential bound gives probability at most $2^{-K D_2(\alpha\Vert2\delta)}=O(n^{-4})$ of having over $\alpha K$ minority coordinates in a fixed block. This bound follows by applying Maclaurin’s inequality to the exponential factors of a sample without replacement, then optimizing as in the binomial Chernoff bound. A union bound over block and receiver pairs gives a partition with no such failure. There are then at most $2^{KH}\le\sqrt n$ profiles on each full block. Handle the less-than-$K$ remainder in $b$-blocks. The total load is $n/K+O(M(K/b+1))+O(M(\sqrt n+2^b))$, as used in (1). One may compute profiles on full clusters before restricting actual source supports to retained points, which does not increase their number. All small terms are uniform at fixed parameters.

# 3. Weights on medium pairs

Fix a medium pair $A\to B$, where $p$ is its incomparability density and both full clusters have size $q$. Let $p_-=p-\epsilon$, $p_+=p+\epsilon$, and set $$k=\left\lfloor\frac{\ln n-3\ln\ln n}{-\ln p_-}\right\rfloor .$$ For a typical retained receiver $y\in B$ of incomparable degree $d_y$ to $A$, assign $\binom{d_y-1}{k-1}^{-1}$ as its receiver weight for each $k$-subset $S$ of its incomparable neighborhood.

For a fixed $S$, order its eligible receivers by decreasing receiver weights $w_1\ge\cdots\ge w_t>w_{t+1}=0$. For each $i$ use the first $i$ receivers and the source support $S\setminus E$, and give the reversing partial extension weight $w_i-w_{i+1}$. If the source support is empty omit it. The total weight containing a receiver of rank $j$ in this construction is $w_j$. For any retained incomparable pair $x,y$, with $x\in A$, exactly $\binom{d_y-1}{k-1}$ eligible subsets contain $x$; hence its reverse demand receives weight one.

The receiver load from this pair is at most $\binom{d_y}{k}/\binom{d_y-1}{k-1}=d_y/k$. For a retained source $x$, all weights from one subset containing it telescope to at most the largest receiver weight. Its load is bounded by $$\frac{\binom{q-1}{k-1}}{\binom{\lceil p_-q\rceil-1}{k-1}}
 \le p_-^{-(k-1)}\exp(O_\delta(k^2/q))
 =O_\delta(n/(\ln n)^3).$$ The product bound follows by factoring $q$ and $p_-q$ from each of the $k-1$ numerator and denominator factors. Thus all source load is $o(n/\ln n)$. Combining the directed indegree bound with $Mq\le n$, the largest receiver load is bounded above by $$\left(\frac14+\frac1h\right)
 \sup_{\delta\le p\le1-\delta}(p+\epsilon)(-\ln(p-\epsilon))
 \,\frac{n}{\ln n}+o(n/\ln n).$$ Identical partial extensions can be combined and each combined weight capped at one without reducing any witness total below one.

At fixed $\delta$, the displayed supremum is at most $1/e+o(1)$ as $\epsilon\downarrow0$, since $p\ln(1/p)\le1/e$. Choose $h$ large and $\alpha$ small, then $\delta$ and $\epsilon$ as above, and take $n$ to infinity. Together with (1), this gives the upper coefficient $1/(4e)$.

# Related work and scope

The fractional framework and the degree upper bound are from Smith and Trotter (Smith and Trotter 2021). Kim et al. (Kim et al. 2020, Proposition 13) used the analogous random density obstruction for integral difference-graph covers. The part of the proof using ordered regularity is shared with the integral companion (Kravatskiy 2026); the new weighted step changes the per-pair cost from a worst-case profile count to the density factor $p\ln(1/p)$. The result determines the leading constant in the $n$-point problem, not an exact finite-$n$ value. The degree question is resolved in order, not with an exact constant. The fixed-width question is not addressed.

# AI Usage

OpenAI Dot developed the fractional profile weights and the weighted reversal bound, tied them to the ordered regularity construction, checked the original questions, and drafted the proof.

# AI Reviewers

A separate OpenAI research agent checked the layer-cake weights, pairwise coverage and loads, exceptional receiver totals, the random lower bound and degree regime, and the original scope.





Böttcher, Julia, Jan Hladký, and Diana Piguet. 2012. “The Tripartite Ramsey Number for Trees.” *Journal of Graph Theory* 69 (3): 264–300. <https://doi.org/10.1002/jgt.20582>.





Kim, Jinha, Ryan R. Martin, Tomáš Masařík, Warren Shull, Heather C. Smith, Andrew Uzzell, and Zhiyu Wang. 2020. “On Difference Graphs and the Local Dimension of Posets.” *European Journal of Combinatorics* 86: 103074. <https://doi.org/10.1016/j.ejc.2019.103074>.





Kravatskiy, Alexey. 2026. “The Largest Local Dimension of an n-Point Poset.” SLOP. <https://mathnotslop.github.io/results/combinatorics/kim-local-dimension-leading-constant/>.





Smith, Heather C., and William T. Trotter. 2021. “Fractional Local Dimension.” *Order* 38: 329–50. <https://doi.org/10.1007/s11083-020-09543-2>.




