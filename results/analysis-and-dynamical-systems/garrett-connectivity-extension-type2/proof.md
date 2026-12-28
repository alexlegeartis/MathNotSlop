# Abstract
Garrett asked whether the converse of the implication from almost continuity to connectivity fails on continua whose every nondegenerate connected subset is arcwise connected. We show that it fails on every nondegenerate continuum in this class. More generally, on any separable metric space with this arcwise connectedness property, a real-valued connectivity function on an arbitrary closed subset has a connectivity extension. The proof uses a single transfinite construction on the complement of the closed set and a gluing argument valid for arbitrary intersections of arcs with that set.

# Garrett's question
For a function $f:X\to\mathbb R$ write
$$
 \Gamma(f|C)=\{(x,f(x)):x\in C\}.
$$
It is a *connectivity function* if $\Gamma(f|C)$ is connected for every connected $C\subseteq X$, and is *almost continuous* in the sense of Stallings if every open subset of $X\times\mathbb R$ containing $\Gamma(f)$ contains the entire graph of a continuous real-valued function on $X$.

Garrett ([Garrett (1988)](http://topology.nipissingu.ca/tp/reprints/v13/tp13203.pdf), pp. 203–204) considers three types of metric continua: dendrites, continua whose every nondegenerate connected subset is arcwise connected (type (2)), and hereditarily locally connected continua. Defining $(*)$ as the implication from almost continuity to connectivity, he proves it for type (2) in Theorem 2 and proves the failure of its converse for dendrites in Theorem 4. He asks:

> “Whether or not the converse of $(*)$ fails for a continuum of type (2) is left as an open question.”
> — B. D. Garrett, [*When almost continuity implies connectivity*](http://topology.nipissingu.ca/tp/reprints/v13/tp13203.pdf#page=3), 1988, p. 204.

Since dendrites already belong to type (2), the issue is the general case beyond dendrites. We prove failure of the converse for every nondegenerate member of type (2). The singleton is a trivial exception because every real-valued function on it is continuous. The separate question concerning type (3) and restrictions to Baire-class-one functions are not addressed.

**Theorem.**
Let $X$ be a separable metric space in which each nondegenerate connected subset is arcwise connected, and let $A\subseteq X$ be closed.
Every real-valued connectivity function on $A$ extends to a real-valued connectivity function on $X$.

Consequently, every nondegenerate continuum of Garrett's type (2) admits a real-valued connectivity function which is not almost continuous.

# A closed-subset extension lemma
We prove the stronger arcwise statement without requiring any arcwise connectedness condition on the ambient space.

**Lemma.**
Let $X$ be a separable metric space and $A\subseteq X$ closed. Suppose $g:A\to\mathbb R$ has connected graph on every compact arc contained in $A$. Then $g$ extends to a function $f:X\to\mathbb R$ whose graph on every compact arc in $X$ is connected.

*Proof.*
Put $O=X\setminus A$ and $\mathfrak c=2^{\aleph_0}$. Consider all compact sets $K\subseteq D\times\mathbb R$ for which $D$ is a nondegenerate compact arc contained in $O$, and the projection of $K$ onto $D$ contains a nondegenerate subarc. Let $\mathcal K$ be this family of compact sets.

Since a separable metric space is second countable, $X\times\mathbb R$ has at most $\mathfrak c$ closed sets. Every $K\in\mathcal K$ is closed in that ambient space. Thus $|\mathcal K|\le\mathfrak c$. Moreover, the first-coordinate projection of each $K$ contains at least $\mathfrak c$ points, all belonging to $O$.

Well-order $\mathcal K=\{K_\alpha:\alpha<\kappa\}$ using the initial ordinal $\kappa\le\mathfrak c$. At stage $\alpha$, choose
$$
 (x_\alpha,y_\alpha)\in K_\alpha
 \quad\text{with}\quad
 x_\alpha\notin\{x_\beta:\beta<\alpha\}.
$$
There are only $|\alpha|<\mathfrak c$ previously used first coordinates, so the choice is possible, without any regularity assumption on $\mathfrak c$. Set $f(x_\alpha)=y_\alpha$, set $f=0$ on the remaining points of $O$, and set $f=g$ on $A$. This gives a function whose graph meets every $K\in\mathcal K$. In fact, its values on $O$ can be selected independently of the permissible function $g$.

**Arcs disjoint from $A$.**
Let $D\subseteq O$ be a nondegenerate compact arc. The graph $\Gamma(f|D)$ is dense in $D\times\mathbb R$. Indeed, every nonempty relatively open rectangle $U\times V$ in that product contains $J\times\{y\}$ for some nondegenerate compact subarc $J\subseteq U$ and $y\in V$; this compact set belongs to $\mathcal K$.

We claim that $\Gamma(f|D)$ is connected. Otherwise it has a separation into relatively clopen nonempty pieces $E_1,E_2$. There are disjoint open sets $W_1,W_2$ of $D\times\mathbb R$ containing the respective pieces: for example, take the points strictly closer to one piece than to the other, in a metric on the product. A point of $E_i$ has positive distance from the opposite piece by the relative separation. The projections of $W_1,W_2$ onto $D$ are relatively open, nonempty, and cover $D$, so they overlap at some $x_0\in D$. Take distinct $y_i$ with $(x_0,y_i)\in W_i$. Openness permits the choice of a nondegenerate compact subarc $J$ of $D$ such that
$$
 (x,y_i)\in W_i\qquad (x\in J,\ i=1,2).
$$
Each segment from $(x,y_1)$ to $(x,y_2)$ meets the complement of $W_1\cup W_2$, because a segment cannot be separated by these two disjoint open sets. Hence
$$
 K=\bigl(J\times[\min(y_1,y_2),\max(y_1,y_2)]\bigr)
       \setminus(W_1\cup W_2)
$$
is compact and projects onto all of $J$. It belongs to $\mathcal K$ but misses the graph, a contradiction.

It follows also that on each nondegenerate relatively open interval of an arc lying in $O$, the graph is dense in the corresponding product with $\mathbb R$ and connected. To obtain connectedness, exhaust the interval by increasing nondegenerate compact subarcs. Intervals containing one ambient endpoint admit the same exhaustion with that endpoint included.

**Arbitrary intersections with $A$.**
Let $B\subseteq X$ be a compact arc, identified with $I=[0,1]$ via a homeomorphism. Use $f$ also for the transported function, and put $F=B\cap A$, identified with a closed subset of $I$. If $F=\varnothing$, the preceding argument applies. If $F=I$, connectedness of the graph is given by the hypothesis on $g$.

In the remaining case, every component $C$ of $I\setminus F$ is a nondegenerate relatively open interval, possibly containing an endpoint of $I$. Its graph is connected and dense in $C\times\mathbb R$. The graph over each interval contained in $F$ is connected as well: for any two points in that interval the closed subinterval between them is an arc in $A$, so its graph is connected, and the graphs of the subintervals joining points to one fixed point give the assertion.

Suppose that $\Gamma(f|I)$ has a separation into nonempty relatively clopen sets $E_1,E_2$. We show that
$$
 P_i=\{t\in I:(t,f(t))\in E_i\}
$$
is relatively open for each $i$. Take $p\in P_1$. If $p\in I\setminus F$, its complementary interval has connected graph and lies entirely over $P_1$. If $p\in\operatorname{int}_I F$, choose a relative interval neighborhood of $p$ inside $F$; its connected graph belongs entirely to $E_1$.

It remains to consider $p\in\partial_I F$. By relative openness of $E_1$ in the graph, there is a relatively open interval $U$ around $p$ and a nonempty open real interval $V$ around $f(p)$ such that every graph point in $U\times V$ belongs to $E_1$. For any component $C$ of $I\setminus F$ meeting $U$, the graph over $C$ meets $U\times V$ by density. Its connectedness puts all of it in $E_1$. Consequently all graph points above $U\setminus F$ belong to $E_1$.

For every $t\in U\cap\partial_I F$, the point $(t,f(t))$ is in the closure of the graph above $U\setminus F$: any sufficiently small relative interval about $t$ meets that relatively open complement, contains a nondegenerate subarc of it, and its graph meets every nonempty open real interval by density. Relative closedness of $E_1$ therefore gives $(t,f(t))\in E_1$.

Finally, if $t\in U\cap\operatorname{int}_I F$, the component $J$ of $F$ containing $t$ is a closed nondegenerate interval. Since $p\in\partial_I F$, $J$ has an endpoint $e\in U\cap\partial_I F$ between $p$ and $t$, possibly $e=p$. The graph on $J$ is connected and contains $(e,f(e))\in E_1$, hence lies wholly in $E_1$. In particular $(t,f(t))\in E_1$.

These cases show $U\subseteq P_1$, so $P_1$ is relatively open at $p$. Interchanging the pieces proves the same for $P_2$. The two nonempty open sets $P_1,P_2$ partition $I$, contrary to its connectedness. Thus the graph on every compact arc in $X$ is connected.
∎

# Consequences
Suppose now that every nondegenerate connected subset of $X$ is arcwise connected. If $g$ is a connectivity function on a closed set $A$, it satisfies the hypothesis of the lemma. For any connected $C\subseteq X$, choose $x_0\in C$ when $C\ne\varnothing$. Each $x\ne x_0$ in $C$ is joined to $x_0$ by a compact arc contained in $C$. Their connected graphs all contain $(x_0,f(x_0))$ and their union is the graph over $C$ (the singleton case is immediate). Hence $f$ is a connectivity function. This last arc-to-connected-set implication is Garrett's Theorem 1 ([Garrett (1988)](http://topology.nipissingu.ca/tp/reprints/v13/tp13203.pdf), p. 205).

Let $X$ be a nondegenerate continuum of type (2) and take a compact arc $A\subseteq X$. Garrett ([Garrett (1988)](http://topology.nipissingu.ca/tp/reprints/v13/tp13203.pdf), p. 208, Theorem 4) invokes the classical existence of a connectivity function on the interval which is not almost continuous, citing Jones and Roberts. In particular Cornette ([Cornette (1966)](https://doi.org/10.4064/fm-58-2-183-192), §5) constructs a connectivity function $g_0:I\to I$ which is not almost continuous; Roberts ([Roberts (1965)](https://doi.org/10.4064/fm-57-2-173-179)) gives a related earlier example.

For clarity, $g_0$ is also not almost continuous when regarded as real-valued. If $U\subseteq I\times I$ is an open neighborhood of its graph with no continuous graph selector into $I$, let $r:\mathbb R\to I$ be the continuous clipping map $r(y)=\min(1,\max(0,y))$. The inverse image of $U$ under $(x,y)\mapsto(x,r(y))$ is open in $I\times\mathbb R$ and contains the graph. Any continuous real-valued graph selector for that neighborhood would clip to an inadmissible selector into $I$.

Transport this function to the arc $A$, obtaining a connectivity function $g$ which is not almost continuous. Since $A$ is compact in a metric space, it is closed. Let $f:X\to\mathbb R$ be the connectivity extension provided by the theorem. If $f$ were almost continuous, so would be its restriction to $A$: for an open neighborhood $W$ of $\Gamma(g)$ in $A\times\mathbb R$ with no continuous graph selector, the set
$$
 (X\times\mathbb R)\setminus\bigl((A\times\mathbb R)\setminus W\bigr)
$$
is open in $X\times\mathbb R$, because $A\times\mathbb R$ is closed. It contains $\Gamma(f)$; any continuous selector in it would restrict to a continuous selector in $W$, a contradiction. Thus $f$ is a connectivity function which is not almost continuous, as asserted.

# Related Work
Garrett's Theorems 3 and 4 ([Garrett (1988)](http://topology.nipissingu.ca/tp/reprints/v13/tp13203.pdf), pp. 206–208) prove the analogous subarc extension and converse failure for dendrites, using their unique-arc structure, and his Theorem 1 supplies the final passage from arcs to all connected subsets. The interval counterexample and restriction argument are therefore classical. Natkaniec ([Natkaniec (1992–1993)](https://doi.org/10.2307/44152297), Lemma 2.1, Proposition 2.2, Corollary 2.2) uses a closely related transfinite blocker construction for extensions of arcwise almost continuous functions. That result cannot preserve the prescribed non-almost-continuous function on an arc in our argument. The closed-set gluing above establishes connectivity instead, without unique arcs or any restrictions on the intersection of an arc with the closed set. Nadler ([Nadler (2004)](https://topology.nipissingu.ca/tp/reprints/v28/tp28116.pdf); [Nadler (2006)](https://doi.org/10.1016/j.topol.2005.03.012)) studies distinct questions about connected whole graphs and local connectivity functions; his 2004 Corollary 9 discussion also recalls the interval counterexample. No Borel or Baire regularity is claimed for the constructed function.

# AI Usage
OpenAI Dot developed the closed-subset extension argument and its application to Garrett's question, checked the original definitions and antecedents, and drafted the mathematical proof.

# AI Reviewers
A separate OpenAI researcher independently checked the original paper, the cardinality argument, the compact graph blockers, the gluing over arbitrary closed intersections, the conclusion about almost continuity, and the scoped priority search. No formal proof-assistant verification is claimed.

# References

B. D. Garrett (1988), “When almost continuity implies connectivity,” *Topology Proceedings* 13, 203–210. [Primary paper](http://topology.nipissingu.ca/tp/reprints/v13/tp13203.pdf).

J. L. Cornette (1966), “Connectivity functions and images on Peano continua,” *Fundamenta Mathematicae* 58(2), 183–192. https://doi.org/10.4064/fm-58-2-183-192.

J. H. Roberts (1965), “Zero-dimensional sets blocking connectivity functions,” *Fundamenta Mathematicae* 57(2), 173–179. https://doi.org/10.4064/fm-57-2-173-179.

Tomasz Natkaniec (1992–1993), “Arcwise almost continuous functions,” *Real Analysis Exchange* 18(2), 508–532. https://doi.org/10.2307/44152297.

Sam B. Nadler, Jr. (2004), “Continua on which all real-valued connected functions are connectivity functions,” *Topology Proceedings* 28(1), 229–239. [Primary paper](https://topology.nipissingu.ca/tp/reprints/v28/tp28116.pdf).

Sam B. Nadler, Jr. (2006), “Local connectivity functions on arcwise connected spaces and certain continua,” *Topology and its Applications* 153(8), 1279–1290. https://doi.org/10.1016/j.topol.2005.03.012.

