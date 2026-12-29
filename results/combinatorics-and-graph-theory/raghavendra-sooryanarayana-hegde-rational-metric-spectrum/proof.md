# The spectrum of rational metric dimensions of connected graphs (2014)

Alexey Kravatskiy

## The question

Raghavendra, Sooryanarayana and Hegde ([2014, §8(4), p. 15](https://cot.mathres.org/issues/COT201408.pdf#page=15)) ask which integer pairs $(m,n)$ can be realized by a connected simple graph $G$ of order $n$ and rational metric dimension $m$. Their preceding question asks for graphs having strictly smaller rational than ordinary metric dimension.

Write $d$ for graph distance and $N[u]$ for the closed neighborhood of $u$. The rational distance to a landmark $s$ is
$$
q(u,s)=\frac1{|N[u]|}\sum_{z\in N[u]}d(z,s).
$$
A set $S$ rationally resolves $G$ if the vectors $(q(u,s))_{s\in S}$ are distinct for distinct vertices $u$ outside $S$. Its minimum possible size is $\operatorname{rmd}(G)$. The ordinary metric dimension $\beta(G)$ is defined in the same way using $d$ instead of $q$.

## Realizing every dimension

**Theorem.** For every integer $n\ge2$,
$$
\{\operatorname{rmd}(G):G\text{ is connected and }|V(G)|=n\}
=\{1,2,\ldots,n-1\}.
$$
There exists a connected graph of order $n$ with $\operatorname{rmd}(G)<\beta(G)$ if and only if $n\ge4$.

*Proof.* The empty set cannot distinguish two vertices, and any set of $n-1$ vertices resolves vacuously. Thus the spectrum is contained in the stated interval.

We use the following observation. Suppose an automorphism exchanges vertices $a,b$ and fixes every other vertex. It maps $N[a]$ onto $N[b]$ and preserves distances, so $q(a,s)=q(b,s)$ for every $s\notin\{a,b\}$. Therefore a class of $t$ vertices for which every such transposition is an automorphism requires at least $t-1$ landmarks in the class. In particular this holds for vertices with identical closed neighborhoods (true twins), or identical open neighborhoods (false twins). The true-twin bound is already in [Raghavendra et al., Theorem 6.2 and Corollary 6.3](https://cot.mathres.org/issues/COT201408.pdf#page=12).

Fix $1\le m\le n-1$.

If $n=m+1$, take the complete graph $K_n$. All vertices have identical closed neighborhoods, giving rational metric dimension $n-1=m$.

If $n=m+2$, delete one edge $ab$ from $K_n$. Its endpoints form a false-twin class, and the remaining $n-2$ universal vertices form a true-twin class. Hence at least $1+(n-3)=m$ landmarks are necessary. Select $a$ and all but one universal vertex $c$. The unselected vertices are $b,c$. Their distances to the landmark $a$ satisfy
$$
q(c,a)=1,\qquad q(b,a)=\frac{n}{n-1}>1,
$$
since the sum of the distances from $a$ to all vertices is $n$, and omitting $a$ leaves this sum unchanged. Thus the selected $m$ vertices resolve.

Finally let $n\ge m+3$. Start with a clique $C$ of size $m+2$ and attach a path of $L=n-m-2$ new vertices $p_1,\dots,p_L$ at one clique vertex $c$, with edges $cp_1,p_1p_2,\dots,p_{L-1}p_L$. The other $m+1$ clique vertices are true twins, so at least $m$ landmarks are necessary.

Choose any $m$ of these twins as $S$, write $x$ for their unselected member, and fix $s\in S$. The vertices outside $S$ have rational distances
$$
\begin{aligned}
q(x,s)&=\frac{m+1}{m+2},\\
q(c,s)&=1,\\
q(p_j,s)&=j+1 &&(1\le j<L),\\
q(p_L,s)&=L+\tfrac12.
\end{aligned}
$$
Indeed $N[x]=C$, while $N[c]=C\cup\{p_1\}$. The usual distances from $s$ along the attached path are $d(p_j,s)=j+1$; averaging adjacent terms gives the displayed interior and terminal values. These rational distances are strictly increasing in the listed order, including $L=1$. Thus $S$ resolves and the dimension is precisely $m$.

For the strict inequality, take $m=1$ in the last construction. This is a triangle with a nonempty attached path and rational metric dimension one for every $n\ge4$. An ordinary resolving singleton in a connected graph forces the graph to be a path: each distance layer from the landmark contains exactly one vertex, and connectivity together with the distance inequality for adjacent vertices forces precisely consecutive-layer edges. Our triangle-tail graph is not a path, so its ordinary dimension is at least two. The connected graphs of orders two and three are $K_2,P_3,K_3$, and both dimensions coincide on each. At order one both dimensions are zero if empty resolving sets are admitted, or one if a positive cardinality is required. This completes the proof. $\square$

The exceptional order-one convention is stated separately because Remark 2.3 of the original paper claims the lower bound one and upper bound $n-1$, whereas its Theorem 3.1 claims rational dimension one for every positive-order path.

## Relation to previous work

The original paper already gives the complete-graph formula and the lower bound from true twins, as well as examples of strict inequality in its table of connected graphs on at most five vertices. Its Theorem 5.3 proposes the path-square construction. The stated range $n\ge3$ has two exceptions: $P_3^2=K_3$ and $P_4^2=K_4-ab$, both of rational dimension two. The clique-tail construction above addresses the all-order realization question directly.

Theorem 3.4 of the same paper gives a formula for complete multipartite graphs which is not valid for all positive part sizes: when all parts are singletons it would give zero instead of the known complete-graph value. Likewise its Theorem 3.3 gives an incorrect value for the star $K_{1,5}$. At least four of the five leaves must be landmarks; if exactly four are chosen, they are all leaves, and the unselected leaf and center both have rational distance $3/2$ to each landmark. Hence five landmarks are necessary and sufficient. These exceptions explain why we do not use the multipartite formula to realize the spectrum.

Padma and Jayalakshmi ([2017](https://www.scienpress.com/Upload/TMA/Vol%207_1_3.pdf)) study related resolving-set numbers for particular graph classes. Jayalakshmi and Padma ([2020, Theorem 3.1](https://doi.org/10.37418/amsj.9.10.66)) obtain rational metric dimension one for comb graphs with at least three spine vertices, giving another family on even orders. Padma, Sooryanarayana and Jayalakshmi ([2021](https://doi.org/10.28919/jmcs/6190)) study wheel graphs and related resolving parameters. These are distinct from the full order-dimension spectrum. No claim concerns §8(1) or §8(2) of the original paper.

## AI Usage

The construction and mathematical argument were developed with OpenAI Dot (Astra).

## AI Reviewers

An independent OpenAI Dot (Astra) reviewer checked the original definition and question, the twin lower bounds, rational distances for all three constructions, the strict-inequality companion, the exceptional source formulas, and related work.
