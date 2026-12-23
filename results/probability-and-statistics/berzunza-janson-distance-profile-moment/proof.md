# Original question

Let $T_n$ be a critical Galton–Watson tree conditioned to have $n$ vertices. Write $\Lambda_n(i)$ for the number of ordered vertex pairs at graph distance $i$. Berzunza Ojeda and Janson prove $\mathbb E\Lambda_n(i)^r\le C_r i^r n^r$ for integral $r\ge1$ if the offspring law has a finite $(r+1)$-st moment. Their Problem 14.4 asks:

> Does (14.3) hold without the assumption (14.2)? *Berzunza Ojeda and Janson, [2020 preprint, p. 29](https://arxiv.org/pdf/2009.00572v1); [journal, p. 393](https://uu.diva-portal.org/smash/get/diva2%3A1719602/FULLTEXT01.pdf), where the equations are (121) and (120).*



**Theorem 1**. *Let the ordinary offspring $\xi$ have mean one and finite positive variance. For every real $r>0$ there are constants $c_r,C_r>0$ for which $$\mathbb E\Lambda_n(i)^r
  \le C_r (in)^r e^{-c_r i^2/n}$$ for all integers $i\ge1$ and admissible $n$.*



# Counting marked forests

First fix an integer $r\ge1$ and $i\le\sqrt n$. Consider a list of $c$ disjoint marked ordered tree patterns, with $s$ vertices in all, to be embedded as connected subtrees of $T_n$. The embeddings need not be fringe subtrees. Let $d_v$ be the marked outdegree of each pattern vertex, and $b=\sum_v(d_v-2)_+$. If $s\le r(i+1)$ and at most $2r$ vertices have $d_v\ge2$, we claim that the expected number of embeddings is at most $$\label{embed}
  C_r n^{c+b/2}.$$

Write $p_k=\mathbb P(\xi=k)$. At a pattern vertex, record the host outdegree $k_v\ge d_v$ and which $d_v$ child slots are marked. The factor after summing positions of these ordered slots is $p_{k_v}\binom{k_v}{d_v}$. Contract each component to a distinguished vertex; its unmarked children are ordered by a depth-first sweep of the recorded slots. This is reversible: expand the marked patterns and put the ordered hanging subtrees into those same slots. It remains reversible when two components were joined by an unmarked edge. Component $j$ becomes a vertex of outdegree $M_j=\sum_{v\in j}(k_v-d_v)$.

The contracted tree has $N=n-s+c$ vertices. With the pattern outdegrees and slots fixed, and their factors left out, its total weight is $$\label{cycle}
  \frac{(N)_c}{N}\,
  \mathbb P\!\left(S_{n-s}=-1-\sum_{j=1}^c(M_j-1)\right),$$ where $(N)_c=N(N-1)\cdots(N-c+1)$ and $S_m$ is the sum of $m$ independent copies of $\xi-1$. In fact the $c$ labelled positions can be placed in $(N)_c$ ways. The cycle lemma retains precisely one of the $N$ rotations of a depth-first degree list of total shifted outdegree $-1$. Rotating simultaneously the weights and the distinguished positions preserves the endpoint total. This proves <a href="#cycle" data-reference-type="eqref" data-reference="cycle">[cycle]</a> even with different marked outdegrees.

For $m=n-s\asymp n$ and every integer $D$, the one-sided local bound $$\label{local}
 \mathbb P(S_m=-D)\le C n^{-1/2} e^{-c D_+^2/n}$$ follows by splitting the walk in half. If $D>0$, one half has sum at most $-D/2$, which costs $O(e^{-cD^2/n})$ by Chernoff’s inequality, since $\xi-1\ge-1$ and the second moment is finite. Given that half, matching the endpoint costs $O(n^{-1/2})$ by the uniform lattice local central limit theorem for the other half. For $D\le0$ the local bound alone suffices; an endpoint with $D>m$ is impossible.

In <a href="#cycle" data-reference-type="eqref" data-reference="cycle">[cycle]</a>, $D=\sum_v k_v-s+1$, since there are $s-c$ marked edges. For $U=\sum_{v:d_v>2} k_v$ we have $D_+^2\ge U^2/2-s^2$. As $s=O_r(\sqrt n)$, the probability in <a href="#cycle" data-reference-type="eqref" data-reference="cycle">[cycle]</a> is bounded by $$C_r n^{-1/2}\prod_{v:d_v>2} e^{-c' k_v^2/n}.$$ Now sum all the offspring and slot factors. For $d_v=0,1$ the factors sum to one; for $d_v=2$ finite variance suffices. For $d_v>2$, $$\sum_k p_k\binom{k}{d_v}e^{-c'k^2/n}
 \le C_{d_v}\,n^{(d_v-2)/2}\,\mathbb E\xi^2 .$$ There are only $O(r)$ such branching vertices, so the total bound is $C_r n^{b/2}$ times the probability factor $n^{-1/2}$ and the prefactor $O(n^{c-1})$ in <a href="#cycle" data-reference-type="eqref" data-reference="cycle">[cycle]</a>. Finally, the conditioning probability is of order $n^{-3/2}$ on admissible sizes by the size formula and lattice local central limit theorem. Dividing proves <a href="#embed" data-reference-type="eqref" data-reference="embed">[embed]</a>.

# Constraints on the segment lengths

Expand $\Lambda_n(i)^r$ as a count of ordered $r$-tuples of directed paths of length $i$. Their union is a forest of $c$ nontrivial components. Each is rooted at the closest vertex to the original root. Suppress every vertex with one marked child which is not an endpoint, retaining the positive lengths of the resulting segments. A component root with one marked child is itself an endpoint and is retained.

Let $M\le2r$ be the number of distinct path endpoints, $L\le M$ the number of rooted leaves, and $B$ the number of marked outdegrees at least two. Every rooted leaf is a path endpoint. Summing the outdegrees gives $B+b=L-c$. Thus the reduced shapes with their ordered endpoint assignments form a finite list depending on $r$, and the number $E$ of segments is at most $M+B-c=M+L-2c-b$.

Each length belongs to $\{1,\ldots,i\}$: a path using a segment uses all of it because all endpoints and branching vertices were retained. The $r$ requirements that the paths have length $i$ are linear equations in these lengths. The submatrix on the $L$ segments incident to rooted leaves has no zero column and at most two nonzero entries in each row. A row basis must cover all these columns, so its rank is at least $L/2$. Fixing the nonpivot lengths then determines the pivot lengths, allowing at most $$i^{E-L/2}\le i^{3r-2c-b}$$ length assignments. If a component contains $r_j$ of the marked paths and has any branch, its contribution to $b$ is $L_j-1-B_j\le L_j-2\le2r_j-2$; a path component contributes zero. Hence $b\le2(r-c)$.

By <a href="#embed" data-reference-type="eqref" data-reference="embed">[embed]</a>, the contribution of any one reduced shape and endpoint assignment, summed over its lengths, is at most $$C_r n^{c+b/2} i^{3r-2c-b}
  = C_r n^r i^r (i^2/n)^{r-c-b/2}
  \le C_r n^r i^r .$$ The finite sum bounds the required moment for $i\le\sqrt n$. Possible repeated endpoints and repeated paths are already included in the endpoint assignments. The Gaussian factor can be included in this range at only a constant cost. For $i>\sqrt n$, the original broader bound $\mathbb E\Lambda_n(i)^r\le
C_r n^{3r/2}e^{-c i^2/n}$ (Berzunza Ojeda and Janson 2022, Theorem 14.1(i)) implies the theorem. Small admissible $n$ are absorbed into the constants, and a higher integer moment gives the estimate for real $r>0$ by Lyapunov’s inequality.

# Related work and scope

The cycle lemma and conditioned degree-list representations are standard ingredients for Galton–Watson trees; see Janson (Janson 2012). The original paper already proves the large-distance estimate and the desired short-distance bound with higher moments. Here the extra offspring moments are replaced by a Gaussian penalty for the contracted endpoint, and the cost of each large branching degree is balanced by the smaller length system. The same argument does not remove the known higher-moment requirements for a single-root generation profile.

# AI Usage

OpenAI Dot developed the marked-component contraction, endpoint bound and rank compensation, then checked that the count includes intersecting and repeated paths. No numerical or formal verification was used.

# AI Reviewers

An independent OpenAI review checked the exact original Problem 14.4, the labelled rotation count, one-sided local bound, branching cost, leaf-column rank and final moment comparison.





Berzunza Ojeda, Gabriel, and Svante Janson. 2022. “The Distance Profile of Rooted and Unrooted Simply Generated Trees.” *Combinatorics, Probability and Computing* 31: 368–410. <https://doi.org/10.1017/S0963548321000304>.





Janson, Svante. 2012. “Simply Generated Trees, Conditioned Galton–Watson Trees, Random Allocations and Condensation.” *Probability Surveys* 9: 103–252. <https://doi.org/10.1214/11-PS188>.




