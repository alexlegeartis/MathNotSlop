::: slopquestion
For fixed order and size among threshold graphs, does every almost alternating graph maximize each matching count, strictly for each admissible matching size at least two against every non-almost-alternating graph?
:::

# Two polynomial identities

Use the binary threshold-graph codes of [@kr]: read a word from right to left, prepending a vertex isolated from or dominating the suffix according to whether the bit is zero or one. The final bit is immaterial. Write $T(w)$ for the graph with code $w$, $P_G(x)=\sum_k m_k(G)x^k$ for its matching polynomial, and $\nu(G)=\deg P_G$.

The operator for adding a dominating vertex to a graph of order $n$ is $$L_n P=P+x(nP-2xP'),\qquad L_n(x^2P)=x^2L_{n-4}P .$$ The first formula counts the $n-2k$ unmatched vertices in every $k$-edge matching, and the second follows by differentiation. An isolated vertex leaves the polynomial unchanged.

For arbitrary prefix $\sigma$, suffix $\tau$, and integer $j\ge3$, we claim $$\begin{aligned}
&P_{T(\sigma101^{j-2}01\tau)}-P_{T(\sigma01^j0\tau)}\notag\\
 &=(j-2)x^2P_{T(\sigma1^{j-2}\tau)},\\\
&P_{T(\sigma010^{j-2}10\tau)}-P_{T(\sigma10^j1\tau)}\notag\\
 &=(j-2)x^2P_{T(\sigma0^{j-2}\tau)}.
\end{aligned}$$ These are the bracket moves of [@kr Lemma 3.13], with a coefficientwise exact improvement.

First take the prefix empty, and write $S=T(\tau)$. In the first move label the two zero vertices $u,v$, and the $j$ clique vertices $z,w$ and the remaining set $C$ of size $j-2$. The old order is $u,z,C,w,v$ and the new order $z,u,C,v,w$. The only changed edges are removal of $vw$ and addition of $uz$. Let $H$ be the common graph without either edge. The difference of matching polynomials is $$x\big(P_{H-\{u,z\}}-P_{H-\{v,w\}}\big).$$ Indeed, matchings using an added edge are counted by the residual polynomial times $x$. In the first residual, the graph consists of a $(j-1)$-clique joined to $S$, with $v$ joined to the $j-2$ clique vertices of $C$. The second residual is the same clique joined to $S$, plus an isolated $u$. Counting the matchings that use $v$ in the first residual gives exactly $(j-2)xP_{K_{j-2}\vee S}$. This proves (1).

In the second move the two one vertices are $u,v$ and the zeros are $w,z$ and $C$ of size $j-2$, in old order $u,w,C,z,v$ and new order $w,u,C,v,z$. The move removes $uw$ and adds $vz$. In their common graph $H$, $u$ is joined to $v,C,z,S$, $v$ to $u,S$, and $w$ is isolated. The difference is $$x\big(P_{H-\{v,z\}}-P_{H-\{u,w\}}\big).$$ The first residual contains $u$ joined to $S$ and $C$, plus $w$ isolated. The second contains $v$ joined to $S$, with all $C$ and $z$ isolated. Matchings not using either distinguished vertex, or using an edge from it to $S$, have identical counts. The extra matchings use one of the $j-2$ edges from $u$ to $C$, giving $(j-2)xP_S$ in the residual difference. This proves (2), since isolated zero vertices do not change the polynomial.

Each original and new graph in the two identities has exactly four more vertices than its displayed residual. Adding a common prefix propagates the identities by $L_n(x^2P)=x^2L_{n-4}P$ and the identity operator for isolated vertices. Keeping the isolated vertices in the second residual matters for this argument.

# Complete support of the improvement

In either transformation, the new graph has matching number exactly two plus that of the displayed residual. For empty prefixes in the second move, every edge outside $S$ meets one of the two new dominating vertices, so at most two such edges are available; the opposite bound follows from (2) at the highest nonzero degree.

For the first move let a matching of the new graph use $r$ edges within $S$, leaving $h=|S|-2r$ available suffix vertices. Its other edges meet at least one of the $j$ clique vertices, and have endpoints among at most $h+j+2$ vertices. Their number is bounded by $$\min\{j,\lfloor(h+j+2)/2\rfloor\}.$$ In the residual $K_{j-2}\vee S$, retain the same $r$ suffix edges, join as many remaining suffix vertices as possible to distinct clique vertices, and pair the remaining clique vertices. This adds exactly $$\min\{j-2,\lfloor(h+j-2)/2\rfloor\}$$ edges, two fewer than the upper bound. This proves the claimed upper bound for the new matching number; the opposite inequality follows from (1).

Under prefix additions, an isolated vertex leaves the matching number unchanged. A dominating vertex increases the matching number precisely when a maximum matching leaves an unmatched vertex, that is, when $n>2\nu$. The new and residual orders differ by four and their matching numbers by two, so this condition agrees for both. The equality of matching numbers up to the shift of two therefore holds for arbitrary prefixes.

Every graph with matching number $r$ has a matching of every size between zero and $r$, by taking subsets of a maximum matching. Consequently each bracket move strictly increases every coefficient with index $2\le k\le\nu(\text{new})$ and weakly increases all coefficients.

# Global extremality

Keough and Radcliffe show that every non-almost-alternating threshold graph has either a bracketed string or a separation issue [@kr Lemma 3.9]. In the latter case the finite sequence of $ab$-switches in their proof of Lemma 3.14 produces a bracketed string. These switches preserve every matching count by their Lemma 3.11. Apply (1) or (2) at the resulting bracket; this increases the total matching count strictly while preserving the number of vertices and edges, as the coefficients of degree zero and one are unchanged. Since the family of graphs of fixed order and size is finite, iteration terminates at an almost alternating graph. By their Corollary 3.12 all almost alternating graphs of those parameters have the same matching polynomial.

Hence every coefficient is at most that of any almost alternating graph $A$. If the starting graph was not almost alternating, at least one bracket move occurred. Consider the last such move. Its output has matching number $\nu(A)$ since any later $ab$-switches preserve the matching polynomial. By the support result, that last move strictly increased each coefficient indexed by $2\le k\le\nu(A)$, and all earlier moves were nondecreasing. This gives exactly the strict inequalities in Conjecture 4.4. The coefficients of degrees zero and one agree, and degrees above $\nu(A)$ vanish. No statement for unrestricted graphs is claimed.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the two exact matching-polynomial identities and the matching-number support argument. Independent finite checks over 9,228 cases aided discovery, but are not used in the proof. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked the exact conjecture and cited reduction, local edge changes, residual sizes and matching-number argument, and strictness at the last move.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
