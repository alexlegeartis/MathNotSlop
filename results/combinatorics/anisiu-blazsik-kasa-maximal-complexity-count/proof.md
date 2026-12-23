# Original question

The maximum subword complexity of a finite word is the largest number of distinct consecutive factors of any one length. Let $M_q(N)$ count the words of length $N$ over a $q$-letter alphabet attaining the largest possible such complexity. Anisiu, Blázsik and Kása (Anisiu, Blázsik, and Kása 2002, abstract) write:

> An open problem is to find a formula for $M(N)$.

Their Proposition 3 already reduces the count to de Bruijn paths. Their Propositions 4 and 5 evaluate it at the de Bruijn endpoints.

# An all-length formula

For $q=1$ the count is one. When $q\ge2$ and $N\ge1$, take the unique $k\ge0$ with $q^k+k\le N\le q^{k+1}+k$, and write $Q=q^{k+1}$ and $L=N-k$. Let $G$ have length-$k$ words as vertices and length-$(k+1)$ words as distinct edges from their prefix to their suffix. For each $L$-edge subset $F$, retain its incident vertices only. Write $d_F^+$, $d_F^-$, and $A_F$ for the out-degrees, in-degrees, and adjacency matrix, with loops included. Call $t$ admissible if $F$ is balanced or if $d_F^+-d_F^-=e_s-e_t$ for some $s\ne t$. Put $$\tau_t(F)=\det\bigl(\operatorname{diag}(d_F^+)-A_F\bigr)^{(t)},$$ where the superscript means delete the row and column of $t$ (an empty determinant is one). The formula is $$M_q(N)=\sum_{\substack{F\subseteq E(G)\\|F|=L}}
      \ \sum_{t\ \mathrm{admissible}}\tau_t(F)
      \prod_v\bigl(d_F^+(v)-1+\mathbf 1_{\{v=t\}}\bigr)!.$$

By (Anisiu, Blázsik, and Kása 2002, Proposition 3), a maximizing word has $L$ distinct length-$(k+1)$ factors. These record exactly its ordered edge trail. At the lower boundary $N=q^k+k$, an alternative maximizer that displays all $q^k$ length-$k$ factors also has no repeated $(k+1)$-factor: such a repetition would give two distinct equal-position pairs of $k$-factors, whereas only one pair can repeat. The case $k=0$ is just distinct letters.

Group trails by edge set and terminal vertex. The last departure from each nonterminal vertex in an Euler trail is an edge of an arborescence directed towards the terminal $t$. No cycle of these edges is possible, since their traversal times would have to increase along the cycle. Conversely, choose such a tree, put each tree edge last in its vertex’s outgoing list, and order the other edges freely. Follow the lists from the required start (from $t$ if balanced). Degree balance forces the trail to stop at $t$. If unused edges remain, they form a balanced graph; an unused outgoing edge implies an unused last tree edge, and thus an unused outgoing edge at its next vertex. Following the tree yields an unused outgoing edge at $t$, a contradiction. This is the last-exit proof of the Euler-trail count; the directed matrix-tree theorem supplies $\tau_t(F)$. Summation gives the formula.

# Two counts near a de Bruijn endpoint

Let $T=(q!)^{q^k}/Q$ be the classical count of cyclic Euler tours in $G$, so the known endpoint count is $QT$. For $L=Q-1$ the formula simplifies to $$M_q(k+Q-1)=T\left[Q-q+\frac{q(Q-1)}{q-1}\right].$$ Deleting a nonloop leaves an open trail and is reversed by closing that trail with the missing edge. For a deleted loop, each residual cyclic tour offers $q-1$ possible positions for its insertion and $Q-1$ linear starts. There are $q$ loops.

For $k\ge1$, put $C=\binom q2$ and $$R_2=\frac{q-1+2(-1/q)^k}{(q+1)(q-1)^2}.$$ Then $$M_q(k+Q-2)=T\left[Q-2q+\frac{q(Q-q)}{q-1}
      +\frac{C(Q-2)}{(q-1)^2}+C(Q-2q)R_2\right].$$ Two deleted loops at distinct vertices give the third term: each loop has $q-1$ possible insertion positions, and the residual tour has $Q-2$ linear starts. Deleting one loop first and a nonloop second gives the second term. Two deleted nonloops can leave a trail only when they form a directed two-edge path or a two-cycle. Count consecutive nonloop pairs in the full tours, $Q-2q$ per tour since loops are at distinct vertices. This gives the first term before adjusting the two-cycles. A two-cycle may be inserted into a residual cyclic tour in $2(q-1)$ ways, but its residual tour has $Q-2$ linear starts. Thus the correction per two-cycle is $Q-2q$ times the residual cyclic tour count. There are $C$ two-cycles, corresponding to two distinct alternating letters.

Let $u,v$ be the alternating vertices of a deleted two-cycle, $w=e_u-e_v$, and $P=A_G/q$. Deleting the two edges subtracts $ww^{\mathsf T}$ from the Laplacian. The matrix determinant lemma on a rooted minor gives the ratio of residual to full tree counts as $1-w^{\mathsf T}x$, where $q(I-P)x=w$. We can take $x=q^{-1}\sum_{j=0}^{k-1}P^jw$, since $P^k$ is uniform averaging. Subtracting a constant from $x$ to make its root value zero does not change $w^{\mathsf T}x$. For $j<k$, retained symbols determine uniquely which of the two alternating vertices a $j$-step transition can reach, with probability $q^{-j}$; hence $w^{\mathsf T}P^jw=2(-1/q)^j$. The resulting tree ratio is $1-2(1-(-1/q)^k)/(q+1)$. The cyclic tour formula, given by dividing the rooted linear count by the root’s out-degree, adds a factorial ratio $1/(q-1)^2$ for the two affected degrees. Thus the residual cyclic tour ratio is $R_2$, as used above.

For example, on a binary alphabet the counts at the preceding two lengths are $40,48$ for $k=2$, and $704,912$ for $k=3$. The formula is an explicit finite sum, not a general elementary product; when $Q-L$ is fixed the number of edge subsets in it is polynomial in $Q$.

#### Related work.

The de Bruijn correspondence and the endpoint counts are from the source paper and the classical de Bruijn enumeration. The new formula combines the correspondence with the classical BEST last-exit rule and directed matrix-tree theorem.

#### AI Usage.

OpenAI Dot developed the edge-set formula and evaluated the two deficit cases, including the two-cycle perturbation. Small cases were checked by exact direct enumeration; the proof does not rely on the checks.

#### AI Reviewers.

A separate OpenAI agent independently checked the original scope, last-exit enumeration and both deficit evaluations.





Anisiu, Mira-Cristiana, Zoltán Blázsik, and Zoltán Kása. 2002. “Maximal Complexity of Finite Words.” *Pure Mathematics and Applications* 13 (1–2): 39–48. <https://arxiv.org/abs/1002.2724>.




