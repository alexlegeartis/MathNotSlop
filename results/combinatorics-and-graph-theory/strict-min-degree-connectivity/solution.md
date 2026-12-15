# A Strict Minimum-Degree Bound for Highly Connected Subgraphs

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

For some absolute $C<3$ and every positive integer $k$, every graph of minimum degree at least $Ck-1$ contains a $(k+1)$-connected subgraph. This proves Krone's minimum-degree conjecture. We show that when the order divided by $k$ tends to a finite limit greater than two, near equality in a truncated degree-deficit inequality forces the graph to be close to the join of a clique and an independent set. For arbitrary orders we follow nested separations. Two nearly complete sets from different steps cannot combine into a nearly complete set of order appreciably larger than $k$. This restriction gives a harmonic sum bounded by a constant, contradicting the number of steps required.

## 1. The minimum-degree problem

All graphs are finite, simple and undirected. Connectivity means vertex connectivity. Fix a positive integer $k$ and call a graph *thin* if it has no $(k+1)$-connected subgraph. This property passes to subgraphs.

**Theorem 1.** There exists an absolute constant $C<3$ such that for every positive integer $k$, every graph $G$ with $\delta(G)\ge Ck-1$ has a $(k+1)$-connected subgraph.

Mader's 1979 conjecture concerns *average* degree at least $3k-1$ [2]. Krone [1] proved that the same threshold on *minimum* degree suffices even if the subgraph must have more than $2k$ vertices. He asked whether dropping the size requirement allows a constant strictly below three. The conjecture first appeared with threshold $Ck$ in 2025 and with $Ck-1$ in the revision of March 2026. We prove the latter form. The proof does not give an optimized value of $C$ and makes no assertion about Mader's average-degree problem.

For $q\le3$ write

$$
 m_q(d)=\min\{k,\max\{0,qk-d\}\},\qquad
 M_q(G)=\sum_{v\in V(G)}m_q(d_G(v)).
$$

We use $m_q(G,U)$ for the sum over just $U\subseteq V(G)$. An *extension* from $A$ to $G$ uses a separation into induced subgraphs $A,B$ with union $G$, overlap $S=V(A)\cap V(B)$ of size $k$, and both differences nonempty. Write $X=V(B)\setminus S$, $t=|X|$. There are no edges from $X$ to $V(A)\setminus S$. Every thin graph of order greater than $2k$ admits such a separation: enlarge a disconnecting set of size at most $k$ while retaining two vertices in different components. The decrease in deficit on the old vertices is

$$
 R_q=M_q(A)-m_q(G,V(A)),\qquad
 0\le R_q\le e(S,X)\le kt,\qquad
 M_q(G)-M_q(A)=m_q(G,X)-R_q.                 \tag{1}
$$

Here $e(S,X)$ counts edges between the indicated sets. The inequality follows because an added edge reduces the deficit at its old end by at most one.

**Lemma 2.** If $G$ is thin and $n=|V(G)|\ge2k$, then $M_3(G)\ge2k^2$.

*Proof.* This is Krone's truncated-deficit argument [1], with $3k$ in place of $3k-1$. At $n=2k$ every vertex contributes $k$. For $n>2k$ choose a separation with $|A|\ge |B|$, writing $|A|$ for the order. If $|A|\le2k$, the vertices off $S$ each contribute $k$ and those on $S$ at least $3k-n$, giving $k(n-k)+k(3k-n)=2k^2$. If $|A|\ge2k$ and $t\le k$, then $m_3(G,X)=kt$ and (1) permits induction on $A$. Otherwise use induction on both children and

$$
 M_q(G)\ge M_q(A)+M_q(B)-2k^2.              \tag{2}
$$

Indeed the two sums on $S$ total at most $2k^2$, and vertices off $S$ retain their degrees. ∎

## 2. Two consequences of near equality

In asymptotic statements $k\to\infty$. We pass to subsequences whenever finitely many bounded ratios need limits. A set of $O(k)$ vertices is *nearly complete* if only $o(k^2)$ edges are missing within it.

**Lemma 3.** In a thin graph any nearly complete set has size at most $k+o(k)$. Furthermore, suppose the graph has order $O(k)$ and a set $Q$ of $k$ vertices misses just $o(k^2)$ edges incident with $Q$, counting both internal and external pairs. Then the complement of $Q$ spans $o(k^2)$ edges.

*Proof.* After discarding $o(k)$ vertices one may bound the number of missing neighbors per retained vertex by $o(k)$: use, for instance, the square root of twice the number of missing edges as a threshold. A nearly complete set of size at least $(1+\gamma)k$ for fixed $\gamma>0$ would thus give a graph remaining connected after any $k$ deletions, since at least $\gamma k-o(k)$ vertices remain and every two have a common neighbor.

For the second assertion discard $o(k)$ vertices on each side so the missing incidences per vertex are $o(k)$. Write $Q'$ for the surviving part of $Q$. If the exterior still spans $\Omega(k^2)$ edges along a subsequence, it contains a subgraph of minimum degree at least $3r$, where $r=\lfloor\gamma k\rfloor$ for some fixed $\gamma>0$: repeatedly remove vertices of degree less than $3r$, choosing $\gamma$ small enough that these deletions cannot remove every edge. Lemma 2 with parameter $r$ gives an $(r+1)$-connected subgraph $D$ there. The graph induced by $Q'\cup V(D)$ survives any $k$ deletions connected. If at least $r/2$ vertices of $Q'$ remain, they are connected and every remaining exterior vertex has a neighbor among them. Otherwise fewer than $r$ vertices of $D$ were deleted, so $D$ remains connected with at least $r/2-o(k)$ vertices and meets the neighborhood of every remaining vertex of $Q'$. This contradicts thinness. ∎

Consider now a chain of extensions, with all graphs induced in the next, and a total of at most $Lk$ new vertices for a fixed $L$. Use $q=3-o(1)$, fixed along each chain. At each step the *loss* is $e(S,X)-R_q$, a nonnegative number.

**Lemma 4.** Suppose the sum of losses over the chain is $o(k^2)$. The initial degree of a vertex is its degree at the first stage containing it, including its own extension if it is new. There is a sequence $\eta=\eta_k\to0$ such that the following holds. Vertices of initial degree at most $(2-\eta)k$ together acquire only $o(k^2)$ new incidences in later steps. Their total decrease in deficit is also $o(k^2)$.

*Proof.* Choose $\eta>0$ tending to zero so slowly that $3-q\le\eta/2$ and total loss is $o(\eta k^2)$. For a vertex of the stated initial degree the first $\eta k/2$ increments of its degree cannot reduce its deficit, which is capped at $k$. If it acquires $g$ edges later, it contributes at least $\min\{g,\eta k/2\}$ to the loss, by telescoping its own deficit. Since $g\le Lk$, summing gives the first assertion and hence the second. Each edge from an old vertex to a new one is charged once, when its new end first appears. No assumption is made that consecutive separators are disjoint. ∎

## 3. Stability for graphs of order proportional to $k$

**Proposition 5.** Let $G$ be thin with $|G|/k\to a$, where $2<a<\infty$, and $M_3(G)=2k^2+o(k^2)$. Then $a\le3$ and $G$ differs by $o(k^2)$ edges from a clique on $k$ vertices joined to an independent set on the remaining vertices.

*Proof.* We use induction on an integer upper bound $N$ for $2a$. The case $N\le4$ is empty. In this proof and below, a clique or independent part in the conclusion refers to the corresponding vertex set in the edited graph, with its original incidences known up to $o(k^2)$ errors. It suffices to obtain the conclusion along a further subsequence of any given subsequence: otherwise the minimum number of edits, divided by $k^2$, stays bounded away from zero on some subsequence.

Starting from $G$, take separations with $|A|\ge|B|$ while the current order exceeds $2k$. Descend to $A$ if $|A|\ge2k$ and $t\le k/2$, and stop otherwise. Let $H$ be the graph at which we stop, with $|H|/k\to h\ge2$. Reversing the descent gives a chain of small extensions from $H$ to $G$. At each step $m_3(G_{\mathrm{step}},X)=kt$, so by (1) and Lemma 2,

$$
 M_3(H)=2k^2+o(k^2),\qquad
 \sum (kt-R_3)=o(k^2).
$$

In particular both total loss and total missing edges between each $S$ and its $X$ are $o(k^2)$.

*First consider $H$ when $h>2$.* We claim that $H$ itself has the required form. Use the separation at which we stopped. If $|A|<2k$, both children have order at most $2k$, so $h\le3$. Equality up to $o(k^2)$ in the first separation bound of Lemma 2 gives

$$
 \sum_{s\in S}\min\{|H|-2k,\ |H|-d_H(s)\}=o(k^2).
$$

Since $h>2$, the set $S$ misses $o(k^2)$ incidences. Lemma 3 gives the claim.

It remains to treat $|A|\ge2k$ and $t>k/2$. Let $|A|/k\to b$ and $|B|/k\to c$. Thus $2\le b\le a-1/2$, $3/2\le c\le b$. If $c>2$, by (2) and Lemma 2 both children have deficit $2k^2+o(k^2)$, and

$$
 m_3(A,S)=k^2+o(k^2),\quad m_3(B,S)=k^2+o(k^2),\quad
 m_3(H,S)=o(k^2).
$$

Indeed these are the three possible sources of slack in (2). By induction both children have the claimed form, since $2b,2c\le N-1$. In a child of limiting order ratio $b>2$ all but $o(k)$ clique vertices have degree $(b+o(1))k$ and the remaining part has degree $(1+o(1))k$ apart from $o(k)$ exceptions. Thus $S$ contains only $o(k)$ clique vertices of either child. Almost every vertex of $S$ has degree at most $(2+o(1))k$ in $H$, contradicting the last display.

If $c\le2$, the new vertices $X$ in the extension from $A$ to $H$ each contribute $k-o(k)$. By (1), $M_3(A)=2k^2+o(k^2)$, $R_3=kt+o(k^2)$, and $S$ misses $o(k^2)$ edges to $X$. Lemma 4 applied to this one extension implies that all but $o(k)$ members of $S$ have degree at least $(2-o(1))k$ in $A$: each of them apart from $o(k)$ exceptions receives $t-o(k)$ edges. If $b=2$, they are therefore almost universal in $A$, and $h=b+c-1\le3$. If $b>2$, induction on $A$ shows that $S$ agrees with its clique up to $o(k)$ vertices. In this case

$$
 kt+o(k^2)=R_3\le m_3(A,S)=(3-b)k^2+o(k^2).
$$

Again $h\le3$. In either case $S$ misses $o(k^2)$ incident edges in $H$, so Lemma 3 proves the claim.

*Now restore the small extensions.* Write $u=|G|-|H|$. If $u=o(k)$ then $h=a>2$ and the claim for $H$ suffices. Otherwise $u/k\to a-h>0$. The total decrease on old vertices, summed over all steps, is $ku+o(k^2)$. Every newly introduced vertex starts with degree at most $3k/2$. By Lemma 4 these vertices contribute only $o(k^2)$ of the decrease, and receive only $o(k^2)$ edges in subsequent steps. If $h>2$, the same applies to the independent part of $H$ apart from $o(k)$ vertices. Thus the clique $Q$ in $H$ supplies $ku+o(k^2)$ of decrease and hence has all but $o(k^2)$ possible edges to the new vertices. Since its available deficit was $(3-h)k^2+o(k^2)$, we have $a\le3$.

When $h=2$ we do not assume any structure for $H$. Let $U$ consist of the vertices of $H$ with degree greater than $(2-\eta)k$, with $\eta$ from Lemma 4. They supply $ku+o(k^2)$ of decrease. Each supplies at most $u$, so $|U|\ge k-o(k)$. They are nearly complete since $|H|=2k+o(k)$, giving $|U|\le k+o(k)$ by Lemma 3. Alter $U$ by $o(k)$ vertices to obtain a $k$-set $Q$. It misses $o(k^2)$ incidences in $H$ and to the new vertices. Its initial deficit was at most $k^2$, so $a\le3$ also in this case. Applying Lemma 3 to $G$ now completes the induction. ∎

## 4. The unbounded-order case

*Proof of Theorem 1.*
If the theorem fails, take counterexamples for $C$ tending to $3$ from below. Necessarily $k\to\infty$ along a subsequence: a graph of minimum degree at least $3k-1$ is not thin, by Krone's theorem or by using $m_{3-1/k}$ in the proof of Lemma 2. In that proof the base case and the one-small-child case are unchanged; for two small children the bound on the separator still holds because each degree is at most $n-1$.

Put $q=C-1/k$, so $q=3-o(1)$ and each counterexample has $M_q=0$. Its order divided by $k$ tends to infinity, since for every graph $J$

$$
 0\le M_3(J)-M_q(J)\le (3-q)k|J|               \tag{3}
$$

and Lemma 2 applies. Write $\varepsilon=3-q$ and $\rho=\sqrt{\varepsilon}$. For each such $k,q$ choose a thin graph $G$ of least order among those satisfying

$$
 |G|\ge4k,\qquad M_q(G)\le(2+\rho)k^2.
$$

The original counterexample assures existence. Again $|G|/k\to\infty$, this time by (3) and Proposition 5.

*A bounded chain.* Starting at $G$ take separations, always passing to the larger child $A$, until at least $90k$ vertices have been removed. We show that each discarded part $X$ has size $t<3k$. After discarding a total of $z<90k$ vertices the current graph $J$ satisfies

$$
 M_q(J)\le(2+\rho)k^2+2\varepsilon kz.         \tag{4}
$$

This holds initially. The larger child has order at least $4k$, as $|G|/k\to\infty$. If the smaller child also had order at least $4k$, minimality and (2) would give $M_q(J)>(2+2\rho)k^2$, contradicting (4) since $180\varepsilon<\rho$ for large $k$. Therefore $|B|<4k$. For $t\le k$, (1) and $m_q(J,X)\ge(1-\varepsilon)kt$ give $M_q(A)\le M_q(J)+\varepsilon kt$. For $t>k$, use Lemma 2, (2) and (3) to get $M_q(A)\le M_q(J)+\varepsilon k(t+k)$. These inequalities propagate (4).

Reverse the steps. We now have a chain from a graph $G_0$ to $G$, adding between $90k$ and $93k$ vertices. Denote its steps by $i$, their added sets by $X_i$, and write $t_i,S_i,B_i,R_i$ for the corresponding parameters, using $q$ for the deficit. Set $\Delta_i$ equal to the change of $M_q$ in step $i$. The estimates above give $\Delta_i\ge-2\varepsilon kt_i$. Minimality gives $M_q(G_0)>(2+\rho)k^2$, so

$$
 \sum_i|\Delta_i|=o(k^2),\qquad
 M_q(G_0)=(2+o(1))k^2.                         \tag{5}
$$

Indeed the negative parts sum to at most $186\varepsilon k^2$ and dominate the positive parts.

*The large steps.* There are at most $186$ steps with $t_i\ge k/2$. Pass to a subsequence on which their number is fixed and their ratios $t_i/k$ converge in chronological order. Call those with limit at least one the large steps. Relabel just these steps by $j=1,\ldots,m$, with limits $u_j\ge1$. All other steps have $t_i\le(1-\gamma)k$ for some fixed $\gamma>0$.

We claim that the sum of losses on the entire chain is $o(k^2)$, and each large step has $R_j=k^2+o(k^2)$. For the steps with $t_i\le k$ the loss is at most $\Delta_i+\varepsilon kt_i$ by (1), so their total loss is $o(k^2)$. For a large step with $u_j=1$, every vertex of $X_j$ initially contributes $k-o(k)$, hence $R_j=k^2+o(k^2)$ by (1) and (5), and $e(S_j,X_j)\le k^2+o(k^2)$.

Suppose $u_j>1$. By (2), $M_q(B_j)\le2k^2+\Delta_j$; Lemma 2 and (3) imply $M_3(B_j)=2k^2+o(k^2)$. Proposition 5 applies to $B_j$ of limiting order ratio $1+u_j>2$. Also, rearranging (1),

$$
 m_q(B_j,S_j)+R_j=M_q(B_j)-\Delta_j=2k^2+o(k^2).
$$

Each term is at most $k^2$, so both are $k^2+o(k^2)$. The set $S_j$ thus contains only $o(k)$ vertices of the clique supplied by Proposition 5, since the typical clique vertex has degree $(1+u_j+o(1))k$ in $B_j$. Consequently $e(S_j,X_j)=k^2+o(k^2)$, proving the claim.

*Which vertices can contribute later?* Apply Lemma 4. All vertices of nonlarge steps have initial degree at most $(2-\gamma)k$, and contribute only $o(k^2)$ of later decrease in total. In each large step select a set $D_j\subseteq X_j$ as follows:

- If $u_j=1$, take the vertices of initial degree greater than $(2-\eta)k$. Each misses $o(k)$ neighbors within $S_j\cup X_j$, since this set has order $2k+o(k)$.
- If $u_j>1$, take the part in $X_j$ of the clique given by Proposition 5. Then $|D_j|=k+o(k)$, and all but $o(k)$ other new vertices have initial degree $(1+o(1))k$.

Here initial degrees on $X_j$ are exactly degrees in $B_j$, because no old vertex outside $S_j$ can be adjacent to $X_j$. In either case $D_j$ misses only $o(k^2)$ incident edges within $B_j$. Vertices of $X_j\setminus D_j$ contribute $k$ each at birth apart from $o(k)$ exceptions. Their aggregate later decrease is $o(k^2)$ by Lemma 4, counting the exceptions trivially at $k$ each.

Pass to limits $a_j=\lim |D_j|/k$, so $0\le a_j\le1$. Let $b_j$ be the limiting decrease during step $j$ on the vertices of $G_0$, divided by $k^2$. This includes only the decrease due to that step. By (5), $\sum_j b_j\le2$, since the deficit of each vertex only decreases after its birth. The final deficit $M_q(G)$ includes the contributions from all added vertices other than the $D_j$. Their initial deficit survives up to $o(k^2)$, giving

$$
 90-\sum_{j=1}^m a_j\le2,\qquad
 \sum_{j=1}^m(1-a_j)\le \sum_{j=1}^m(u_j-a_j)\le2.  \tag{6}
$$

*Interaction between large steps.* For $i<j$, the set

$$
 (D_i\cap S_j)\ \cup\ D_j
$$

is nearly complete. Indeed the first part retains its old edges and the second misses $o(k^2)$ incidences within $B_j$, including those to the first part. By Lemma 3,

$$
 |D_i\cap S_j|\le (1-a_j)k+o(k).
$$

Only vertices in $S_j$ can contribute to $R_j$, each by at most $k$. Apart from $G_0$ and the earlier $D_i$, the total decrease is negligible. Since $R_j/k^2\to1$, we obtain

$$
 1\le b_j+(j-1)(1-a_j) \qquad (1\le j\le m).
$$

Dividing by $j$ and summing gives

$$
 \sum_{j=1}^m\frac1j\le \sum_{j=1}^m b_j +\sum_{j=1}^m(1-a_j)\le4.
$$

But (6) gives $m\ge88$, and the harmonic sum is at least $\log(m+1)>4$. The contradiction proves the theorem. ∎

## AI Usage

OpenAI Dot developed the proof and drafted this note. Alexey Kravatskiy directs the OpenSmallProblems project and curates its results.

## References

[1] M. Krone, [Sufficient minimum degree conditions for the existence of highly connected or edge-connected subgraphs](https://arxiv.org/abs/2508.07997), arXiv:2508.07997, [v1 (2025), p. 4](https://arxiv.org/pdf/2508.07997v1#page=4), [v2 (2026), p. 4](https://arxiv.org/pdf/2508.07997v2#page=4), [v5 (2026), Theorems 1–2 and Conjecture, p. 6](https://arxiv.org/pdf/2508.07997v5#page=6).

[2] W. Mader, Connectivity and edge-connectivity in finite graphs, in B. Bollobás (ed.), *Surveys in Combinatorics*, Cambridge University Press, 1979, pp. 66–95.

