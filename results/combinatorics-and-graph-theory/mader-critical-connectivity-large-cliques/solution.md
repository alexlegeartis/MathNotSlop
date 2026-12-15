# High Criticality for Vertex Connectivity Forces Large Cliques

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

For each $t$ there is an integer $L_t=\exp(O(t\log t))$ such that every $L_t$-critically $k$-connected graph contains a clique of order $t$, independently of $k$. This answers Mader's question about four-cliques and extends it to all clique sizes. The proof works inside arbitrary vertex sets but keeps the minimum cuts of the original graph. We first force a fragment to be small relative to its boundary inside the prescribed set. Groups of intersecting small fragments have smaller clique number, so induction lets us replace each group by one boundary. A sampling argument on disjoint representatives then produces the clique.

## 1. The result

All graphs are finite, simple and undirected. Write $\kappa(G)$ for vertex connectivity, with $\kappa(K_n)=n-1$. A graph is $\ell$-critically $k$-connected if $1\le\ell\le k$ and $\kappa(G-X)=k-|X|$ for every $X\subseteq V(G)$ of size at most $\ell$. For a noncomplete graph of connectivity $k$, this is equivalent to requiring every such $X$ to lie in a vertex cut of size $k$. Indeed a cut after deletion extends by $X$, and deleting $X$ can lower connectivity by at most $|X|$. No connectedness condition is imposed on $X$.

Mader [1] asked whether an absolute value of $\ell$ forces a $K_4$; see Kriesell [2, Conjecture 3.8]. We prove the following stronger statement.

**Theorem 1.** For every integer $t\ge2$ there is an $L_t=\exp(O(t\log t))$ such that in every noncomplete $K_t$-free graph some set of at most $L_t$ vertices lies in no minimum vertex cut. Consequently every $L_t$-critically $k$-connected graph contains a $K_t$.

Equivalently, criticality $\ell$ forces clique number $\Omega(\log\ell/\log\log\ell)$ as $\ell$ tends to infinity. For $t=4$, a [separate argument](https://opensmallproblems.github.io/notes/mader-k4-critical-connectivity/) gives the much smaller threshold $\ell=20$. We do not claim an optimal threshold or the conjecture that no noncomplete graph has every clique contained in a minimum cut [2, Conjecture 5.4]. Our argument uses only elementary properties of minimum cuts.

## 2. Restricting the vertices, not the cuts

Fix a noncomplete graph $G$ of order $n$ and connectivity $k$. Let $N(A)$ denote the external neighborhood of a vertex set $A$, put $C_A=A\cup N(A)$ and write $A^*=V(G)\setminus C_A$. A fragment is a nonempty $F$ with $F^*\ne\varnothing$ and $|N(F)|=k$. Equivalently, it is a nonempty union of some but not all components left by a minimum cut. Every vertex of that cut must have a neighbor on each side by minimality. In particular $N(F^*)=N(F)$ and $(F^*)^*=F$.

Use the family $\mathcal F$ of all fragments with $|F|\le(n-k)/2$. Every minimum cut is $N(F)$ for some $F\in\mathcal F$, by taking the smaller side. For any vertex set $U$ define

$$
 B_U(A)=N(A)\cap U,\qquad b_U(A)=|B_U(A)|,\qquad C_U(A)=C_A\cap U
 \qquad(A\subseteq U).
$$

For $X\subseteq U$, let $\mathcal F_U(X)$ consist of the $F\in\mathcal F$ with $F\subseteq U$ and $X\subseteq B_U(F)$. These are still fragments of $G$, not necessarily of $G[U]$. We will bound the size of a set $X$ making $\mathcal F_U(X)$ empty by induction on the clique number of $G[U]$.

The function $b_U$ is submodular: it counts the union of the closed neighborhoods in $G[U]$, minus the size of the set itself. Moreover, for any $F\in\mathcal F$ contained in $U$,

$$
 \varnothing\ne A\subseteq F\quad\Longrightarrow\quad b_U(A)\ge b_U(F).\tag{1}
$$

Indeed $|N(A)|\ge k$ since $F^*$ is outside $C_A$, and $N(A)\setminus U\subseteq N(F)\setminus U$. In particular each vertex of $F$ has degree at least $b_U(F)$ in $G[U]$. If we add $F$ to any subset of $U$ meeting $F$, submodularity and (1) show that its boundary size cannot increase.

We need two intersection rules. For any two fragments $E,F$ meeting each other and with $E^*\cap F^*\ne\varnothing$, both $E\cap F$ and $E\cup F$ are fragments. Indeed their boundary sizes are each at least $k$ and sum to at most $2k$. Equality also gives $C_{E\cap F}=C_E\cap C_F$, since $C_{E\cup F}=C_E\cup C_F$ and $C_{E\cap F}\subseteq C_E\cap C_F$. For intersecting members of $\mathcal F$ the exterior condition is automatic:

$$
 |C_E\cup C_F|\le 2k+|E|+|F|-(k+1)<n
$$

by the closed neighborhood of a common vertex. Thus intersecting members of $\mathcal F_U(X)$ have their intersection in $\mathcal F_U(X)$.

If $E,F\in\mathcal F_U(X)$ and both $E\cap F^*$ and $F\cap E^*$ are nonempty, apply the first rule to $E,F^*$ and to $F,E^*$. Both intersections belong to $\mathcal F_U(X)$: their sizes are bounded by $|E|,|F|$ respectively. Since $N(F^*)=N(F)$ and similarly for $E$, the closed-neighborhood equality keeps $X$ in both boundaries. These rules include the case of identical boundaries.

Consequently the inclusion-minimal members of $\mathcal F_U(X)$ are pairwise disjoint. If $E$ is such a member and $F\in\mathcal F_U(X)$, then

$$
 E\cap B_U(F)\ne\varnothing
 \quad\Longrightarrow\quad E\subseteq B_U(F)\ \text{or}\ F\subseteq B_U(E).\tag{2}
$$

Indeed $E\cap F$ must be empty by the first rule and minimality. The second rule precludes both sets $E\cap F^*,F\cap E^*$ being nonempty, since the first would be a proper subfragment of $E$.

## 3. Forcing a small fragment

For this section fix $U$, write $B=B_U$, $b=b_U$ and fix an integer $c\ge1$. Call a fragment in $\mathcal F$ contained in $U$ *thin* if $b(F)>c|F|$.

**Lemma 2.** Put $q=(c+1)(2c^4+3)$. If every set of at most $m+q$ vertices of $U$ is covered by the boundary of a member of $\mathcal F$ contained in $U$, then every set of at most $m$ vertices of $U$ is covered by the boundary of a thin one.

*Proof.* Fix $X\subseteq U$ of size at most $m$. Consider the inclusion-minimal members of $\mathcal F_U(X)$ that are not thin. Take the largest $c+1$ of these, or all if there are fewer. We add temporary tests to $X$ to rule out every $F\in\mathcal F_U(X)$ containing any of the nonthin minimal members, selected or not.

For each selected $E$, add one vertex of $E$. We also rule out $F\subseteq B(E)$ containing a nonthin minimal member $A$. Such $A$ lie in $B(E)$ and are disjoint, so $\sum_A |A|\le c|E|$. For each with $|A|\ge |E|/(2c^3)$, add one vertex of $A$. This uses at most $2c^4$ vertices.

For each smaller $A$, let $W_A$ be the union of all members of $\mathcal F_U(X)$ that contain $A$ and lie in $B(E)$. Starting with $A$, every addition meets the union so far. Hence $b(W_A)\le b(A)\le c|A|$ by (1). Since $W_A$ misses $E$, any vertex of $E$ in the boundary of one of these members lies in $B(W_A)$. Two independent uniform choices from $E$ both fall in some such $B(W_A)$ with probability at most

$$
 \sum_A \left(\frac{c|A|}{|E|}\right)^2\le\frac12.
$$

Thus two further vertices of $E$, possibly equal, suffice to rule out all these possibilities.

At most $q$ tests were added. By hypothesis there is an $F$ whose boundary covers all of them and $X$. Suppose $F$ contains a nonthin minimal member $A$ of $\mathcal F_U(X)$. It cannot be selected, so there are $c+1$ selected members $E$, each at least as large as $A$. For each, (2) and the tests force $E\subseteq B(F)$. Then $b(F)\ge(c+1)|A|$, contradicting $b(F)\le b(A)\le c|A|$ from (1). A minimal member of $\mathcal F_U(X)$ inside $F$ is therefore thin and covers the original $X$ by its boundary. ∎

## 4. Sampling from disjoint sets

**Lemma 3.** Let $t\ge3$ and $r=1024t^3$. In a graph on $U$, let $S_1,\ldots,S_p$ be pairwise disjoint nonempty sets. For each $i$ let $D_i\subseteq U\setminus S_i$ satisfy

$$
 |D_i\setminus N(\{u\})|\le 2t|S_i| \qquad(u\in S_i).\tag{3}
$$

If every set of at most $tr$ vertices of $U$ is contained in some $D_i$, the graph contains a $K_t$.

*Proof.* We construct $t$ successive lists of $r$ vertices each, allowing repetitions. Put $\eta=1/(2t)$ and $\delta=1/(64t^2)$. After each list retain the indices $i$ for which $D_i$ contains every entry chosen so far. There is always at least one by the covering hypothesis.

For each list we require that, for every index still retained after that list, at most an $\eta$ fraction of the vertices of $S_i$ miss more than $\eta r$ entries of this list. Here a vertex misses an entry if it is not adjacent to it. When about to choose a new list, let $G_i$ consist of the vertices of each currently retained $S_i$ missing at most $\eta r$ entries in each earlier list. By the requirement so far,

$$
 |G_i|\ge(1-(t-1)\eta)|S_i|\ge |S_i|/2.
$$

Take $r$ independent uniform samples from the disjoint union of the current $G_i$. Write $A=\sum_i|G_i|$ and $\lambda_i=|G_i|/A$. For $\lambda_i\ge\delta$ the probability that $i$ survives is at most $(1-\lambda_i)^r$, since $D_i$ misses $G_i$. The sum of these probabilities is at most

$$
 \delta^{-1}e^{-r\delta}=64t^2e^{-16t}<1/2 .
$$

For $\lambda_i<\delta$, fix $u\in S_i$. The probability of one sample belonging to $D_i$ but not adjacent to $u$ is at most $2t|S_i|/A\le4t\lambda_i$ by (3). If $i$ survives and $u$ misses more than $\eta r$ entries, at least $a=\eta r=512t^2$ samples have this property. The probability is at most

$$
 \binom ra(4t\lambda_i)^a\le(24t^2\lambda_i)^a,
$$

using $\binom ra\le(er/a)^a$ and $e<3$. By averaging over $u$ and applying Markov's inequality, the probability that $i$ survives and violates the requirement is at most $\eta^{-1}(24t^2\lambda_i)^a$. Summing over these indices gives at most

$$
 48t^3(24t^2\delta)^{a-1}\sum_i\lambda_i
 =48t^3(3/8)^{a-1}<1/2,
$$

where in this display the sum runs over all currently retained indices. A suitable list therefore exists at each step.

Now choose one entry from each list in reverse order. Each later choice misses at most $\eta r$ entries of any earlier list, by the definition of the $G_i$ from which it was sampled. As $(t-1)\eta<1$, we can always choose an entry adjacent to all later choices. The graph is simple, so the chosen vertices are distinct. ∎

## 5. Induction on the clique number

Set $L_2=1$. For $t\ge3$ define

$$
 c=40t,\qquad q=(c+1)(2c^4+3),\qquad r=1024t^3,\qquad
 L_t=q+tr(1+L_{t-1}).\tag{4}
$$

In particular $L_t=\exp(O(t\log t))$, since $L_t/L_{t-1}=O(t^5)$.

**Proposition 4.** If $G[U]$ is $K_t$-free, some $X\subseteq U$ of size at most $L_t$ satisfies $\mathcal F_U(X)=\varnothing$.

*Proof.* For $U=\varnothing$ take $X=\varnothing$. For $t=2$ and $U\ne\varnothing$, no nonempty subset of an independent set has any external neighbor in it, so one test suffices. Let $t\ge3$ and suppose the conclusion is false. Write $B,b$ for $B_U,b_U$. By Lemma 2 every set of at most $tr(1+L_{t-1})$ vertices in $U$ lies in $B(F)$ for a thin fragment $F$, with $c$ as in (4).

*Local sets of tests.* If thin fragments $P,Q$ meet, the closed neighborhood in $U$ of any common vertex has size at least $\max(b(P),b(Q))+1$ by (1). Thus

$$
 |C_U(P)\setminus C_U(Q)|\le |P|-1,\qquad b(Q)\le(1+1/c)b(P).\tag{5}
$$

For each $v$ lying in a thin fragment fix one such fragment $A_v$. Let $V_v$ be the union of those thin fragments reachable from $A_v$ in at most three steps, each step going to an intersecting thin fragment. This includes $A_v$ itself.

We claim that $G[V_v]$ has no $K_{t-1}$. Indeed if $z\in V_v$, choose a chain $P_0=A_v,\ldots,P_j$ with $j\le3$ and $z\in P_j$. Within $C_U(P_j)$ the vertex $z$ misses at most $|P_j|$ vertices by (1), counting itself. By (5), the number of vertices it misses in $C_U(A_v)$ is at most

$$
 \sum_{a=0}^j |P_a|\le \frac{4(1+1/c)^3}{c}\,b(A_v)<\frac{b(A_v)}{t-1}.
$$

Any $t-1$ vertices of $V_v$ therefore have a common neighbor in $U$, proving the claim. By induction there is a set $M(v)\subseteq V_v$ of at most $L_{t-1}$ vertices contained in no $N(F)$ with $F\in\mathcal F$ and $F\subseteq V_v$. For vertices $v$ in no thin fragment set $M(v)=\varnothing$.

*Disjoint representatives.* Process all thin fragments in nonincreasing order of size. Choose each fragment disjoint from those already chosen as a new representative $S_i$ and assign it to itself. Assign each other fragment to a representative it meets. Let $U_i$ be the union of the fragments assigned to $S_i$ and set $D_i=B(U_i)$. Writing $a_i=|S_i|$, we have $b(U_i)\le b(S_i)$ by successive additions using (1). Every $z\in U_i$ lies in a thin fragment $F$ meeting $S_i$ with $|F|\le a_i$. By (1) and (5), $z$ misses at most $2a_i$ vertices in $C_U(S_i)$. In particular

$$
 |U_i\cap C_U(S_i)|\le 2(t-1)a_i .
$$

Otherwise we could choose a $K_t$ there greedily, losing at most $2a_i$ candidates per choice, including the chosen vertex. Each $u\in S_i$ has at least $b(S_i)$ neighbors in $U$, of which at most $2(t-1)a_i$ belong to $U_i$. The rest belong to $D_i$, so (3) holds.

*Covering by the new boundaries.* Take any $P\subseteq U$ of size at most $tr$. The set

$$
 P\cup\bigcup_{v\in P}M(v)
$$

has size at most $tr(1+L_{t-1})$ and therefore lies in $B(F)$ for some thin $F$. Let $S_i$ be its assigned representative. If $v\in P\cap U_i$, some assigned $F'$ contains $v$. Consecutive members of $A_v,F',S_i,F$ intersect. Hence $F\subseteq V_v$, contrary to $M(v)\subseteq N(F)$. Thus $P$ misses $U_i$, and every vertex of $P$ has a neighbor in $F\subseteq U_i$. We have proved $P\subseteq D_i$. Lemma 3 now gives a $K_t$ in $G[U]$, a contradiction. ∎

Applying Proposition 4 with $U=V(G)$ proves Theorem 1, since each minimum cut is the boundary of a member of $\mathcal F$. The complete graph case of the criticality statement is immediate from $k\ge L_t\ge t-1$.

## AI Usage

OpenAI Dot developed the proof and drafted this note. Alexey Kravatskiy directs the OpenSmallProblems project and curates its results.

## References

[1] W. Mader, [On $k$-critically $n$-connected graphs](https://www.gbv.de/dms/ilmenau/toc/024155241.PDF#page=3), in *Progress in Graph Theory* (Waterloo, 1982), Academic Press, 1984, pp. 389–398. The question is cited in [2, Conjecture 3.8, reference 55].

[2] M. Kriesell, [Minimal connectivity](https://arxiv.org/abs/1101.2357), arXiv:1101.2357 (2011), pp. 5, 7–8, 13; [Conjecture 3.8](https://arxiv.org/pdf/1101.2357#page=8) and [Conjecture 5.4](https://arxiv.org/pdf/1101.2357#page=13).
