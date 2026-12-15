# The Sharp Average Degree Threshold for a Contractible Edge

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

Kriesell asked whether average degree of order $k^2$ forces an edge whose contraction preserves $k$-connectivity. We give an affirmative answer. For every $k\ge144$ we determine the exact supremum of the average degree of a finite $k$-connected graph with no such edge. It equals $k^2-2k^{3/2}+11k/4+O(\sqrt{k})$. The upper bound counts pairs of vertices in minimum separators and subtracts the repetitions forced by vertices of degree $k$. In the construction, copies of a small graph indexed by affine functions realize precisely the required repetitions.

## 1. The threshold

All graphs are finite and simple. A $k$-connected graph has more than $k$ vertices and remains connected after the deletion of any fewer than $k$ vertices. An edge is *$k$-contractible* if contracting it gives a $k$-connected graph. Write $f(k)$ for the supremum of the average degree $2|E(G)|/|V(G)|$ over $k$-connected graphs without a $k$-contractible edge.

Kriesell [1, 2] gave examples of average degree of order $k^2$ and proved $f(k)=O(k^2\log k)$. He conjectured that the logarithmic factor could be removed [2, Conjecture 2]; see also [3, Conjecture 4.5]. We first prove a short quadratic bound. To obtain the sharp threshold we then distinguish the one-vertex components of minimum cuts and account for repeated pairs on their boundaries.

For integers $1\le t\le k$, put $d=k-t$ and write $d=tq+r$ with $0\le r<t$. Define

$$
 P(d,t)=(t-r)\binom{q}{2}+r\binom{q+1}{2},\qquad
 D_k(t)=d(d-1)+2d+t-P(d,t),\qquad M(k)=\max_{1\le t\le k}D_k(t).
$$

Thus $P(d,t)$ is the least number of pairs in common classes when $d$ elements are divided into $t$ classes, allowing empty classes. Indeed, moving an element from a larger class to a smaller one decreases the number of pairs whenever their sizes differ by at least two.

**Theorem 1.** For all positive integers $k$, $f(k)\le k^2+3k$. For every $k\ge144$,

$$
 f(k)=M(k)=k^2-2k^{3/2}+\tfrac{11}{4}k+O(\sqrt{k}).
$$

In this range every graph in the definition of $f(k)$ has average degree strictly less than $M(k)$, and there are graphs with average degree arbitrarily close to $M(k)$.

## 2. Inseparable sets and their fragments

Fix a $k$-connected graph $G$ on $n>k+1$ vertices with no $k$-contractible edge. The case $n=k+1$ gives only the complete graph of average degree $k$. Each edge $xy$ lies in a $k$-cut, by which we mean that both endpoints belong to a separating set of $k$ vertices. Indeed, a separating set of size at most $k-1$ after contracting $xy$ must contain the contracted vertex. Replacing it by $x,y$ gives a separating set of size exactly $k$ in $G$.

Call a set *inseparable* if no two of its vertices can be separated in $G$ by deleting at most $k$ other vertices. List the inclusion-maximal inseparable sets of size greater than $2k$ as $B_1,\ldots,B_m$. These are the $(k+1)$-blocks of size greater than $2k$ in the terminology of Carmesin et al. [4]. They need not be disjoint. Put $U=\bigcup_i B_i$.

For $F\subseteq V(G)$ let $N(F)$ be its external neighborhood and $F^*=V(G)\setminus(F\cup N(F))$. A *fragment* is a nonempty set $F$ with $|N(F)|=k$ and $F^*\ne\varnothing$. Then $F^*$ is also a fragment, since $N(F^*)\subseteq N(F)$ and $G$ is $k$-connected. For each $i$ let $\mathcal F_i$ consist of the inclusion-maximal fragments disjoint from $B_i$.

**Lemma 2.** The members of $\mathcal F_i$ partition $V(G)\setminus B_i$. Every edge with both endpoints in $B_i$ has both endpoints in $N(F)$ for some $F\in\mathcal F_i$.

*Proof.* For $x\notin B_i$, maximality gives a $k$-cut separating $x$ from some vertex of $B_i$. All surviving vertices of $B_i$ lie in one component. The component containing $x$ is a fragment disjoint from $B_i$, so $x$ is covered.

Suppose two fragments $F,J$ disjoint from $B_i$ intersect. The external neighborhood size is submodular:

$$
 |N(F\cap J)|+|N(F\cup J)|\le |N(F)|+|N(J)|.
$$

Indeed, the closed neighborhood is a union of fixed sets indexed by the vertices, and subtracting the set size preserves submodularity. Since $|B_i|>2k$, some vertex of $B_i$ misses both neighborhoods. Thus both terms on the left are at least $k$ by connectivity, and the union is a fragment. This proves disjointness of distinct maximal fragments.

For an edge inside $B_i$ take a $k$-cut containing its endpoints. A component away from the surviving vertices of $B_i$ has that entire cut as its neighborhood. Enlarge the component to a member of $\mathcal F_i$. Neither endpoint can be absorbed, so both remain in the neighborhood. ∎

Call $F\in\mathcal F_i$ *empty* if $F\cap U=\varnothing$, and *occupied* otherwise. Let $\mathcal E$ be the family of distinct empty fragments, counting identical sets only once. Distinct members of $\mathcal E$ are disjoint even for different indices: if two intersect, their union is a fragment disjoint from both corresponding blocks, so maximality forces equality. For occupied fragments we count occurrences $(i,F)$, writing $\mathcal O$ for this collection.

**Lemma 3.** (Partitions of an index set) Let $I$ be a set of $m\ge1$ indices. For each $i\in I$ take a partition $\pi_i$ of $I\setminus\lbrace i\rbrace$, with the empty set having zero classes. Suppose that whenever $j,l$ are in different classes at $i$, the indices $i,l$ are in the same class at $j$. Then

$$
 \sum_{i\in I}|\pi_i|\le 2m-2.
$$

If $m\ge2$, some index has just one class.

*Proof.* Assume $m\ge2$. Choose a smallest class $Q$ among all the partitions, say at $i$, and take $j\in Q$. At $j$ the class containing $i$ contains every index outside $Q$. Any other class would be contained in $Q\setminus\lbrace j\rbrace$, contradicting minimality. Hence $j$ has just one class.

At most one other partition can have $\lbrace j\rbrace$ as a class: if both $i'$ and $l'$ did, separation of $j,l'$ at $i'$ would force $i',j$ together at $l'$. Remove $j$ and restrict the remaining partitions, dropping empty classes. The hypothesis persists and at most two classes have disappeared. Induction from $m=1$ proves the bound. ∎

**Lemma 4.** If $m\ge1$, then $|\mathcal O|\le 2m-2$ and $|U|\ge (k+1)m+k$.

*Proof.* For $j\ne i$ the block $B_j$ meets a member $F$ of $\mathcal F_i$ by maximality of $B_i$. Inseparability gives $B_j\subseteq F\cup N(F)$, so more than $k$ vertices of $B_j$ are in $F$ and at most $k$ are outside. It cannot meet a second member: that would likewise contain more than $k$ of its vertices. Group the other indices at $i$ by the unique fragment they meet.

If $j,l$ are separated at $i$, take $F$ to be the fragment meeting $B_j$. Its opposite $F^*$ is disjoint from $B_j$ and meets both $B_i$ and $B_l$, since both miss $F$ and have more than $k$ vertices. A member of $\mathcal F_j$ containing $F^*$ therefore witnesses the hypothesis of Lemma 3. The classes count exactly the occupied occurrences.

To bound $|U|$, remove an index $i$ with just one class. Every other block lies in $F\cup N(F)$ for the same $F\in\mathcal F_i$, whereas $B_i$ misses $F$. Hence at least $|B_i|-k\ge k+1$ vertices of $B_i$ occur in no other remaining block. Repeat using the restricted partitions, until one block of size at least $2k+1$ remains. ∎

## 3. A quadratic bound

**Lemma 5.** (Density lemma) In any subgraph $J$ of $G$ with no edge internal to a block $B_i$, one has $2|E(J)|\le 4k|V(J)|$.

*Proof.* We include the density argument of Mader type [5] to keep track of the order of the highly connected subgraph. If the bound fails, choose a subgraph $Q$ of $J$ of least order $v\ge2k$ satisfying $|E(Q)|>2k(v-k)$. Such a graph exists by taking $J$ initially. We have $v>2k$ since $\binom{2k}{2}<2k^2$. Deleting a vertex shows $\delta(Q)>2k$. If a set of $s\le k$ vertices separates $Q$, take the two induced sides including the separator, of orders $v_1,v_2$. Both have order at least $2k+2$ by the degree bound on vertices off the separator. By minimality,

$$
 |E(Q)|\le 2k(v_1-k)+2k(v_2-k)=2k(v+s-2k)\le 2k(v-k),
$$

a contradiction. Thus $Q$ is $(k+1)$-connected. Its vertices are inseparable in $G$ and lie in one $B_i$, contrary to the choice of $J$. ∎

By Lemma 2 every edge inside a block is covered by a neighborhood of an empty or occupied fragment. There are at most $n-|U|$ empty fragments and at most $|U|$ occupied occurrences by Lemma 4, including the case $m=0$ when there are none. Each contributes at most $\binom{k}{2}$ pairs. The remaining edges satisfy Lemma 5. Thus

$$
 2|E(G)|\le \bigl(k(k-1)+4k\bigr)n,
$$

proving the first part of Theorem 1.

## 4. The exact upper bound

For a fragment $F$ use the set of all unordered pairs of distinct vertices of $N(F)\cap U$, whether adjacent or not. By Lemma 2 the union of these pair sets covers all edges internal to the blocks.

Call $x$ *good* if $\lbrace x\rbrace\in\mathcal E$ and $x$ lies in no neighborhood of an occupied fragment. Write $S$ for the good vertices and $X=V(G)\setminus S$, so $U\subseteq X$. A singleton in $\mathcal E$ whose vertex is not good is called bad.

**Lemma 6.** For each $x\in S$, put $d_x=|N(\lbrace x\rbrace)\cap U|$ and $t_x=k-d_x$. Then $t_x\ge1$ and at least $P(d_x,t_x)$ pairs in the pair set of $\lbrace x\rbrace$ occur in at least one other empty fragment's pair set.

*Proof.* Fix $i$ for which $\lbrace x\rbrace$ is maximal in $\mathcal F_i$. Every neighbor of $x$ in $U$ belongs to $B_i$: otherwise it lies in another member of $\mathcal F_i$, necessarily occupied, with $x$ in its neighborhood. In fact every neighbor of $x$ outside $B_i$ lies in an empty fragment other than $\lbrace x\rbrace$ by the same argument.

For $u\in B_i$ adjacent to $x$, take a $k$-cut through $x,u$ and choose a component away from the surviving $B_i$. Enlarge this component to $F\in\mathcal F_i$. It cannot contain $x$, for then it would equal $\lbrace x\rbrace$ by Lemma 2, whereas the original component did not contain $x$. Nor can it contain $u$. Hence $x,u\in N(F)$, and $F$ is empty since $x$ is good.

Assign $u$ to one such $F$. Each receiving fragment contains a neighbor of $x$ outside $U$, and they are disjoint. Thus at most $t_x$ fragments receive assignments. This also proves $t_x\ge1$ if $d_x>0$, and otherwise $t_x=k$. Any two vertices assigned to the same fragment are repeated as claimed. ∎

Let $b$ be the number of bad singletons and let $w$ be the number of vertices in nonsingleton members of $\mathcal E$. We have

$$
 b\le k|\mathcal O|\le 2|U|,\qquad b+w+|U|\le |X|.
$$

Let $e_0$ count all edges internal to at least one block, with no repetitions. Then

$$
 2e_0\le
 \sum_{x\in S}\bigl(d_x(d_x-1)-P(d_x,t_x)\bigr)
 +k^2\bigl(b+w/2+|\mathcal O|\bigr).
$$

Indeed, for a pair occurring with multiplicity $a\ge2$ the overcount in the doubled sum is $2(a-1)\ge a$. We can therefore subtract one for each repeated occurrence contributed by a good singleton, as in Lemma 6. Each other fragment contributes fewer than $k^2$ in the doubled sum, and there are at most $w/2$ nonsingleton empty fragments.

The edges joining $S$ to $U$ and those inside $S$ contribute at most $\sum_{x\in S}(2d_x+t_x)$ to the doubled edge count. By the first paragraph of the proof of Lemma 6, edges from $S$ to $X\setminus U$ end in empty fragments. For each such endpoint $y$, its fragment is unique, and all its neighbors in $S$ lie outside that fragment and hence among at most $k$ boundary vertices. These edges contribute at most $2k|X|$. All edges left to count are inside $X$ and not internal to any block, so Lemma 5 contributes at most $4k|X|$.

Since $b\le2|U|$ implies $b+w/2\le 2|X|/3$ and $k^2|\mathcal O|\le 2k|U|$, we obtain

$$
 2|E(G)|\le M(k)|S|+\bigl(\tfrac{2}{3} k^2+8k\bigr)|X|.
$$

For $k\ge144$, $M(k)>\tfrac{2}{3} k^2+8k$ by the estimate below. Also $X$ is nonempty: it contains $U$ if there is a block, and otherwise $S$ is empty. This proves the strict upper bound.

## 5. Locating the maximum

Set $s=\sqrt{k}/2$ and $\theta=r/t$. The identity $P(d,t)=d^2/(2t)-d/2+t\theta(1-\theta)/2$ gives

$$
 D_k(t)=k^2-2k^{3/2}+\tfrac{11}{4}k
 -\frac{2k}{t}(t-s)^2+(t^2-s^2)-t-\frac{t}{2}\theta(1-\theta).
$$

Assume $k\ge144$. For an integer $t$ nearest $s$, the last four terms together exceed $-3\sqrt{k}$. Indeed, $t\ge\sqrt{k}/3$ bounds the first loss by $3\sqrt{k}/2$, $t^2-s^2\ge-s$, and $t\le 2\sqrt{k}/3$ gives $t+t\theta(1-\theta)/2\le 3\sqrt{k}/4$. Consequently

$$
 M(k)> k^2-2k^{3/2}+5k/2\ge \tfrac{5}{6} k^2+5k/2>\tfrac{2}{3} k^2+8k.
$$

Since $D_k(t)\le (k-t)^2(1-1/(2t))+3k/2$, neither $t\le3$ nor $t\ge\sqrt{k}$ can maximize it. For $t<\sqrt{k}$,

$$
 -\frac{2k}{t}(t-s)^2+(t+s)(t-s)\le\frac{t(t+s)^2}{8k}=O(\sqrt{k})
$$

by completing the square. This proves the expansion.

## 6. Graphs approaching the threshold

Fix $k\ge144$ and a maximizing $t$, so $4\le t<\sqrt{k}$. Put $d=k-t=tq+r$ as before. Take a graph $L$ as follows:

- for odd $t$, take the complete graph on $t+1$ vertices;
- for even $t$, take the complete graph on $t+2$ vertices with a perfect matching removed.

In either case $L$ is $t$-regular, connected, and every edge lies in a triangle. Its edges split into $t$ perfect matchings. Indeed, for the complete graph on $2a$ vertices label one vertex $\infty$ and the others by residues modulo $2a-1$. For each residue $i$, pair $\infty$ with $i$ and pair $i-j$ with $i+j$ for $1\le j<a$. These matchings partition the edges; omit one matching in the even $t$ case.

For each edge $e$ of $L$ take a disjoint group of $h_e$ labels, where $h_e=q+1$ in $r$ of the matchings and $h_e=q$ in the others. For each vertex $i$ of $L$ let $T_i$ be the union of the groups on its incident edges. Each $T_i$ has size $d$; every label occurs in exactly two such sets. Let $F$ be the graph on the labels in which two different labels are adjacent precisely when some $T_i$ contains both. It is connected because $L$ is connected and $q\ge1$. Writing $a_0=|V(L)|$, we have

$$
 |V(F)|=a_0d/2,\qquad
 |E(F)|=a_0\binom{d}{2}-\sum_{e\in E(L)}\binom{h_e}{2}
 =\frac{a_0}{2}\bigl(d(d-1)-P(d,t)\bigr).
$$

Only pairs from a single group are counted twice, since $L$ is simple.

Take a prime $p>\max(k,|V(F)|)$ and identify the labels with distinct elements of the field $\mathbb F_p$. Replace each label $u$ by the independent column of vertices $(u,z)$ for $z\in\mathbb F_p$, joining adjacent columns by all possible edges. For each $(\alpha,\gamma)\in\mathbb F_p^2$ take a separate copy of $L$, and join its vertex $i$ to

$$
 (u,\alpha u+\gamma)\quad\text{for every }u\in T_i.
$$

These are the only additional edges. Every vertex in a copy of $L$ has degree $t+d=k$.

**Lemma 7.** The resulting graph is $k$-connected and has no $k$-contractible edge.

*Proof.* After deletion of fewer than $k$ vertices, every column is still nonempty. The surviving column vertices induce a connected graph since $F$ is connected with at least two labels. Every nonempty set of $c$ vertices within one copy of $L$ has at least $k$ external neighbors. For $c=1$ this is its degree. For $c=2$ it has at least $2d-\lceil d/t\rceil$ distinct column neighbors, since the two label sets share at most one group. For $c\ge3$, including the entire copy, it has at least $cd/2$ column neighbors because a label occurs just twice. Both bounds exceed $k$, since $t\ge4$ and $d\ge 11k/12$. Thus a surviving component off the columns cannot exist: it would be confined to one copy and its entire neighborhood would have been deleted.

Every edge has a common neighbor of its endpoints of degree $k$. For an edge inside a copy this follows from the triangle property of $L$. For an edge from vertex $i$ to a column vertex, the other end of the edge indexing that label's group is such a neighbor in the same copy. For an edge $(u,z)(v,z')$ between columns, take $i$ with $u,v\in T_i$. The two equations $\alpha u+\gamma=z$ and $\alpha v+\gamma=z'$ have a unique solution since $u\ne v$. The corresponding copy supplies the desired vertex $i$. On contracting any edge, the common neighbor drops to degree $k-1$. ∎

Finally, the graph has $p|V(F)|+p^2a_0$ vertices and $p^2(|E(F)|+a_0d+a_0t/2)$ edges. As $p$ tends to infinity through primes, its average degree tends to

$$
 \frac{2|E(F)|}{a_0}+2d+t=D_k(t)=M(k).
$$

This completes the proof of Theorem 1.

## AI Usage

OpenAI Dot developed the proof and drafted this note. Alexey Kravatskiy directs the OpenSmallProblems project and curates its results.

## References

[1] M. Kriesell, [A degree sum condition for the existence of a contractible edge in a $\kappa$-connected graph](https://doi.org/10.1006/jctb.2000.2024), *J. Combin. Theory Ser. B* 82 (2001), 81–101.

[2] M. Kriesell, [Average degree and contractibility](https://doi.org/10.1002/jgt.20131), *J. Graph Theory* 51 (2006), 205–224. First published online 11 November 2005.

[3] M. Kriesell, [Minimal connectivity](https://arxiv.org/pdf/1101.2357#page=11), arXiv:1101.2357 (2011), p. 11, Conjecture 4.5.

[4] J. Carmesin, R. Diestel, M. Hamann and F. Hundertmark, [$k$-blocks: a connectivity invariant for graphs](https://arxiv.org/abs/1305.4557), arXiv:1305.4557 (2013).

[5] W. Mader, Existenz $n$-fach zusammenhängender Teilgraphen in Graphen genügend großer Kantendichte, *Abh. Math. Sem. Univ. Hamburg* 37 (1972), 86–97.

