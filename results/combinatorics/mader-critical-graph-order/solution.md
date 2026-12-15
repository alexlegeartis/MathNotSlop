# The Order of Graphs of Criticality at Least Three

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

We prove Mader's conjectured $O(k^{3/2})$ bound on the order of a $3$-critically $k$-connected graph. More generally, for every $\ell\ge3$ the order is at most $1000k^{\ell/(\ell-1)}$ at criticality $\ell$. For fixed $\ell$ the upper bound improves to $(1+o(1))k^{\ell/(\ell-1)}$. The key point is that minimum cuts covering all small sets cannot have two large sides: a fixed matching from a separator into each side limits the vertices that can lie in another cut. A graph on words shows that the exponent is sharp.

## 1. Minimum cuts covering small sets

All graphs are finite, simple and undirected. Write $\kappa(G)$ for vertex connectivity. A graph $G$ is *$\ell$-critically $k$-connected* if

$$
 \kappa(G-X)=k-|X|\qquad (X\subseteq V(G),\ |X|\le\ell).
$$

For $n=|V(G)|>k+1$ this means precisely that $G$ is $k$-connected and every set of at most $\ell$ vertices lies in a separating set of size $k$, called a $k$-cut. Indeed, a minimum cut of $G-X$ extends by $X$ to such a cut, and conversely deleting $X$ reduces connectivity by at most $|X|$. We may therefore count ordered $\ell$-tuples with repetitions: every such tuple lies in some $k$-cut.

Mader [1] proved the bound $2k^2-k$ at criticality three and conjectured an order bound of $O(k^{3/2})$; see Kriesell [2, Conjecture 3.10], citing [1, Conjecture 4.3]. We use the definition for arbitrary sets $X$, not the variant requiring $X$ to induce a connected graph.

**Theorem 1.** For every $\ell\ge3$, an $\ell$-critically $k$-connected graph has order

$$
 n\le 1000k^{\ell/(\ell-1)}.
$$

For fixed $\ell\ge3$ and $k\to\infty$ it satisfies $n\le(1+o(1))k^{\ell/(\ell-1)}$.

We first record how two minimum cuts can meet. The ingredients here are standard in the study of minimum vertex cuts; compare the matching and crossing configurations of Pettie and Yin [3]. We give the details because we will use the same matching for many cuts.

A *separation* $(L,T,R)$ consists of two nonempty sides $L,R$ with no edges between them and a $k$-cut $T$, the three sets partitioning $V(G)$. Either side is called a *fragment*. For a vertex set $A$ let $N(A)$ be its external neighborhood and $A^*=V(G)\setminus(A\cup N(A))$. If $A$ is a fragment then $N(A)$ is its entire separator by $k$-connectivity, and $A^*$ is the opposite fragment.

We use two elementary facts. The function $|N(A)|$ is submodular, since the closed neighborhood is the union of the closed neighborhoods of the individual vertices and $|A|$ is modular. Thus if two fragments intersect and some vertex is outside both closed neighborhoods, their intersection and union are fragments: both neighborhood sizes are at least $k$ and their sum is at most $2k$.

Also, if two separations $(L,T,R)$ and $(P,Q,D)$ have opposite nonempty corners, say $L\cap P$ and $R\cap D$, then these corners are fragments, and

$$
 N(L\cap P)=(L\cap Q)\cup(T\cap Q)\cup(T\cap P).
$$

Indeed, the right side contains the neighborhood. The analogous candidate for the opposite corner is $(R\cap Q)\cup(T\cap Q)\cup(T\cap D)$. Their sizes sum to $2k$ and each neighborhood has size at least $k$. This proves both equalities, also after interchanging either pair of sides.

## 2. The crossing test

Fix a separation $(L,T,R)$ with $|L|,|R|>k$. There exist matchings $\phi:T\to L$ and $\psi:T\to R$ saturating $T$. For example, a set $W\subseteq T$ with fewer than $|W|$ neighbors in $L$ would give a cut of size less than $k$ by deleting $T\setminus W$ and those neighbors. Apply Hall's theorem and fix both matchings once and for all.

**Lemma 2.** Suppose a $k$-cut $Q$ meets both $L\setminus\phi(T)$ and $R\setminus\psi(T)$. For every separation $(P,Q,D)$ one of the following holds:

- one of $P,D$ lies entirely in $T$;
- all four corners of the two separations are nonempty. Then

$$
 |Q\cap L|=|Q\cap R|=|P\cap T|=|D\cap T|,\qquad 2|Q\cap L|+|Q\cap T|=k.
$$

*Proof.* If $P$ misses $L$ but meets $R$, then $D$ meets $L$ since $|L|>k$. The opposite corners $P\cap R,D\cap L$ give $|Q\cap L|=|P\cap T|$ by their neighborhood equalities. The matching sends $P\cap T$ into $Q\cap L$, since there is no edge from $P$ to $D$. Thus $Q\cap L\subseteq\phi(T)$, a contradiction. The other missing corners are symmetric. If all four corners are nonempty, applying the neighborhood equalities to both diagonals gives the displayed identities. ∎

Call $Q$ exceptional for $T$ if some side of a separation with cut $Q$ lies in $T$. When $n>3k$, at most $k^{\ell+1}$ ordered $\ell$-tuples outside $T$ lie in such cuts. To see this, take all inclusion-maximal fragments contained in $T$. They are disjoint by the union property: two intersecting ones have closed neighborhoods with union of size at most $3k$. There are at most $k$ such fragments. If a side of $Q$ inside $T$ is enlarged to one of them, the vertices of $Q$ outside $T$ stay in its neighborhood, which has size $k$.

**Lemma 3.** Suppose $n>3k$, $r>11k$, and $(r-11k)^\ell>3k^{\ell+1}$. Then there are no three pairwise disjoint fragments each of size at least $r$.

*Proof.* Suppose $A_1,A_2,A_3$ are such fragments. First make them pairwise nonadjacent. For each $i$, intersect $A_i$ successively with $A_j^*$ for the other two original indices $j$. At each step the current set is disjoint from $A_j$, so at most $k$ vertices are lost. The opposite corner is nonempty because $A_j$ has more than $k$ vertices and is disjoint from the current set. The corner rule therefore gives three fragments $L_i$ of size at least $r-2k$ with no edges from one to another.

Use the separations $(L_i,T_i,R_i)$ and choose their two matchings as above. Each $R_i$ contains both other fragments. Remove from consideration the union of the three $T_i$ and all six matching images, at most $9k$ vertices in total. Form tuples with their first three entries in $L_1,L_2,L_3$, respectively, and any remaining entries in $L_1$, avoiding the removed vertices. The hypothesis and the exceptional-tuple bound give one such tuple not in any cut exceptional for any $T_i$.

A $k$-cut $Q$ containing this tuple passes the crossing test for each $i$. Consequently

$$
 3k=\sum_{i=1}^3\bigl(2|Q\cap L_i|+|Q\cap T_i|\bigr).
$$

Each vertex of $Q$ contributes at most three. A vertex in any $L_i$ contributes only two because the fragments are pairwise nonadjacent. This contradicts the presence of the first three entries. ∎

## 3. A separation with two large sides

Assume there are no three disjoint fragments of size at least $r$, and that a separation $(L,T,R)$ has $|L|,|R|\ge8r$ with $r>11k$. We examine the smaller of the two corners on the $L$ side of a crossing.

Call $F\subseteq L$ admissible if $F$ is a fragment of size less than $r$ and, putting

$$
 A=N(F)\cap L,\qquad F'=L\setminus(F\cup A),\qquad S=T\setminus N(F'),
$$

we have that $F'$ is a fragment, $N(F')\cap L=A$, and $S\subseteq N(F)$. In particular $|S|=|A|$, since all external neighbors of $F'$ are in $L\cup T$.

Whenever a separation $(P,Q,D)$ has all four corners nonempty, both $L\cap P$ and $L\cap D$ are fragments. Together with $R$ they are pairwise disjoint. Thus one of the first two has size less than $r$. Taking that corner as $F$, the neighborhood equalities show it is admissible, with $A=Q\cap L$ and $F'$ the other corner in $L$.

**Lemma 4.** If two admissible sets intersect, their union is admissible.

*Proof.* Use subscripts 1 and 2 for their associated sets. Put $U=F_1\cup F_2$, $V=F_1'\cap F_2'$ and $J=F_1'\cup F_2'$. The intersection $V$ has size at least $|L|-2r-2k>r$. By the union and intersection property, $U,V,J$ are fragments: the opposite side $R$ misses every closed neighborhood in question. As $U,V,R$ are disjoint, $|U|<r$.

Put $A=L\setminus(U\cup V)$ and $B=L\setminus((F_1\cap F_2)\cup J)$. Then $A=N(U)\cap L$ by the union of the two closed neighborhoods in $L$, and

$$
 |A|+|B|=|A_1|+|A_2|.
$$

Since $J$ has no edge to $F_1\cap F_2$, we obtain

$$
 |S_1\cap S_2|=|N(J)\cap L|\le |B|.
$$

The equality follows from $N(J)\cap T=T\setminus(S_1\cap S_2)$ and $|N(J)|=k$. Thus $|S_1\cup S_2|\ge |A|$. On the other hand,

$$
 |A|\ge |N(V)\cap L|=|T\setminus N(V)|\ge |S_1\cup S_2|,
$$

as $V$ has no edge to $U$ and is contained in both $F_i'$. All inequalities are equalities. In particular $N(V)\cap L=A$ and $T\setminus N(V)=S_1\cup S_2\subseteq N(U)$, as required. ∎

**Lemma 5.** Under the assumptions of this section, writing $a=|L|$, $b=|R|$, we have

$$
 (b-k)\bigl((a-k)^{\ell-1}-a r^{\ell-2}\bigr)\le k^{\ell+1}.
$$

*Proof.* Take all maximal admissible sets $F_i$, pairwise disjoint by Lemma 4. For each, the fixed matching maps $S_i$ into $F_i\cup A_i$, since no member of $S_i$ has a neighbor in $F_i'$. Hence

$$
 |(F_i\cup A_i)\setminus\phi(T)|\le |F_i|+|A_i|-|S_i|=|F_i|.
$$

Consider tuples with their first $\ell-1$ entries in $L\setminus\phi(T)$ and the last in $R\setminus\psi(T)$. If a covering cut is not exceptional, Lemma 2 supplies a crossing. Its small corner in $L$ is contained in some $F_i$. The entire part of the cut in $L$ lies in $F_i\cup A_i$, by inclusion of closed neighborhoods. Thus the first $\ell-1$ entries have at most

$$
 \sum_i |F_i|^{\ell-1}\le a r^{\ell-2}
$$

possible ordered choices for a nonexceptional cut. The remaining tuples must be covered by exceptional cuts, giving the inequality. ∎

## 4. Completing the upper bound

Suppose $n>1000k^{\ell/(\ell-1)}$. Set $r=n/64$. Then $r-11k>n/250$ and $(n/250)^\ell>3k^{\ell+1}$, so Lemma 3 applies. If both sides of some separation have size at least $n/8$, Lemma 5 applies as well. But $a-k\ge a/2$, $b-k\ge b/2$ and $r\le a/8$ give

$$
 (b-k)\bigl((a-k)^{\ell-1}-a r^{\ell-2}\bigr)
 \ge \tfrac{1}{2}(n/16)^\ell>k^{\ell+1},
$$

a contradiction. Here $8^{2-\ell}\le 2^{-\ell}$ for $\ell\ge3$.

Every separation therefore has a side of size less than $n/8$. Take the inclusion-maximal fragments $F_i$ of size less than $n/8$. They are disjoint: if two intersect, their union is a fragment by submodularity since $n/4+2k<n$. Its opposite side has size at least $3n/4-k>n/8$, so the union still has size less than $n/8$. Every cut lies in the closed neighborhood of one of these $F_i$, giving

$$
 n^\ell\le\sum_i (k+|F_i|)^\ell
 \le 2^{\ell-1}\bigl(nk^\ell+n(n/8)^{\ell-1}\bigr)<n^\ell.
$$

This proves the uniform bound.

For the asymptotic statement fix $\ell\ge3$. Along any sequence with $k\to\infty$ and $n\ge k^{\ell/(\ell-1)}$, we have $k=o(n)$ and $k^{\ell+1}=o(n^\ell)$. For any fixed $0<\eta\le1/8$, take $r=\eta n/8$. Lemma 3 applies for large $k$ and Lemma 5 again rules out two sides of size at least $\eta n$, since its left side would be at least $(\eta n/2)^\ell/2$. Hence the largest smaller side $s$ over all separations is $o(n)$. The maximal fragments of size at most $s$ are disjoint by the same union argument. Now the binomial expansion gives

$$
 n^\ell\le\sum_i (k+|F_i|)^\ell
 \le nk^\ell+\ell n(k+s)^{\ell-1}=nk^\ell+o(n^\ell).
$$

This proves Theorem 1.

## 5. Sharpness of the exponent

For completeness, the following elementary example shows why the exponent cannot be lowered. We make no claim of novelty for this construction.

**Proposition 6.** For each fixed $\ell\ge3$ and integer $q>\ell$, the graph on all words of length $\ell$ over a $q$-letter alphabet, joining distinct words that agree in at least one coordinate, is $\ell$-critically $k$-connected for $k=q^\ell-1-(q-1)^\ell$.

*Proof.* Every vertex has degree $k$. If deleting vertices leaves two nonempty sides with no edges between them, the projections of the sides are disjoint in every coordinate. Writing $a_i$ for the size of the first projection in coordinate $i$, the two sides together have at most

$$
 \prod_i a_i+\prod_i(q-a_i)\le 1+(q-1)^\ell
$$

vertices. Indeed the expression is affine in each coordinate on $[1,q-1]^\ell$, and at a corner it has the form $u+v$ with $u,v\ge1$ and $uv=(q-1)^\ell$. Hence the connectivity is $k$.

Any $\ell$ words have a common neighbor. If two agree in some coordinate, prescribe that coordinate for both, assigning distinct remaining coordinates to the other $\ell-2$ words. One coordinate is free, so at least $q>\ell$ choices are available and one avoids the given words. Otherwise take the diagonal word, with its $i$th coordinate from the $i$th word. It differs from each given word in every other coordinate. The neighborhood of a common neighbor is a $k$-cut containing the chosen words. Finally $k\sim\ell q^{\ell-1}$ for fixed $\ell$. ∎

## AI Usage

OpenAI Dot developed the proof and drafted this note. Alexey Kravatskiy directs the OpenSmallProblems project and curates its results.

## References

[1] W. Mader, [On $k$-con-critically $n$-connected graphs](https://doi.org/10.1006/jctb.2002.2129), *J. Combin. Theory Ser. B* 86 (2002), 296–314.

[2] M. Kriesell, [Minimal connectivity](https://arxiv.org/pdf/1101.2357#page=9), arXiv:1101.2357 (2011), p. 9, Conjecture 3.10.

[3] S. Pettie and L. Yin, [The structure of minimum vertex cuts](https://doi.org/10.4230/LIPIcs.ICALP.2021.105), ICALP 2021, LIPIcs 198, 105:1–105:20.

