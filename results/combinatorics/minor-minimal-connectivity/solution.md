# Minor-Minimal $k$-Connected Graphs with a Balanced $k$-Cut

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

For every sufficiently large $k$ there is a minor-minimal $k$-connected graph on $2k+2$ vertices having a $k$-vertex cut that splits it into two nearly equal components. Moreover, deleting a single edge destroys $k$-connectivity without lowering the minimum degree. This answers questions of Kriesell and of Fijavž and Wood in the negative. We start with a random graph with a prescribed cut, make it regular by local changes and add one edge across the cut.

## 1. Two questions about minor-minimality

All graphs are finite and simple. A graph is minor-minimal for a property if it has the property but no proper minor does. We write $\kappa$ for vertex connectivity and $\delta$ for minimum degree.

Kriesell [1, Problem 445] asked at Bled in 2003 whether every minor-minimal $k$-connected graph of order at least $2k+2$ is *essentially $(k+1)$-connected*. This means that deleting any separating set of $k$ vertices must leave either an isolated vertex and one other component or three isolated vertices.

Fijavž and Wood [2, Open Problem 3.4] asked whether minor-minimality for connectivity at least $k$ implies minor-minimality for minimum degree at least $k$. They proved the converse for $k$-connected graphs [2, eq. (2)]. Our construction separates the two conditions by one edge.

**Theorem 1.** For every sufficiently large integer $k$, there is a $k$-regular graph $H$ of order $2k+2$ with $\kappa(H)=k-1$ and a nonedge $ac$ such that $G=H+ac$ satisfies:

- $\kappa(G)=k$, and deleting some $k$ vertices leaves two connected components of orders $\lfloor(k+2)/2\rfloor$ and $\lceil(k+2)/2\rceil$.
- Up to isomorphism, $H$ is the only proper minor of $G$ of minimum degree at least $k$.

**Corollary 2.** (Kriesell) The graph $G$ is minor-minimal $k$-connected but not essentially $(k+1)$-connected.

*Proof.* A $k$-connected proper minor would have minimum degree at least $k$, but $H$ is not $k$-connected. Neither component left by the displayed cut is an isolated vertex. ∎

**Corollary 3.** (Fijavž and Wood) In the notation of [2], for every sufficiently large $j$,

$$
 \widehat{\mathcal C}_j\not\subseteq\widehat{\mathcal D}_j,\qquad
 \widehat{\mathcal C}_j\ne\lbrace X\in\widehat{\mathcal D}_j:\kappa(X)=j+1\rbrace.
$$

*Proof.* The two families are the minor-minimal graphs with connectivity and minimum degree, respectively, greater than $j$. Set $j=k-1$. The first corollary puts $G$ in $\widehat{\mathcal C}_j$, whereas the proper minor $H$ with $\delta(H)=k$ excludes $G$ from $\widehat{\mathcal D}_j$. ∎

The construction is asymptotic; it does not settle the classification for $k=5$.

## 2. The graph and its cut

Set $n=2k+2$ and partition the vertices into three parts of sizes

$$
 |A|=\lceil(k+3)/2\rceil,\qquad |B|=k-1,\qquad |C|=\lfloor(k+3)/2\rfloor.
$$

Call all pairs of distinct vertices *allowed* except those between $A$ and $C$. We shall find a $k$-regular graph $H$ using only allowed pairs, then add an edge $ac$ with $a\in A$ and $c\in C$. Both $H$ and $G=H+ac$ will satisfy the following four conditions. Fix $\beta=10^{-6}$ and call a set or family *large* if its size is at least $\beta n$.

- **(P1)** Each vertex has at least $n/40$ neighbors and at least $n/40$ nonneighbors other than itself in each part to which its pairs are allowed. For every ordered pair of distinct vertices $x,y$, at least $n/40$ vertices of $B\setminus\lbrace x,y\rbrace$ are adjacent to both, and at least $n/40$ others are adjacent to $x$ but not $y$.
- **(P2)** Between any two disjoint large sets with all cross pairs allowed, both an edge and a nonedge occur.
- **(P3)** Let $M$ be a large family of disjoint unordered vertex pairs, not necessarily edges, and let $Z$ be a large set disjoint from their union. If all pairs from $Z$ to the union are allowed, some $z\in Z$ is adjacent to both ends of some pair in $M$.
- **(P4)** In every family of $q\ge n/3$ disjoint unordered vertex pairs, at least $\binom{q}{2}/200$ pairs of members have no edge between them.

**Lemma 4.** The graph $H$ has connectivity $k-1$, and $G$ has the connectivity and cut in Theorem 1.

*Proof.* The induced graphs on $A$ and $C$ remain connected even if one vertex is removed: by (P1) every remaining component is large, and by (P2) there cannot be two. Deleting $B$ thus separates $H$, but does not separate $G$. Deleting $B\cup\lbrace a\rbrace$ from $G$ gives precisely the two components required.

Suppose deleting a set $T$ of fewer than $k$ vertices from $H$ leaves a vertex of $B$ but permits a partition into nonempty sets $X,Y$ with no edge between them. Neither side has size one by regularity. Two distinct vertices of $X$ together have at least $k+n/40$ neighbors by (P1). These lie in $X\cup T$, so $|X|>n/40$. The same holds for $Y$.

By (P2), each of $X\cap B$ and $Y\cap B$ has fewer than $\beta n$ vertices. Assume a surviving vertex $b$ of $B$ lies in $X$. Fewer than $2\beta n$ vertices outside $B$ were deleted since $|T|\le |B|$. By (P1) the surviving neighbors of $b$ in each of $A,C$ form a large set in $X$. At least one of $Y\cap A,Y\cap C$ is large, contradicting (P2) within that part. Thus the only cut of size less than $k$ in $H$ is $B$, which the new edge repairs. ∎

## 3. Two obstructions to a smaller minor

**Lemma 5.** Every nonempty minor $L$ of $G$ with $\delta(L)\ge k$ has $n$ vertices.

*Proof.* Let $h=|V(L)|\ge k+1=n/2$. Take disjoint connected branch sets realizing $L$. Let $S$ be the set of vertices that form singleton branch sets, $s=|S|$, and let $D$ be the vertices outside all branch sets.

Each $z\in S_0=S\setminus\lbrace a,c\rbrace$ has exactly $k$ neighbors in $G$ and needs at least $k$ distinct neighboring branch sets. Thus there are no edges from $S_0$ to $D$, and no two vertices in the same branch set have a common neighbor in $S_0$. The exclusion of $a,c$ does not affect $S\cap B$.
**Few singletons: $s\le n/10000$.** The identity

$$
 |D|+\sum_{U:\,|U|\ge3}(|U|-2)=n-2h+s\le s
$$

sums over branch sets $U$. Hence the number $q$ of branch sets of size two satisfies $q\ge h-2s\ge n/3$. By (P4), the number of missing edges of $L$ is at least $\binom{q}{2}/200\ge n^2/4000$ for all large $n$. But the minimum degree and $2h\le n+s$ give at most

$$
 \frac{h(h-1-k)}2=\frac{h(h-n/2)}2\le\frac{hs}{4}\le\frac{n^2}{40000}
$$

missing edges, a contradiction.

**Almost all vertices are singletons: $n-s\le n/100$.** Every vertex outside $S$ has a neighbor in $S_0$, since $k>n-s+2$. Any two vertices outside $S$ have a common neighbor in $S_0$: at least $n/40$ vertices of $B$ are common neighbors by (P1), and at most $n/100$ of these can be outside $S$. Thus $D$ is empty and all branch sets are singletons, proving the claim in this case.

**The remaining range.** Here $s>n/10000$ and $n-s>n/100$. If $S\cap B$ is large, (P2) gives $|D|<\beta n$. Pair disjointly as many vertices as possible within each nonsingleton branch set. A set of size $r\ge2$ yields $\lfloor r/2\rfloor\ge r/3$ pairs. This gives a large family of pairs, so (P3) with $Z=S\cap B$ contradicts the singleton condition.

Otherwise $|S\cap B|<\beta n$, so one of $S_0\cap A,S_0\cap C$ is large even after excluding $a,c$: there are more than $n/10000-\beta n-2$ such singletons outside $B$. Interchange the part names in this argument if necessary so that $S_0\cap A$ is large. Put $W=A\cup B$. By (P2), $|D\cap W|<\beta n$. The nonsingleton branch sets contain at least $k-1-2\beta n$ vertices of $W$, just by counting $B$. Each nonsingleton branch set meeting $W$ exactly once uses at least one vertex of $C$. Hence at least

$$
 k-1-2\beta n-|C|\ge n/5
$$

vertices of $W$ lie in branch sets containing two or more vertices of $W$. Pairing these within their respective branch sets gives at least $n/15$ disjoint pairs. Now (P3) with $Z=S_0\cap A$ is again a contradiction. ∎

## 4. A random graph and the degree correction

**Lemma 6.** For every sufficiently large $k$ there exists a $k$-regular graph $H$ on these parts using only allowed pairs, such that $H$ and $G=H+ac$ both satisfy (P1)–(P4).

*Proof.* Independently include each allowed pair with probability $1/3$ within $B$ and $2/3$ otherwise. The expected degree in $A$ or $C$ differs from $k$ by at most $2/3$, while in $B$ it is $k+4/3$. With probability tending to one all degree errors are at most $n^{2/3}$ by a Chernoff bound and a union bound over vertices.

We claim that with probability tending to one, (P1)–(P4) hold even after arbitrary changes of at most $4n^{3/4}$ incident pairs per vertex. For (P1), the smallest expectation for a single-vertex count is at least $(n/4-2)/3$, and for a two-vertex count it is at least $(k-3)/9$. Each count sums independent indicators. With probability tending to one all exceed $n/30$, by exponential concentration and a union bound over $O(n^2)$ counts. Changing at most $8n^{3/4}$ terms per count preserves the stated bounds for large $n$.

For fixed sets or families in (P2)–(P4), use the following independent trials:

- In (P2), each cross pair has probability at least $1/3$ of being an edge and at least $1/3$ of being a nonedge. Count the two outcomes separately.
- In (P3), each choice of a member of $M$ and a vertex of $Z$ has probability at least $1/9$ of supplying both edges.
- In (P4), each two members have probability at least $1/81$ of having none of the four possible edges. A forbidden pair can only increase that probability.

Within each count the trials involve disjoint sets of potential edges, even when they share vertices. Each count uses $\Omega(n^2)$ trials. The probability of falling below half its expectation is $\exp(-\Omega(n^2))$, and there are at most $\exp(O(n\log n))$ choices of sets and pairings. Thus all these bounds hold simultaneously with probability tending to one. Each changed pair affects at most one trial of any fixed count, and the total number of changes is $O(n^{7/4})=o(n^2)$. The resulting slack suffices even in (P4), since $1/162>1/200$.

Fix a graph with these properties. Give each vertex one token per unit of degree error, marked surplus or deficit. The total number is even, since $n=2k+2$ makes $nk$ even and the degree sum is even. Pair the tokens arbitrarily. For each pair perform one of the following operations, always taking auxiliary vertices distinct from each other and from the token holders:

- For a surplus at $x$ and a deficit at $y$, choose $z\in B$ adjacent to $x$ but not $y$. Replace $xz$ by $yz$.
- For two surpluses at $x,y$, choose distinct $z,w\in B$ with $xz,yw$ present and $zw$ absent. Delete $xz,yw$ and add $zw$.
- For two deficits reverse the preceding operation, choosing $xz,yw$ absent and $zw$ present.

For equal signs we allow $x=y$. Only the token holders change degree, by one per token in the correct direction. Every changed edge has an endpoint in $B$.

To justify every choice, never use a vertex as an auxiliary after it has served $\lceil n^{3/4}\rceil$ times. There are at most $n^{5/3}$ auxiliary uses in total, so only $O(n^{11/12})$ vertices are unavailable for that reason. Each vertex has incurred at most $n^{2/3}+2\lceil n^{3/4}\rceil<4n^{3/4}$ incident changes, so (P1)–(P4) still hold. For opposite signs use (P1) directly. For equal signs each auxiliary has at least $n/40-o(n)$ candidates by (P1); select disjoint large subsets of the two candidate sets and apply (P2) inside $B$ to obtain the required nonedge or edge. This proves the induction. The resulting $H$ is $k$-regular with no $A$–$C$ edge. Adding $ac$ still leaves fewer than $4n^{3/4}$ incident changes per vertex, as required. ∎

*Completion of the proof of Theorem 1.* Apply Lemmas 4 and 5 to the graphs from Lemma 6. A proper minor of minimum degree at least $k$ must have all $n$ vertices, so it arises solely by edge deletions. Only $a,c$ have degree greater than $k$, and both have degree $k+1$. The only possible deletion is therefore the edge $ac$, giving $H$. ∎

**Corollary 7.** For every sufficiently large $k$ there are $2^{\Omega(k^2)}$ pairwise nonisomorphic graphs as in Theorem 1.

*Proof.* No labeled outcome of the random construction has probability more than $(2/3)^{\binom{n}{2}-|A||C|}$. Hence $2^{\Omega(n^2)}$ outcomes satisfy the hypotheses for the correction. Each corrected graph has at most $2^{o(n^2)}$ possible precursors: they differ from it on $O(n^{5/3})$ pairs, which can be listed in $O(n^{5/3}\log n)$ bits. Dividing by at most $n!$ labelings preserves the exponential order. ∎

## AI Usage

OpenAI Dot developed the construction and drafted the proof. Alexey Kravatskiy directs the OpenSmallProblems project and curates its results.

## References

[1] M. Kriesell, Minor-minimal $k$-connected graphs, Problem 445 in B. Mohar, R. J. Nowakowski and D. B. West, [Research problems from the 5th Slovenian Conference (Bled, 2003)](https://doi.org/10.1016/j.disc.2006.07.013), *Discrete Mathematics* 307 (2007), 650–658, p. 654.

[2] G. Fijavž and D. R. Wood, [Graph minors and minimum degree](https://doi.org/10.37236/423), *Electron. J. Combin.* 17 (2010), no. 1, #R151, [p. 9, Open Problem 3.4](https://users.monash.edu.au/~davidwo/papers/FijWoo-EJC10.pdf#page=9). Preprint: [arXiv:0812.1064](https://arxiv.org/pdf/0812.1064#page=8) (2008).

