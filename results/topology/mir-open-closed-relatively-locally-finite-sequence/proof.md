# The convergent sequence as an open and closed image of a relatively locally finite Hausdorff space (2006)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## Abstract

The convergent sequence is simultaneously an open and closed continuous image of a relatively locally finite Hausdorff space, answering a question of Ellen Mir from 2006. The domain can be chosen separable, of cardinality continuum, with every nonzero fiber finite and isolated. The construction combines sparse ultrafilter neighborhoods with asymptotically full blocks in finite levels.

## Original question
A subset $A$ of a topological space $X$ is *finitely located* if every subset of $A$ closed in the ambient space $X$ is finite. A Hausdorff space $X$ is *relatively locally finite* if every point has a finitely located neighborhood. Arhangel'skii and Gordienko [Arhangel'skii and Gordienko (1994)](https://zbmath.org/549562) introduced this notion.

Let $Y=\{0\}\cup\{1/n:n\ge1\}$ with its usual topology. Arhangel'skii and Gordienko showed that $Y$ is a closed continuous image of a relatively locally finite Hausdorff space, and Mir [Mir (2006)](https://topology.nipissingu.ca/tp/reprints/v30/tp30123.pdf) (Theorems 3.2 and 3.3) gave an open continuous surjection from such a space. Mir then asked on p. 347 whether the same map could have both properties. We give an affirmative answer.

**Theorem.**
There is a separable relatively locally finite Hausdorff space $X$ of cardinality $\mathfrak c$ and a continuous surjection $f:X\to Y$ which is both open and closed. Every fiber $f^{-1}(1/n)$ is finite and consists of isolated points.


## Sparse sets and blocks
Let $\mathbb N=\{1,2,\ldots\}$, $2=\{0,1\}$, and
$$
 D=\bigsqcup_{n\ge1}D_n,\qquad
 D_n=\{n\}\times 2^n\times\{1,\ldots,n\}.
$$
Here $2^n$ means the set of binary words of length $n$. Call $S\subseteq D$ sparse when $|S\cap D_n|\le1$ for every $n$. Since each $D_n$ is finite, every infinite subset of $D$ contains an infinite sparse subset.

For each infinite sparse set $S$, select a free ultrafilter on $D$ containing $S$, by extending the cofinite filter on $S$ and lifting it to $D$. Let $P$ be the set of distinct selected ultrafilters. For each $p\in P$ fix an infinite sparse set $S_p\in p$. Since $D$ is countable, $|P|\le\mathfrak c$. Moreover, each infinite sparse set $S$ belongs to at least two distinct members of $P$: partition $S$ into two infinite sparse subsets and use their selected ultrafilters, which are distinct because the subsets are disjoint.

Choose an injection $p\mapsto c(p)$ of $P$ into $2^{\mathbb N}$ and write $c(p)|_n$ for the prefix of length $n$. Set
$$
 F_{p,n}=\{n\}\times\{c(p)|_n\}\times\{1,\ldots,n\}.
$$
These $n$-point blocks are contained in $D_n$; for any distinct $p,q$, the blocks $F_{p,n},F_{q,n}$ are disjoint for all sufficiently large $n$.

## The domain topology
Take the disjoint union $X=D\sqcup P$ with each point of $D$ isolated. At $p\in P$ declare the following sets to be basic neighborhoods:
$$
 U(p;A,(H_n))=\{p\}\cup A\cup\bigcup_{n\ge1}H_n,
$$
where $A\in p$, $A\subseteq S_p$, and
$$
 H_n\subseteq F_{p,n}\quad(n\ge1),\qquad
 \frac{|H_n|}{n}\longrightarrow1.
$$
There are such neighborhoods, for example $A=S_p$ and $H_n=F_{p,n}$. Intersections of two basic neighborhoods at the same $p$ contain a basic neighborhood using the intersection of the two cores $A$ and the coordinatewise intersections of the corresponding blocks. Indeed the core remains in $p$, and the proportion omitted from each block intersection is at most the sum of the two omitted proportions, tending to zero. Basic neighborhoods at distinct ultrafilter points intersect only in isolated points. These neighborhoods and the singletons in $D$ therefore form a base for a topology on $X$.

To check the Hausdorff property, first separate distinct points of $D$ by their singletons. For $p\in P$ and $d\in D$, choose $A=S_p\setminus\{d\}$ and $H_n=F_{p,n}\setminus\{d\}$. This gives a neighborhood of $p$ disjoint from $\{d\}$, because $p$ is free and the deletion of one point preserves the block limit.

Now take distinct $p,q\in P$. As these are different ultrafilters, there is $B\in p$ with $D\setminus B\in q$. The cores
$$
 A_p=S_p\cap B,\qquad A_q=S_q\cap(D\setminus B)
$$
are sparse, disjoint, and belong to $p,q$ respectively. Choose $N$ such that $F_{p,n}$ and $F_{q,n}$ are disjoint for $n\ge N$. Set both fillers empty for $n<N$, and for $n\ge N$ let
$$
 H_{p,n}=F_{p,n}\setminus A_q,\qquad
 H_{q,n}=F_{q,n}\setminus A_p.
$$
At most one point per level is deleted, so the ratios of the retained block sizes to $n$ tend to one. The two cores are disjoint, the fillers avoid the opposite cores, and the fillers at each level are disjoint. Thus the corresponding basic neighborhoods of $p$ and $q$ are disjoint, proving Hausdorffness.

## Relative local finiteness
For any infinite set $T\subseteq D$, choose an infinite sparse subset $S\subseteq T$. If $q\in P$ contains $S$, every basic neighborhood of $q$ meets $S$ because its core $A\in q$ satisfies $A\cap S\in q$. Hence $q\in\overline T^{\,X}$. Since there are at least two such $q$, we have shown:
$$
 |\overline T^{\,X}\cap P|\ge2\qquad
 \text{for every infinite }T\subseteq D.
$$

Each singleton of $D$ is finitely located. Let $U$ be any basic neighborhood of $p\in P$. It contains exactly one point of $P$, namely $p$. If $C\subseteq U$ were infinite and closed in $X$, then $C\cap D$ would be infinite, and the closure observation would give some $q\in P\setminus\{p\}$ in $\overline{C\cap D}^{\,X}\subseteq C$. This contradicts $C\subseteq U$. Thus $U$ is finitely located in the ambient space $X$, and $X$ is relatively locally finite.

## One mapping with both properties
Define
$$
 f(d)=1/n\quad(d\in D_n),\qquad
 f(p)=0\quad(p\in P).
$$
It is onto $Y$. The inverse image of each isolated point $1/n$ is the open set $D_n$. At $p\in P$ and for any $k\ge1$, the set $A=S_p\setminus\bigcup_{n<k}D_n$ is in $p$, as only finitely many points are removed. Setting $H_n=\varnothing$ for $n<k$ and $H_n=F_{p,n}$ otherwise gives a basic neighborhood mapped into $\{0\}\cup\{1/n:n\ge k\}$. Hence $f$ is continuous at every point.

For openness, if an open set $V$ misses $P$, its image consists of isolated points of $Y$. If it meets $P$, choose $p\in P\cap V$ and a basic neighborhood of $p$ contained in $V$. Because $|H_n|/n\to1$, the sets $H_n$ are nonempty for all sufficiently large $n$. Thus $f(V)$ contains zero and a full tail of the sequence, and is open.

For closedness, any closed set $C$ meeting $P$ has $0\in f(C)$, which ensures that $f(C)$ is closed in $Y$. If $C$ misses $P$, it is a subset of $D$. The closure observation shows that such a closed set cannot be infinite. Consequently $f(C)$ is finite and again closed. This proves that the same continuous surjection is both open and closed.

Finally every basic $p$-neighborhood has nonempty core in $D$, so the countable set $D$ is dense. By construction each positive fiber is finite. The size of $X$ is at most continuum, and $P$ has at least continuum elements: for each $t\in2^{\mathbb N}$ take the infinite sparse selector
$$
 S_t=\{(n,t|_n,1):n\ge1\}.
$$
Distinct selectors have finite intersection, so they cannot belong to the same free ultrafilter. Their selected ultrafilters are pairwise distinct. This proves $|X|=\mathfrak c$ and completes the theorem.

The target $Y$ itself is not relatively locally finite: any neighborhood of zero contains an infinite tail together with zero, a closed subset of $Y$.

## Related results and scope
Arhangel'skii and Gordienko [Arhangel'skii and Gordienko (1994)](https://zbmath.org/549562), as credited by Mir on pp. 342 and 347 of [Mir (2006)](https://topology.nipissingu.ca/tp/reprints/v30/tp30123.pdf), used the Katětov extension of the countable discrete space to obtain a closed continuous map onto the convergent sequence. We have not consulted the full 1994 article. Yasui [Yasui (1994)](https://topology.nipissingu.ca/tp/reprints/v19/tp19024.pdf) (Section 1 and Theorem 2) uses selected pairs of accumulation points in the Stone–Čech compactification and characterizes relative local finiteness by the existence of neighborhoods whose infinite subsets have accumulation points outside them. Mir [Mir (2006)](https://topology.nipissingu.ca/tp/reprints/v30/tp30123.pdf) (Lemma 3.1 and Theorems 3.2–3.3) employs disjoint dense subsets of $\omega^*$ and selected external accumulation points to construct an open continuous map. These earlier ideas explain the two requirements: external accumulation for finite location and enough points in each tail to enforce openness.

The construction here combines selected sparse ultrafilter cores with asymptotically full, eventually disjoint blocks in finite levels. This ensures both mapping properties without destroying Hausdorff separation. Neither the separate mapping results nor the ultrafilter construction of the Katětov extension are new here. Only Mir's simultaneous-map question is addressed, not the broader characterization of arbitrary open or closed images.

## AI Usage

OpenAI Dot developed the construction, proof, and exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original question, mathematical proof, and related literature.
