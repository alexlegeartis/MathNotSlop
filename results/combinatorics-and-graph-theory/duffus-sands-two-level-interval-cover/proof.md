# The question

Duffus and Sands (Duffus and Sands 2024), Section 5, Problem 3, ask whether the rank slab $[A,B]$ can be covered by $|A|+|B|-2$ intervals. Their preceding Theorem 4 treats two levels of size at least two; the introduction records the singleton exception. Their printed follow-up has a plus sign before the two, which does not affect the answer to the first question.



**Theorem 1**. *For nonempty distinct ranks $A,B$ of a finite distributive lattice, the least number of intervals covering the slab is at most $$\max\{|A|,|B|,|A|+|B|-2\}.$$ This is the sharp universal bound for each pair of endpoint sizes.*



# Proof

Use Birkhoff’s representation of the lattice as the ideals of a finite poset $P$, with order by inclusion and rank given by cardinality. Let $A,B$ be ranks $j<k$, with sizes $m,n$. Every ideal extends or shrinks to any adjoining rank. Thus their slab consists of all ideals of sizes from $j$ to $k$. Intervals can have endpoints in $A$ and $B$. If one level is a singleton, the $\max(m,n)$ intervals from it to the opposite level cover the slab, and its opposite endpoints require different intervals. Assume $m,n\ge2$.

Fix a linear extension of $P$. For any ideal $X$ with $|X|\ge j$, let $a(X)$ be the ideal consisting of its first $j$ elements in that order. For $a\in A$, let $F_a$ contain the elements up to the last element of $a$ which are not in $a$, and put $H_a=P\setminus\uparrow F_a$. Then $H_a$ is an ideal containing $a$, and the fibre $a(X)=a$ consists exactly of $a\subseteq X\subseteq H_a$: such an $X$ omits $F_a$ and its upward closure, and conversely these omissions force the first $j$ elements to be $a$.

For each $b\in B$ use $[a(b),b]$. Call $a$ used if it equals $a(b)$ for some $b$. Every point of a used fibre extends to rank $k$ inside $H_a$, hence lies in one of these intervals. If $a$ is unused, $|H_a|<k$; choose a rank-$k$ ideal $b_a$ containing $H_a$, and add $[a,b_a]$. This gives at most $n+m$ minus the number of used fibres intervals. If some $a_0$ lies below some but not all $b$, start the linear extension with $a_0$. Exactly those $b$ containing $a_0$ have first $j$ elements $a_0$, so at least two fibres are used, proving the bound.

Otherwise all pairs $(a,b)$ are comparable: each $a$ extends to some $b$ and therefore to all. Put $U=\bigcup_{a\in A}a$ and $V=\bigcap_{b\in B}b$, so $U\subseteq V$. Call $y$ optional if it belongs to some but not all $b$.

First suppose every optional $y$ has $U\subseteq\downarrow y$. A slab ideal $X$ not contained in $V$ contains such a $y$, since it extends to some $b$, so it contains $U$. Select an edge cover of the complete bipartite graph $A\times B$ of size $\max(m,n)$ (match the smaller side and join each remaining vertex to any opposing vertex). If $X\subseteq V$, any $a\subseteq X$ and a chosen incident pair cover $X$ because their upper endpoint contains $V$. If $U\subseteq X$, use any $b\supseteq X$ and a chosen incident pair in the same way. This proves the bound in this case.

Otherwise choose optional $y$ and $a_0\not\subseteq\downarrow y$. Start the extension with $a_0$; the unique used fibre is $a_0$. The principal ideal $\downarrow y$ has size greater than $j$: if not, in a $b$ containing $y$ it extends to an $a$ containing $y$, contradicting complete comparability with a $b$ omitting $y$. Let $a_1=a(\downarrow y)\ne a_0$ and let $b_1=b_{a_1}$ be its backup endpoint. Then $y\in H_{a_1}\subseteq b_1$. Choose $b'$ omitting $y$, a maximal $z\in b_1$ above $y$, and a minimal $w\in b'\setminus b_1$. All proper predecessors of $w$ are in $b'\cap b_1$, and $z\notin b'$. Hence $b_2=(b_1\setminus\{z\})\cup\{w\}$ is an ideal of rank $k$ different from $b_1$. Remove $[a_0,b_1]$ from the cover. Points formerly covered by it which lack $z$ are in $[a_0,b_2]$; those containing $z$ contain $\downarrow y$, hence $a_1$, and lie in $[a_1,b_1]$. Both intervals remain. This saves one interval from the count $m+n-1$, as desired.

# Sharpness and scope

The example underlying Figure 2 of (Duffus and Sands 2024) works for every $m,n\ge2$. Let $P$ be the disjoint union of an isolated element $c$ and the ordinal sum of an antichain $L$ of size $m-1$ followed by an antichain $R$ of size $n-1$. At ranks $m-1,m$, the lower ideals are $L$ and $\{c\}\cup(L\setminus\{\ell\})$ for $\ell\in L$. The upper ideals are $L\cup\{c\}$ and $L\cup\{r\}$ for $r\in R$. Each peripheral lower ideal has just the central upper neighbor, and each peripheral upper ideal has just the central lower neighbor. The $m+n-2$ distinct forced intervals give sharpness. Singleton cases have already been proved exact.

The original Theorem 3 treats a level of size two; Theorem 4 gives a quadratic general bound. The Boolean and product-of-chains cases have prior stronger bounds. We credit the original sharpness construction; the new contribution is the universal linear upper bound for full rank levels, not arbitrary antichains. Targeted literature, the current collection and Left to Solve searches found no earlier exact solution. The separate atom-cover question is not claimed.

# AI Usage

OpenAI research agent developed the rank-fibre construction and complete proof. OpenAI Dot prepared the note.

# AI Reviewers

An independent coordinating OpenAI Dot review checked the full bound and sharpness. No formal proof-assistant verification is claimed.





Duffus, Dwight, and Bill Sands. 2024. “Covering Distributive Lattices by Intervals.” arXiv:2401.15718v1. <https://arxiv.org/abs/2401.15718v1>.




