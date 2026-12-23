# Original question

Problem 6 of the ICFCA 2006 Dresden problem list (“Some Open Problems in Formal Concept Analysis” 2006, 3) asks whether a formal context can have a clone-free family of pseudo-intents whose size is exponential in the size of the context. Two distinct attributes are clones if their transposition preserves that family. The problem list does not specify a size convention; the distinction below changes the answer. In particular, Kuznetsov’s earlier discussion (Kuznetsov 2004, 928) explicitly considers the product of the numbers of objects and attributes.

# Statement

A (finite binary) formal context has object set $G$, attribute set $M$, and incidence relation $I\subseteq G\times M$. An object row is its subset of attributes. The closure $\phi(A)$ of $A\subseteq M$ is the intersection of all rows containing $A$, with the empty intersection equal to $M$. A pseudo-intent $P$ satisfies $\phi(P)\ne P$ and $\phi(Q)\subseteq P$ for every pseudo-intent $Q\subsetneq P$.



**Theorem 1**. *Let $a=|G|$, $b=|M|$, $i=|I|$ and $p$ be the number of pseudo-intents. Then $$p\le b+1+ab^2\exp(2\sqrt i).$$ There are clone-free contexts with $a=3m+1$, $b=2m+1$, $i=6m^2-m$, and $p=2^m-1$ for every integer $m\ge3$. Consequently, even among clone-free families, the worst case over size budgets $N$ is: $$\begin{array}{c|c}
\text{size measure}&\text{worst-case number}\\ \hline
b\text{ or }a+b & 2^{\Theta(N)}\\
ab\text{ or }a+b+i & 2^{\Theta(\sqrt N)}.
\end{array}$$ The latter order also holds if size is measured by $i$ alone and the family is required to be clone-free. The construction has only $6m+1$ absent incidences.*



# Upper bound

For each pseudo-intent $P$, choose an inclusion-minimal $S\subseteq P$ with $\phi(S)=\phi(P)=C$. The set $S$ determines $P$. Indeed, starting from $S$, close under the implications $Q\to\phi(Q)$ for pseudo-intents $Q$ with $\phi(Q)\subsetneq C$. The resulting least fixed point $Y$ is contained in $P$: an eligible premise contained in $P$ is a proper subset of $P$, so its consequent lies in $P$. As $S\subseteq Y\subseteq P$, we have $\phi(Y)=C$. If $Y\subsetneq P$, then $Y$ is neither closed nor a pseudo-intent, since its closure is not contained in $P$. Thus some pseudo-intent $Q\subsetneq Y$ has $\phi(Q)\not\subseteq Y$. But $\phi(Q)\subseteq P\subsetneq C$, so this implication was eligible, contradicting the fixed-point property. Hence $Y=P$, and counting minimal generators of their own closures bounds the number of pseudo-intents.

For such a minimal generator $S$ of size $k\ge2$ and every $x\in S$, some row contains $S\setminus\{x\}$ and omits $x$. Otherwise $S$ and $S\setminus\{x\}$ would have the same containing rows and the same closure. The $k$ witness rows are distinct and each has at least $k-1$ entries. One of them has at most $\lfloor i/k\rfloor$ entries. Choosing that row, the omitted attribute, and the other $k-1$ entries specifies $S$. Thus the number of candidates of size $k$ is at most $$ab\binom{\lfloor i/k\rfloor}{k-1}
 \le ab\exp(2\sqrt i).$$ For the last inequality put $j=k-1$ and use $j^2\le k(k-1)\le i$. The logarithm of the binomial coefficient is at most $j(1+2\log(\sqrt i/j))\le2\sqrt i$. There are at most $b$ possible sizes and at most $b+1$ candidates of size at most one. This proves the claimed upper bound.

If the family is clone-free, at most one attribute has an all-zero column: swapping two such attributes leaves every row unchanged and therefore preserves closure and the pseudo-intents. Hence $b\le i+1$. Also only nonempty rows are used for $k\ge2$, allowing $a$ to be replaced by $i$ in the bound. This proves the assertion for positive incidences alone. For the dense measure, if $a,b>0$ they are each at most $ab$ and $i\le ab$; an empty object or attribute set gives at most one pseudo-intent.

# Clone-free lower bound

Use attributes $M=\{x_1,y_1,\ldots,x_m,y_m,z\}$. For each of the $m$ pairs $\{x_j,y_j\}$, and for the additional set $X=\{x_1,\dots,x_m\}$, include the row $M\setminus(e\cup\{z\})$. For every $u\ne z$ also include the row $M\setminus\{u\}$. The latter rows prevent any missing attribute other than $z$ from entering a closure. If $z\notin A$, then $z$ enters $\phi(A)$ exactly when $A$ meets every pair and meets $X$: otherwise a row omitting $z$ contains $A$.

The minimal such hitting sets have one attribute from each pair with at least one $x_j$. All are pseudo-intents as they are minimal nonclosed sets. Every other nonclosed set contains one of them properly and omits the $z$ that their closure adds; it is not a pseudo-intent. Thus there are precisely $2^m-1$ pseudo-intents.

Swapping within the $j$th pair sends the transversal with just $x_j$ and all other $y$’s to the excluded all-$y$ tuple. For a swap across different pairs, take a transversal containing the first attribute, not containing the second, and choosing an $x$ in a third pair. The swap makes one pair empty and another double. Finally $z$ never appears in a pseudo-intent and every other attribute does, ruling out swaps with $z$. The family is clone-free. The row counts and the number $3m+(m+1)+2m=6m+1$ of missing cells give the claimed dimensions. Together with the upper bound and $p\le2^b$, this establishes all orders.

# Related work

The construction without the row for $X$ is precisely Kuznetsov’s (Kuznetsov 2004, fig. 1, Theorem 1); it has $2^m$ pseudo-intents but admits the within-pair swaps. Its matrix size and positive incidence count are quadratic in $m$, so the stated example is exponential in the dimension count and superpolynomial, not exponential in the strict $2^{\Omega(N)}$ sense, in either of those larger size measures. The upper bound here determines the sharp scale for these two measures. Gély, Medina, Nourine and Renaud (Gély et al. 2005) study clone reduction.

The final clause of Problem 8 in (“Some Open Problems in Formal Concept Analysis” 2006) asks about the number of essential closed sets, namely the closures of pseudo-intents. It inherits the same upper bound, and the displayed construction has distinct closures $P\cup\{z\}$, giving the same growth under the same size conventions. The dimension-scale existence in that clause already follows from Kuznetsov’s original example. We do not address the recognition or counting-complexity clauses.

# AI Usage

OpenAI Dot developed the minimal-generator injection and low-degree witness-row count, and found the additional row that destroys the clone transpositions in Kuznetsov’s example.

# AI Reviewers

A separate OpenAI Dot reasoning pass checked the exact ICFCA questions, the restricted-closure reconstruction, row-degree counting, clone-free construction, and the distinction between input sizes.





Gély, Alain, Raoul Medina, Lhouari Nourine, and Yoan Renaud. 2005. “Uncovering and Reducing Hidden Combinatorics in Guigues–Duquenne Bases.” In *Formal Concept Analysis, ICFCA 2005*, 3403:235–48. Lecture Notes in Computer Science. Springer. <https://doi.org/10.1007/978-3-540-32262-7_16>.





Kuznetsov, Sergei O. 2004. “On the Intractability of Computing the Duquenne–Guigues Base.” *Journal of Universal Computer Science* 10 (8): 927–33. <https://www.jucs.org/jucs_10_8/on_the_intractability_of/Kuznetsov_S_O.pdf>.





“Some Open Problems in Formal Concept Analysis.” 2006. Problems presented at ICFCA 2006, Dresden. <https://upriss.github.io/fca/problems06.pdf>.




