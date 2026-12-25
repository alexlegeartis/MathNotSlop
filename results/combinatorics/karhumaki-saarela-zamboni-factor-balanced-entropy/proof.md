# Original questions

Karhumäki, Saarela and Zamboni ask in the second question of (Karhumäki, Saarela, and Zamboni 2013, sec. 15, p. 8): “Let $w$ have bounded $k$-abelian complexity for every finite $k$. How large can the factor complexity of $w$ be?” Espinoza, Popoli and Stipulanti ask (Espinoza, Popoli, and Stipulanti 2026, Question 2.3, p. 6): “Can every exponential-growth factor complexity be attained with factor-balanced infinite words?” We give the exact range of exponential growth rates, using the rate convention of (Espinoza, Popoli, and Stipulanti 2026, sec. 7.3). We do not prescribe the entire factor-complexity function.

Write $|u|_v$ for the number of occurrences, with overlaps, of a nonempty finite word $v$ in $u$. Two words are $k$-abelian equivalent if these counts agree for every $v$ of length at most $k$. A word $w$ is $k$-abelian periodic if it is an infinite concatenation of equal-length blocks all in one such class. Let $p_w(n)$ count its length-$n$ factors and $p_w^{(k)}(n)$ count their $k$-abelian classes. The entropy $$h(w)=\lim_{n\to\infty}\frac{\log p_w(n)}n
     =\inf_{n\ge1}\frac{\log p_w(n)}n$$ exists by submultiplicativity. A word is factor-balanced if, for each fixed $v$, the variation in $|u|_v$ over equal-length factors $u$ is bounded independently of their length. This implies bounded $p_w^{(k)}$ by multiplying the bounds on the numbers of allowed counts. Conversely, as a length-$n$ window slides, its $v$-count changes by at most one per step, so every integer between the minimum and maximum occurs. Bounded $p_w^{(|v|)}$ therefore bounds their difference.



**Theorem 1**. *For every alphabet of size $m\ge2$, the entropy values of factor-balanced words are exactly $[0,\log m)$. Every value is attained by a uniformly recurrent word using all $m$ letters which is $k$-abelian periodic for every $k$. In particular, over finite alphabets of unspecified size every positive entropy is attainable.*



# The construction

Fix an alphabet $A$ of size $m$ and a target $0<h<\log m$. Choose $a_j\downarrow h$ strictly with $a_0=\log m$. Start with $L_0=1$, $D_0=A$. We build dictionaries $D_j\subseteq A^{L_j}$ of size $\lceil e^{a_jL_j}\rceil$, all in a single $j$-abelian class, with the order-zero requirement vacuous. Take $L_j\ge j$ and require $L_{j+1}$ to be a strictly larger multiple of $L_j$.

Order the $M=|D_j|$ words of $D_j$ with some chosen word $w_j$ first, and let $P_j$ be their concatenation. For an integer $R>M$, consider words consisting of $P_j$ followed by $R-M$ arbitrary $D_j$ blocks. Their length is $N=RL_j$ and there are exactly $M^{R-M}$ distinct choices by aligned decoding. The $(j+1)$-abelian count vector takes at most $(N+1)^{s_{j+1}}$ values, where $s_{j+1}=\sum_{\ell=1}^{j+1}m^\ell$. Some class therefore contains at least $$\frac{M^{R-M}}{(N+1)^{s_{j+1}}}$$ choices. As $R\to\infty$ at this stage, the logarithm of this bound divided by $N$ tends to $(\log M)/L_j\ge a_j>a_{j+1}$. Choose $R$ large enough to retain $\lceil e^{a_{j+1}N}\rceil$ members of one class. These form $D_{j+1}$ and $L_{j+1}=N$.

Choose $w_{j+1}\in D_{j+1}$ as the first word for the next stage. Since every $D_{j+1}$ word starts with $P_j$, the prefixes $w_j$ are nested and determine an infinite limit $w$. For each $j$ it is an aligned concatenation of $D_j$ words, as all sufficiently long defining prefixes have this property. Every $D_j$ word occurs in every aligned $D_{j+1}$ block. Every factor of $w$ is contained in some $w_j$, so it has bounded gaps in $w$. At $j=0$ this also shows that all letters occur.

# Balances and growth rate

For each $k\ge1$ the blocks of $D_k$ agree on internal counts for lengths at most $k$. They also have the same prefixes and suffixes of length $k-1$: when $k\ge2$, for every $s\in A^{k-1}$ the quantities $$|u|_s-\sum_{a\in A}|u|_{as},
 \qquad
 |u|_s-\sum_{a\in A}|u|_{sa}$$ are the indicators that $s$ is, respectively, the prefix or suffix. For $k=1$ the common empty ends suffice.

Fix $v$ of length at most $k$. Its count in $r$ consecutive full blocks equals $r$ times a fixed internal count plus $r-1$ times a fixed crossing count. Indeed an occurrence can cross only one join, and the common ends determine those crossings. A length-$n$ factor, $n\ge2L_k$, contains either $\lfloor n/L_k\rfloor$ or one fewer complete aligned blocks. All other occurrences lie in, or cross into, the at most two partial end blocks, contributing at most $2L_k+2k$. Hence the range of $v$-counts is bounded independently of $n$. The finitely many smaller lengths do not affect boundedness. This proves factor balance and, by construction, $k$-abelian periodicity for every $k$.

For each $j$, the lower bound $p_w(L_j)\ge |D_j|$ follows from actual occurrence of every block. In the other direction, a factor starts at one of $L_j$ offsets and meets at most $\lceil n/L_j\rceil+1$ blocks. Thus $$p_w(n)\le L_j\,|D_j|^{\,\lceil n/L_j\rceil+1}.$$ It follows that $h(w)\le(\log|D_j|)/L_j$ for every $j$, and that $h(w)\ge\limsup_j(\log|D_j|)/L_j$ by convergence along $L_j$. These dictionary rates tend to $h$, proving equality.

A periodic word using all letters gives $h=0$. To exclude $\log m$, take $n$ such that $n+1>\sup_Np_w^{(1)}(N)$. If every length-$n$ word occurred, the words $a^i b^{n-i}$ for two distinct letters, $0\le i\le n$, would already give $n+1$ abelian classes. So $p_w(n)\le m^n-1$, which by submultiplicativity gives $h(w)<\log m$. The unary case has only entropy zero.

# Related Work

Espinoza, Popoli and Stipulanti (Espinoza, Popoli, and Stipulanti 2026, Theorem 1.5 in the PDF, Theorem 1.4 in HTML, and §7) construct a factor-balanced Toeplitz word with some positive entropy. Their nested common-prefix construction is a direct antecedent. Here a polynomial count-vector pigeonhole and a prescribed dictionary size at each stage give every rate, and the upper bound rules out the full-shift rate on a fixed alphabet. No balance constant uniform over pattern lengths is claimed. An earlier equal-multiplicity library/Stirling proof of this same entropy spectrum appears in [Note 442, Theorem 2](https://mathnotslop.github.io/notes/fields-abelian-complexity/). This note uses a distinct common-prefix count-vector pigeonhole argument; both concern the same second 2013 Fields question, with the 2026 formulation treated as a restatement. The first Fields question was already answered by [Cassaigne–Karhumäki–Saarela (2017), Theorems 6.1–6.2 and Corollary 6.3](https://amsaar.gitlab.io/articles/cakasa17ejc.pdf#page=10).

# AI Usage

OpenAI Dot developed the count-vector partition and dictionary-size induction, proved the matching entropy bounds, and checked the two formulations against the cited sources. The proof uses no computational verification.

# AI Reviewers

A separate OpenAI Dot review checked the block induction, the boundary-count identities, the exact entropy squeeze and the fixed-alphabet exclusion against the original questions. A further independent OpenAI Dot review compared Note 442 and confirmed the exact CKS priority and distinct entropy proofs.





Cassaigne, Julien, Juhani Karhumäki, and Aleksi Saarela. 2017. “On Growth and Fluctuation of $k$-Abelian Complexity.” *European Journal of Combinatorics* 65: 92–105. <https://doi.org/10.1016/j.ejc.2017.05.006>.





Espinoza, Bastián, Pierre Popoli, and Manon Stipulanti. 2026. “Factor-Balancedness, Linear Recurrence, and Factor Complexity.” <https://doi.org/10.48550/arXiv.2602.03746>.





Karhumäki, Juhani, Aleksi Saarela, and Luca Q. Zamboni. 2013. “$k$-Abelian Complexity of $(k-1)$-Abelian Periodic Words.” Section 15 of the open problems list, Fields Institute Workshop on Challenges in Combinatorics on Words. <https://www.fields.utoronto.ca/programs/scientific/12-13/words/OpenProblemList.pdf#page=8>.




