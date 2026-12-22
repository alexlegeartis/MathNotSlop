# The question

Let $f(r,k;n)$ be the maximum, over families $\mathcal F\subseteq 2^{[n]}$, of the number of $r$-colourings without a monochromatic strict inclusion chain of length $k$. Write $B=\binom{n}{\lfloor n/2\rfloor}$ and $R=r(k-1)$. Das, Glebov, Sudakov and Tran (Das et al. 2019, Question 5.3) ask whether their upper bound can be improved when three does not divide $R$. They propose the log-asymptotic bases $4\cdot3^{(R-4)/3}$ and $2\cdot3^{(R-2)/3}$ when $R\equiv1$ and $2\pmod3$, respectively. Their paper already establishes the divisible-by-three case.

For an integer $m\ge0$, let $P(m)$ be the largest product of positive integers with sum at most $m$, including the empty product. For $m\ge2$ the formulas are $P(3q)=3^q$, $P(3q+1)=4\cdot3^{q-1}$, and $P(3q+2)=2\cdot3^q$. Indeed, one can avoid ones, split parts at least five, replace four by two twos, and replace any three twos by two threes. Also $P(m+1)\le2P(m)$: reduce one part at least two by one, losing at most a factor of two; if there is no such part the product is one.



**Theorem 1**. *For fixed $r\ge3$ and $k\ge2$, $$\lim_{n\to\infty}\frac{\log f(r,k;n)}{\binom{n}{\lfloor n/2\rfloor}}
   =\log P\bigl(r(k-1)\bigr).$$*





*Proof.* Delete the sets outside ranks $[n/4,3n/4]$. There are $o(B)$ such sets by the binomial tail bound, so their colours contribute at most $\exp(o(B))$. Let $U$ denote the remaining universe. Each colour class without a $k$-chain splits into $k-1$ antichains by the length of a longest chain in that class ending at a given member. Assign each coloured set to one of $R$ antichain indices, with $k-1$ fixed indices per colour.

*Fingerprints.* Put $D=\lceil n^{3/4}\rceil$. Given an antichain $I$ in the strict comparability graph on $U$, repeatedly choose a vertex of largest current degree, with a fixed tie-breaking order, while that degree exceeds $D$. If the chosen vertex belongs to $I$, record it in $S$ and delete it and its neighbours; otherwise delete only that vertex. The surviving graph on $W$ has maximum degree at most $D$, with $I\subseteq S\cup W$. The set $S$ determines the replay and hence $W$. Every recording uses more than $D$ deletions, so $|S|\le |U|/(D+1)=O(Bn^{-1/4})$. The number of fingerprints is $\exp(O(Bn^{-1/4}\log n))=\exp(o(B))$, by the partial binomial-sum bound and $2^n=O(B\sqrt n)$.

*A capacity bound on each chain.* Choose a symmetric-chain decomposition and permute the coordinates uniformly at random. Such a decomposition exists by induction: replace an old chain $A_a\subset\cdots\subset A_{n-a}$ by that chain with $A_{n-a}\cup\{n+1\}$ appended and the chain $A_a\cup\{n+1\}\subset\cdots\subset A_{n-a-1}\cup\{n+1\}$ if nonempty. Every chain meets rank $\lfloor n/2\rfloor$ once, so there are $B$ chains.

For $A\subsetneq A'$ in $U$ of ranks $a<b$, the probability of sharing a chain is at most $\binom{n-a}{b-a}^{-1}\le4/n$. All $b$-element supersets of $A$ have the same probability by invariance under the stabilizer of $A$, and at most one lies on its chain. The binomial coefficient is at least $n-a$ since $1\le b-a<n-a$ in the retained ranks for sufficiently large $n$. Write $p_C(W)=\binom{|W\cap C|}{2}$. For a remainder $W$, $$\mathbb E\sum_C p_C(W)\le(4/n)|W|D/2,\qquad
 |W|\le B+\sum_C p_C(W).$$ The latter inequality uses $m\le1+\binom{m}{2}$ on each chain. Thus $|W|\le B/(1-2D/n)=O(B)$ and $\mathbb E\sum_Cp_C(W)=o(B)$ uniformly over all remainders.

Fix a tuple of $R$ fingerprints $S_j$ with remainders $W_j$. Remove all fingerprint vertices from the retained family, leaving $\mathcal F'$. This costs another factor $\exp(o(B))$. For $A\in\mathcal F'$, write $t(A)=|\{j:A\in W_j\}|$. Each admissible colour for $A$ requires one such index, so the tuple contributes at most $\exp(o(B))\prod_{A\in\mathcal F'}t(A)$ colourings. If a $t(A)$ vanishes there are no such colourings. Otherwise choose a decomposition with $\sum_C\sum_j p_C(W_j)=o(B)$, possible by averaging for the fixed tuple. On each chain $C$, $$\sum_{A\in C\cap\mathcal F'}t(A)\le R+\sum_j p_C(W_j).$$ The integer product on this chain is therefore at most $P(R)2^{\sum_jp_C(W_j)}$. Multiplying over all chains and summing over the $\exp(o(B))$ tuples yields $f(r,k;n)\le P(R)^B\exp(o(B))$.

For the matching lower bound, take an optimal partition of $R$ into parts $s_i\in\{2,3\}$. Assign each part to a different central level. Split the list $1,\ldots,r$, repeated $k-1$ times, into consecutive blocks of lengths $s_i$. Every block has distinct colours because its length is at most $r$. Permit at each set exactly the colours assigned to its level. A colour appears on only $k-1$ levels, so all independent choices avoid monochromatic $k$-chains. Each chosen level has size $(1+o(1))B$, giving the claimed lower bound. ◻



# Scope and related work

This gives the proposed upper bounds for every fixed $\varepsilon>0$ and all sufficiently large $n$, as well as the matching logarithmic rate. It does not identify an exact maximizing family at finite $n$ and does not answer Questions 5.1 or 5.2 of (Das et al. 2019). The original authors used containers and a global membership bound. Applying the membership bound on individual symmetric chains instead retains the integer constraint.

# AI Usage

ChatGPT developed the proof by combining antichain fingerprints with a randomly permuted symmetric-chain decomposition and drafted the note.

# AI Reviewers

An independent ChatGPT review verified the exact question, the same-chain probability, the fingerprint count and replay, the integer product argument and the lower construction. It also checked targeted recent literature and Left to Solve for matching results.





Das, Shagnik, Roman Glebov, Benny Sudakov, and Tuan Tran. 2019. “Colouring Set Families Without Monochromatic $k$-Chains.” *Journal of Combinatorial Theory, Series A* 168: 84–119. <https://doi.org/10.1016/j.jcta.2019.05.014>.




