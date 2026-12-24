# Questions and notation

The exterior of $\pi\in S_n$ is the longest proper prefix whose standardization equals that of the suffix of the same length. Write $E(\pi)$ for its length and set $E=0$ on $S_1$. Elizalde and McNamara (Elizalde and McNamara 2018, sec. 6) ask for the whole exterior-length table (Problem 6.3), its limiting mean (6.6), and its limiting law (6.7). Section 6.1 also asks about the residue $2\bmod4$ in the exterior-length-two column. Section 6.3 separately asks whether the number of no-carrier permutations is divisible by four. In their terminology, a permutation has no carrier precisely when the standardized exterior occurs in its interior, obtained by deleting both end positions. The questions occur in the 2015 preprint; the 2016 conference version renumbers the three numbered questions 6.2, 6.5 and 6.6. We do not give the full no-carrier enumeration requested by Problem 6.8.

# Every entry of the finite table

Let $A(n,k)=|\{\pi\in S_n:E(\pi)=k\}|$. For $1\le m<n$ and $\sigma\in S_m$, let $w(n,m;\sigma)$ count the permutations whose two length-$m$ ends both standardize to $\sigma$. If $2m\le n$, independence of two disjoint rankings gives $w=n!/(m!)^2$.

For $2m>n$, put $d=n-m$ and $r=m-d$. The two total orders prescribed on the positions $1,\ldots,m$ and $d+1,\ldots,n$ must agree on their $r$ shared positions. This is exactly the condition that $\sigma$ has a length-$r$ bifix, meaning a prefix and suffix of that length with the same standardization. If they disagree, $w=0$. Otherwise, read the shared positions in their common increasing-value order. In each of its $r+1$ gaps, let $a_j,b_j$ be the numbers of left-only and right-only positions, respectively. The positions in each of the two lists have prescribed order; different gaps are separated by fixed shared positions. The only choices are the interleavings within a gap, so $$w(n,m;\sigma)=\prod_{j=0}^r\binom{a_j+b_j}{a_j}.$$ Every resulting total order gives exactly one permutation, by assigning the values $1,\ldots,n$ in that order.

If $\pi$ has a length-$m$ bifix with standardization $\sigma$, its bifixes of lengths $j<m$ are exactly the proper bifixes of $\sigma$. Thus for a permutation having a length-$k$ bifix, the cases in which some longer bifix exists partition according to the *first* such length $m>k$: it occurs exactly when the length-$m$ ends agree with some $\sigma$ having $E(\sigma)=k$. We obtain the triangular formula $$\boxed{A(n,k)=\sum_{\sigma\in S_k}w(n,k;\sigma)
      -\sum_{m=k+1}^{n-1}\ \sum_{\substack{\sigma\in S_m\\E(\sigma)=k}}w(n,m;\sigma).}$$ For $m\le n/2$, the inner sum is $n!A(m,k)/(m!)^2$. For larger $m$, enumerate only the eligible length-$m$ bifixes, adding their weights to the $m$-column and subtracting them from the column indexed by their own exterior.

#### Evaluation time.

Let $W(s,d)$ be the permutations of length $s$ with bifix length $s-d$. For $s\le2d$ it suffices to test all $s!$ permutations. Otherwise the same shared-chain shuffle lifts $W(s-d,d)$ to $W(s,d)$ without repetition, since the end pattern and the gap shuffles are determined by the output. For $W(n-d,d)$ with $d<n/2$, the terminal size after repeated subtraction of $d$ is at most $2n/3$: use $2d$ if $d\le n/3$ and $n-d$ otherwise. At a nonterminal size $s$, the positions $i$ linked to $i+d$ form paths by residue class. Each path with $\ell\ge2$ vertices contains $\lfloor\ell/2\rfloor\ge\ell/3$ disjoint such edges. The two disjoint position sets obtained from a matching of $\lfloor s/3\rfloor$ edges must have identical orders under shift, an event of probability $1/\lfloor s/3\rfloor!$ in a uniform permutation. Therefore $$|W(s,d)|\le s!/\lfloor s/3\rfloor!.$$ Generation costs polynomial work per object and per recursion level; there are polynomially many lists and the integers used have $O(n\log n)$ bits. Stirling’s formula gives the stated $\exp(\tfrac23n\log n+O(n))$ time through length $n$.

# Exact limiting law and mean

Take independent i.i.d. continuous uniform streams $L_1,L_2,\ldots$ and $R_1,R_2,\ldots$. Let $B_m$ be agreement of the standardizations of $L_1\cdots L_m$ and $R_m\cdots R_1$. Then $\Pr(B_m)=1/m!$, and conditional on $B_m$ the common pattern $\sigma$ is uniform on $S_m$. For $M_t=\max(\{m\le t:B_m\}\cup\{0\})$, the random variable $M=\sup_t M_t$ is finite almost surely. Earlier matches on $B_m$ are precisely the proper bifixes of $\sigma$, just as in the finite calculation. The first-larger-bifix partition gives the law; $M_t-M_{t-1}=t-E(\sigma)$ on $B_t$ and zero elsewhere gives the mean: $$\boxed{\Pr(M=k)=\frac1{k!}-\sum_{m>k}\frac{A(m,k)}{(m!)^2}\quad(k\ge1),}
 \qquad
 \boxed{\mathbb E M=\sum_{m\ge1}\frac1{m!}
 \left(m-\frac1{m!}\sum_{j<m}jA(m,j)\right).}$$ Here $A(1,0)=1$. No independence between different events $B_m$ is needed. The errors on truncating at $K$ are at most $$\sum_{m>K}\frac1{m!}\le\frac{K+2}{(K+1)(K+1)!},
 \qquad
 \sum_{m>K}\frac m{m!}\le\frac{K+1}{K\,K!},$$ respectively. In particular every displayed probability is positive. At $K=14$ the exact mean truncation is $$\frac{14536544190167095622738}{7600054456551997440000}.$$ Combining it with the tail bound yields the stated certified interval.

To prove convergence from a uniform $n$-permutation, let $h=\lfloor n/2\rfloor$. Standardize the concatenation of the first $h$ left labels, an independent middle label if $n$ is odd, and the first $h$ right labels in reverse order. Matches of lengths at most $h$ give $M_h$ exactly. A longer proper bifix has probability at most $1/\lfloor n/3\rfloor!$ by the matching argument above, now applied directly at size $n$. Hence its union probability is at most $n/\lfloor n/3\rfloor!$. Together with $\Pr(M\ne M_h)\le\sum_{m>h}1/m!$, this proves total variation convergence. The same discrepancy for the finite mean is at most $n^2/\lfloor n/3\rfloor!$; monotone convergence and the finite mean series establish convergence of means.

# The two congruences fail first at 12

Reversal and complement are commuting fixed-point-free involutions on $S_n$ for $n\ge3$. Each family at issue is invariant, since reversal/complement consistently transform the end patterns and the interior patterns. Every orbit has size four except those consisting of permutations fixed by reverse-complement; such orbits have size two. Thus each count modulo four is the count of its reverse-complement-fixed members modulo four.

A fixed permutation satisfies $\pi_i+\pi_{n+1-i}=n+1$. List the value-pairs $\{a,n+1-a\}$ in any order for the first half, choose an orientation for each, and recover the second half; the odd center is forced. There are only $2^{\lfloor n/2\rfloor}\lfloor n/2\rfloor!$ cases. Check the exterior by comparing pairs of entries; to test no carrier, compare its pattern with each length-$E(\pi)$ window lying wholly inside the interior. The companion exact checker gives $$\begin{array}{c|rrrrrrrrrr}
 n&3&4&5&6&7&8&9&10&11&12\\ \hline
 E=2 &2&6&6&22&18&142&142&1290&1274&15312\\
 \text{no carrier}&0&0&0&12&8&128&172&1428&1656&19674
\end{array}$$ for the fixed permutations. Thus length 12 gives residues 0 and 2 rather than 2 and 0, respectively; all earlier nontrivial lengths agree with the suggestions. Independently the finite table recurrence gives $A(12,2)=202310784$. The checker uses integer comparisons and exact BigInt arithmetic, independently compares the table with enumeration through $n=8$, and tests the rational mean interval.

# Relation to prior work

Bóna (Bóna 2011) already uses the shortest proper bifix for the first-column recurrence and bounds its limiting mass. Pan and Remmel (Pan and Remmel 2016, sec. 3) give an implicit minimal-overlap count, including the permutation case. The finite identity here extends the shortest-bifix subtraction simultaneously to every exterior length, using the prescribed-order merge for all overlaps. Kirgizov and Nurligareev (Kirgizov and Nurligareev 2025) consider a stricter self-overlap that also requires invariant value intervals, a different condition.

# AI Usage

OpenAI Dot identified and cross-checked the exact source questions, derived the overlap recurrence and limiting formulas, and implemented and executed the exact table, mean and congruence checker.

# AI Reviewers

An independent OpenAI agent checked the original scope, positional shuffle and complexity estimates, limiting coupling and orbit argument, and independently replayed the BigInt checker and its exact certificates. No Lean formalization is claimed.

## References

Bóna, Miklós. 2011. “Non-Overlapping Permutation Patterns.” *Pure Mathematics and Applications* 22 (2): 99–105. <https://people.clas.ufl.edu/bona/files/newno.pdf>.

Elizalde, Sergi, and Peter R. W. McNamara. 2018. “The Structure of the Consecutive Pattern Poset.” *International Mathematics Research Notices*, no. 7: 2099–2134. <https://doi.org/10.1093/imrn/rnw293>.

Kirgizov, Sergey, and Khaydar Nurligareev. 2025. “Asymptotics of Self-Overlapping Permutations.” *Discrete Mathematics* 348 (5): 114400. <https://doi.org/10.1016/j.disc.2025.114400>.

Pan, Ran, and Jeffrey B. Remmel. 2016. “Asymptotics for Minimal Overlapping Patterns for Generalized Euler Permutations, Standard Tableaux of Rectangular Shape, and Column Strict Arrays.” *Discrete Mathematics and Theoretical Computer Science* 18 (2). <https://doi.org/10.46298/dmtcs.1315>.

