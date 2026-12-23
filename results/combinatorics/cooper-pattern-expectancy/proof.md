# Original questions

For patterns $\sigma,\tau$ and a host $\pi$, let $N_\sigma(\pi)$ be the number of subsequences with relative order $\sigma$. The *expectancy* of $\sigma$ is the mean of this count over the uniform law on the permutations of $[n]$ avoiding $\tau$, when this class is nonempty.

> *Question 2.* If a monotone pattern of length $k$ has an extreme expectancy among the $k$-patterns, must the reverse monotone pattern attain the other extreme?
>
> *Question 3.* If one pattern has strictly greater expectancy than another of the same length at host size $n$, must that inequality still hold at size $n+1$ for the same $\tau$? *Joshua Cooper’s 2010 question list, presented by Hannah Kolb at REGS 2011 (Cooper 2010).*

# 1. The opposite monotone extreme need not occur

Let $\iota_j=12\cdots j$, let $\oplus$ and $\ominus$ denote direct and skew sums, and fix any $q\ge3$. Take $$\tau=\iota_q\oplus(\iota_{19q}\ominus\iota_{19q})\oplus\iota_q,
 \qquad m=40q,\qquad n=m+1.$$ Only pairs from different middle blocks are inversions. Hence the triple totals of $\tau$ are $$\begin{array}{c|c}
\text{pattern} & N_\sigma(\tau)\\ \hline
123 & 2\binom{21q}{3}-\binom{2q}{3}\\
132,\ 213 & 361q^3\ \text{each}\\
231,\ 312 & 19q\binom{19q}{2}\ \text{each}\\
321 & 0 .
\end{array}$$ Indeed, an increasing triple omits at least one middle block. A middle-block inversion with a left or right outer entry yields $132$ or $213$, respectively; a choice of two entries from one middle block and one from the other gives $231$ or $312$.

Every $\pi\in S_n$ containing $\tau$ has a copy obtained by omitting one position. The triples involving that extra position contribute at most $\binom m2$ to each count. For $q\ge3$, each nonzero count in the table is at least $361q^3>\binom m2$; also $$N_{231}(\tau)-N_{123}(\tau)
 =N_{312}(\tau)-N_{123}(\tau)
 =\frac{2063q^3+1551q^2-80q}{6}>\binom m2.$$ Thus in every such $\pi$, $321$ is strictly less frequent than every other triple, and both $231$ and $312$ are more frequent than $123$. There is at least one such host. In $S_n$ itself, the summed count of every triple is the same, namely $n!\binom n3/6$. Subtract the counts over the hosts containing $\tau$. In the avoiders, $321$ is the unique maximizer, while $123$ is not a minimizer. Every triple $\sigma$ appears in at least one avoider: the direct sum of $\sigma$ and the decreasing permutation of length $n-3$ has longest increasing subsequence of length at most four, whereas $\tau$ has one of length $21q$.

# 2. The first possible strict comparison to fail

The following are exact *summed* triple counts; dividing each row by its avoider count gives the expectancy. $$\begin{array}{cc|r|rrrrrr}
\tau & n & \#\text{avoiders} &123&132&213&231&312&321\\ \hline
12543&6&694&2266&2178&2358&2363&2363&2352\\
12543&7&4582&25671&23998&27513&27695&27695&27798\\
1432&7&2761&17159&9405&18426&17433&17433&16779\\
1432&8&15767&154888&78320&171556&159570&159570&159048
\end{array}$$ For $\tau=12543$ the comparison between $213$ and $321$ strictly reverses. For $\tau=1432$ the two monotone triples themselves strictly reverse.

Here is the finite enumeration underlying the table and the minimality claim. For each host $p\in S_N$, enumerate the $k$-subsets of its positions and standardize the subsequences by replacing each entry with its rank among the chosen entries. Let $M_k(p)$ be the resulting multiset. The row indexed by $(N,\tau,k)$ is the sum of the multiplicity vectors of $M_k(p)$ over all hosts with $\tau\notin M_{|\tau|}(p)$. The accompanying verifier implements just this integer recurrence. It checks every $(|\tau|,k)$ with $2\le |\tau|,k\le n$ and every ordered pair of length-$k$ patterns for $n=2,3,4,5$: whenever the first entry exceeds the second at $n$, it still exceeds it at $n+1$. For $k>n$ both counts at $n$ are zero; for $|\tau|>n$ the host class at $n$ is all of $S_n$, so its counts are equal. Length one gives either no distinct patterns or an empty avoiding class. This exhausts every smaller starting host length, including a possible earlier loss of strictness to a tie. The monotone-triple example also has shortest possible forbidden length for such a strict reversal: at length at most two no reversal can occur, for $\tau=123$ or $321$ one count vanishes, and the other length-three forbidden patterns reduce to $132$ by diagram symmetries preserving the pair of monotone patterns. Bóna’s fixed ordering (Bóna 2010) applies there.

# Related work and scope

Bóna (Bóna 2010) establishes the monotone extrema for patterns compatible with avoidance of $132$. Homberger (Homberger 2012) computes triple counts for $123$-avoidance. Chua and Sankar (Chua and Sankar 2014) classify equipopularity for $132$-avoiding patterns. The counterexamples above keep the observed patterns shorter than the forbidden pattern. They answer Questions 2 and 3 and do not classify all forbidden patterns or address the asymptotic independence question.

# AI Usage

OpenAI Dot constructed the guarded four-block family, proved its strict count inequalities by subtracting containing hosts, and generated exact finite counterexamples and their verifier.

# AI Reviewers

A separate OpenAI Dot research agent checked the original questions, the analytic block counts and inequalities, and independently replayed the four finite rows and exhaustive smaller-host check.





Bóna, Miklós. 2010. “The Absence of a Pattern and the Occurrences of Another.” *Discrete Mathematics and Theoretical Computer Science* 12 (2): 89–102. <https://doi.org/10.46298/dmtcs.496>.





Chua, Lynn, and Krishanu Roy Sankar. 2014. “Equipopularity Classes of 132-Avoiding Permutations.” *The Electronic Journal of Combinatorics* 21 (1): P1.59. <https://doi.org/10.37236/3675>.





Cooper, Joshua. 2010. “Expectancy of $\sigma$ in $\tau$-Avoiding Permutations.” <https://www.dwest.web.illinois.edu/regs/pattperm.html>.





Homberger, Cheyne. 2012. “Expected Patterns in Permutation Classes.” *The Electronic Journal of Combinatorics* 19 (3): P43. <https://arxiv.org/abs/1206.0320>.




