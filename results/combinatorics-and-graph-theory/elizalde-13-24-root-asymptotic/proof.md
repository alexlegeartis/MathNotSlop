# The question {#the-question .unnumbered}

In the closing section of his 2005 preprint, Elizalde [@elizalde2006 Section 7, p. 13 of the preprint] wrote: "The other solid line in the plot corresponds to the pattern 13-24, for which we do not know the asymptotic behavior either." He [@he2026sharp, Theorem 1] determined its precise normalized root growth on 20 December 2026, before the original date of this note. We retain an alternative derivation. This is not the problem for $12\!-\!34$ or $1\!-\!23\!-\!4$, and makes no claim about the other patterns discussed there.

Let $A_n$ count permutations of \[n\] with no two adjacent ascents $x_i<x_{i+1}$ and $x_j<x_{j+1}$ at $i+1<j$ such that $x_i<x_j<x_{i+1}<x_{j+1}$. Then

::: theorem
$$\begin{gathered}
 \log A_n=n\log n-n\log\log n+(\log2-1)n+O(n\log\log n/\log n),\\
 \lim_{n\to\infty}\frac{\log n}{n} A_n^{1/n}=\frac2e.
\end{gathered}$$
:::

# Bounds for two rank orders {#bounds-for-two-rank-orders .unnumbered}

Let $g(d)$ be the probability that two independent uniform permutations $\alpha,\beta\in S_d$ have no $i<j$ with both $\alpha_i<\alpha_j$ and $\beta_i<\beta_j$. This is exactly ordered weak Bruhat comparability after reversing the values of $\beta$: the condition becomes $\operatorname{Inv}(d+1-\beta)\subseteq\operatorname{Inv}(\alpha)$ (inversion inclusion corresponds to weak order after taking inverse permutations). Boretsky et al. [@boretsky2026 Theorem 1.1 and Section 2.5] established $\log g(d)=-(1/2+o(1))d\log d$ via RSK and linear extensions. Elvey Price and Park [@elveypricepark2026] give the sharper linear-term asymptotic for the corresponding random antichain probability, and He [@he2026sharp, Section 2.2] already uses the following grid upper bound. We include the elementary estimates for completeness.

For the upper bound use $d$ independent uniform triples in $[0,1]^3$, sorted by the first coordinate; the other ranks are independent, so the event in $g(d)$ says no two points strictly increase in all three coordinates. Split the cube into $k^3$ cells with $k=\lceil\sqrt d\rceil$. The occupied cells have no two cell indices strictly increasing in every coordinate. Let $D$ be their coordinatewise weak downclosure in $[k]^3$. An occupied cell cannot have its successor by $(1,1,1)$ in $D$, since that would give another occupied cell strictly above it. Thus occupied cells lie among the top cells of the diagonal strings intersecting $D$. The number of strings is $k^3-(k-1)^3\le3k^2$, by their unique boundary representatives with a coordinate equal to 1. There are at most $4^{k^2}$ possible $D$, since each of its $k$ slices is an order ideal of $[k]^2$, of which there are $\binom{2k}{k}\le4^k$. For each $D$ the allowed union of cells has volume at most $3/k$. The union bound gives $g(d)\le4^{k^2}(3/k)^d\le C^d d^{-d/2}$.

For the lower bound a uniform $\alpha$ has longest increasing subsequence $h\le 3\sqrt d+1$ with probability at least $1/2$ for large $d$. Indeed the union bound for a subsequence of length $L=\lceil3\sqrt d\rceil$ is $\binom dL/L!\le(e^2 d/L^2)^L$, with the event impossible if $L>d$. Partition its permutation poset (index and value both increasing) by longest-chain ranks into $h$ antichains of sizes $s_i$. Assign $\beta$-values decreasing by rank with arbitrary order inside a rank. There are $\prod s_i!\ge\exp(d\log(d/h)-d)$ assignments by $t!\ge(t/e)^t$ and convexity $t\log t$. Divide by $d!\le d^d$. Adjust a numerical constant for finitely many small $d$. This proves $$C^{-d} d^{-d/2}\le g(d)\le C^d d^{-d/2}\quad(d\ge1).$$

# Many disjoint specified ascents {#many-disjoint-specified-ascents .unnumbered}

The dyadic decomposition in this section and its resulting bound also appear in He [@he2026sharp, Section 2.3]; our subsequent use of them with the singleton-gap encoding is different. A uniform permutation on any number of positions is obtained by ranking iid Uniform\[0,1\] variables. Fix $d$ disjoint adjacent position pairs in left-to-right order. We bound the probability that they are all ascending and no two of the specified pairs form a $13\!-\!24$ occurrence, by $C_1^d d^{-d/2}$.

Each increasing endpoint pair has a unique least enclosing dyadic value interval whose two halves separate the endpoints, outside a null set. For a dyadic node $v$ of depth $\ell$ the probability the first endpoint is in its left half and the second is in its right half is $p_v=2^{-2\ell-2}$, with total over all nodes $1/2$. Condition on that node for every one of the $d$ labeled pairs, so all orientations are ascending. Pairs from the same node $v$ have all their lower values below all their higher values; their relative low and high orders are independent uniformly random orders, independently across disjoint groups of pairs. Therefore avoidance within that group of size $d_v$ costs probability $g(d_v)$. Cross-group restrictions are discarded for this upper bound.

Write $G(z)=\sum_{j\ge0}g(j)z^j/j!$ with $g(0)=1$. Summing assignments of labeled pairs gives the upper bound $d![z^d]\prod_v G(p_vz)$. Infinite products/coefficient sums can be interpreted by first using finitely many levels and increasing the cutoff, all coefficients nonnegative. For $z\ge0$, $$G(z)\le\sum_{j\ge0}\frac{(Cz)^j}{(j!)^{3/2}}
 \le\left(\sum_{j\ge0}\frac{((Cz)^{2/3})^j}{j!}\right)^{3/2}
 =\exp\bigl((3/2)(Cz)^{2/3}\bigr).$$ Here $j!\le j^j$, so the first inequality follows from the previous lemma. The geometric sum $\sum_v p_v^{2/3}=\sum_{\ell\ge0}2^\ell 2^{-(4\ell+4)/3}$ converges. Evaluate the product at $z=d^{3/2}$ and use $d!\le d^d$ to obtain $\exp(Kd)d^{-d/2}$, uniformly for all disjoint specified pairs.

# Singleton gap encoding and upper bound {#singleton-gap-encoding-and-upper-bound .unnumbered}

Split an avoider into its maximal increasing runs. Regard runs as blocks with mutually distinct letters and value hulls \[min,max\]. Two overlapping hulls have their relative block order preserved by any swaps of adjacent blocks with disjoint hulls. Conversely two orders with the same relative order of every overlapping pair are connected by such swaps: inductively bubble the first block of the target order forward past the disjoint blocks in its way. For a sequence of blocks, normalize by swapping adjacent blocks whose disjoint intervals are increasing left-to-right. Each swap decreases by one the number of increasing separated pairs. The only overlapping rewrite ambiguity is $I_1<I_2<I_3$ in strict interval separation, and both choices sort to the same reverse triple; disjoint swaps commute. Termination and local confluence (or induction on the decreasing measure) make the normal order unique in its swap class. It is exactly an order with a descent at every block boundary. The normal-form argument is credited to trureturing's proof [@trureturing2026] of the equivalence reposed by Beaton and Britt [@beatonbritt2026, Conjecture 6.1(2)]. The equivalence itself was proved much earlier by Kasraoui [@kasraoui2013, Corollary 1.7(c) of the preprint], by partially commutative monoids. Those equivalences do not determine the growth.

Let $m$ be the number of letters in nonsingleton runs and $r$ their number. Delete singleton blocks and take the normalized order of the remaining blocks. This preserves whether there is a forbidden pair: within-block increasing adjacent pairs are the only ascents in the normal permutation; two arcs crossing in value use overlapping block hulls and their relative order is unchanged. Thus the core is a $13\!-\!24$-avoiding permutation on its $m$ letters, with those exact $r$ nontrivial runs. Given the core and the set of its letters, each deleted singleton $x$ has to specify its relative order only with the surviving blocks whose hulls contain $x$. They form a clique of overlapping hulls, so their order is fixed by the core, and there are at most $r+1$ cuts. Singleton hulls are pairwise disjoint. These data determine all overlapping-pair orders, hence the unique full normalization. The number with parameters $m,r$ is at most $\binom nm C_{m,r}(r+1)^{n-m}$, where $C_{m,r}$ is the number of standardized cores. For $m=0$ the permutation is decreasing and unique.

For each core choose one ascending adjacent pair in every run, so there are $r$ disjoint specified pairs. Alternatively use $\lceil m/3\rceil$ disjoint pairs: a run of length $s\ge2$ has $\lfloor s/2\rfloor\ge s/3$ disjoint adjacent pairs. Either way there are at most $2^m$ choices of starting positions. By the disjoint-pair bound, for an absolute $K$ and $m\ge2$ we have both bounds $$C_{m,r}\le m^m\exp(Km-\tfrac12 r\log r),
 \qquad C_{m,r}\le m^m\exp(Km-\tfrac16 m\log m).$$ Write $b_n=n\log n-n\log\log n$. The second bound gives, for the contribution $N_{n,m,r}$, $$\log N_{n,m,r}\le n\log(m+1)-\tfrac16m\log m+Km+
 m\log(en/m).$$ If $m\ge M n/\log n$ for a fixed sufficiently large $M$, the last three terms together are at most $-\frac17 m\log n$ for large $n$, uniformly in this range. With $y=(m+1)\log n/n$, the entire bound is $b_n+n(\log y-y/7)+O(\log n)$, at most $b_n+(\log2-2)n$ for $M$ large. We may focus on $m\le M n/\log n$, where $\log\binom nm=O(n\log\log n/\log n)$. For $r\le\eta n/\log n$ (fixed $\eta>0$ sufficiently small as a function of $M$), use $m\log m\le Mn$ and $(n-m)\log(r+1)\le n\log(r+1)$. The bound is $b_n+n(\log(\eta+o(1))+M)+o(n)$, again at most $b_n+(\log2-2)n$.

In the remaining range $\eta n/\log n<r\le m/2\le M n/(2\log n)$, we have $m^m\le(r+1)^m e^{O(m)}$. By the first bound, uniformly with $x=r\log n/n$ in a fixed compact interval, $$\begin{aligned}
 \log N_{n,m,r}&\le n\log(r+1)-\tfrac12r\log r+
 O(n\log\log n/\log n)\\
 &=b_n+n(\log x-x/2)+O(n\log\log n/\log n).
\end{aligned}$$ The maximum of $\log x-x/2$ is $\log2-1$, at $x=2$. Sum over at most $(n+1)^2$ choices; resulting $O(\log n)$ is absorbed. This proves the theorem's upper bound.

# Matching lower bound {#matching-lower-bound .unnumbered}

For $r=\lfloor2n/\log n\rfloor$, use the $r$ smallest and $r$ largest values for $r$ ordered adjacent ascending pairs, one low and one high in each. The remaining $n-2r$ middle values can independently go in any of the $r+1$ gaps, in decreasing order within a gap. All boundaries and within-gap pairs are descents, so the only ascents are the prescribed low-to-high pairs. A forbidden occurrence is exactly a pair of pair-indices where both low and high relative ranks increase. Thus the construction counts $(r!)^2g(r)(r+1)^{n-2r}$ distinct avoiders. The lower bound for $g(r)$ and Stirling yield $$\log A_n\ge n\log r-\tfrac12 r\log r-O(r+n/r)
 =b_n+(\log2-1)n-O(n\log\log n/\log n).$$ This completes the asymptotic.


# Related work and attribution

He [@he2026sharp, Theorem 1] proves precisely the same estimate, with the same $O(n\log\log n/\log n)$ remainder after Stirling's formula, for the avoidance proportion depicted in Elizalde's Figure 3. His proof and ours share the three-dimensional grid antichain estimate, the dyadic grouping of endpoints, the leading optimization and a lower construction using isolated ascents. The difference is in controlling longer increasing runs: He uses an obstruction involving four common value bins to bound their interiors, whereas this note deletes singleton runs and encodes their insertion by cuts in a uniquely normalized block order. The proof here is therefore retained as an alternative derivation, not as the first resolution. He's simultaneous broader preprint [@he2026factorial] studies factorial-normalized growth for arbitrary vincular patterns and also implies the coarser growth scale for $13\!-\!24$. Both were published on 20 December 2026, before this note's original public date of 24 December.

Loevseth [@loevseth2026], published on 26 December 2026, credits He for the sharp constant and gives a short proof of the coarser growth order. His new results concern fixed-descent enumeration via Davenport–Schinzel sequences and differential transcendence; we make no such claims. Kasraoui's earlier equivalence also transfers the sharp estimate to $24\!-\!13$.

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent derived the displayed argument before the earlier He preprints were identified, including the singleton-gap count. OpenAI Dot prepared the note and later corrected its attribution.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent coordinating OpenAI Dot review checked the exact original passage, the grid and rank arguments, the dyadic product, the run encoding, and both quantitative bounds. No formal proof-assistant verification is claimed.

#### Part of SLOP.

