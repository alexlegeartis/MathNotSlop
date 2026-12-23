# Original question

A family $\mathcal F\subseteq 2^X$ is $t$-separable if there is a $t$-element set $T\subseteq X$ such that for every ordered pair of distinct $x,y\in T$ some member of $\mathcal F$ contains $x$ and not $y$. Let $s(n,t)$ be the smallest size guaranteeing $t$-separability when $|X|=n$. Frankl and Pach gave upper and lower bounds and explicitly asked to close the gap:

> It would be interesting to close the gaps between the lower and upper bounds in Theorems 2 and 6. *Frankl and Pach, Section 4, p. 10 of the 2020 preprint (Frankl and Pach 2020); journal publication (Frankl and Pach 2021).*

We address the separability threshold of Theorem 6, not the shattered-matching question of Theorem 2.



**Theorem 1**. *Let $n\ge t\ge2$ and write $n=ar+b$, where $r=t-1$ and $0\le b<r$. Then $$s(n,t)=1+(a+1)^{r-b}(a+2)^b .$$ Up to relabeling, the non-$t$-separable families of maximum size are precisely the products of full subset chains on partitions of the ground set into $r$ blocks of sizes $a$ and $a+1$.*





*Proof.* For each $x\in X$ put $A_x=\{F\in\mathcal F:x\in F\}$. Identify coordinates with identical supports: all members of $\mathcal F$ have constant membership within each such class, so this does not change $|\mathcal F|$. On the resulting $m\le n$ distinct supports use the partial order of inclusion. Separating $x$ from $y$ requires $A_x\not\subseteq A_y$, and separating $y$ from $x$ requires the reverse noncontainment. Thus a $t$-separable set is exactly a $t$-element antichain of the support order.

If $\mathcal F$ is not $t$-separable, this order has width at most $r$. By Dilworth’s theorem, partition it into at most $r$ chains, adding empty chains if necessary. Let their lengths be $d_1,\ldots,d_r$. Each member of $\mathcal F$ defines an up-set of this order: if it contains $x$ and $A_x\subseteq A_y$, it also contains $y$. It therefore meets each chain in an upper segment and $$|\mathcal F|\le \prod_{i=1}^{r}(d_i+1),
 \qquad \sum_{i=1}^{r}d_i=m\le n .$$ If $m<n$, increasing a length strictly increases this product. At total $n$, if $d_i\ge d_j+2$, transferring one unit from $d_i$ to $d_j$ increases it: the change in the paired product is $d_i-d_j-1>0$. Hence the bound is maximized at the stated balanced lengths, with value $(a+1)^{r-b}(a+2)^b$.

Conversely, take $r$ disjoint ordered blocks of balanced sizes and form all unions of upper segments, one from each block. This is the construction of Frankl and Pach (Frankl and Pach 2020, Lemma 10 and Corollary 11). Two coordinates on the same block cannot be separated in both directions, so no $t$-set is separable. The count attains the upper bound.

Finally, equality in the bound forces $m=n$, balanced lengths, and the realization of every upper-segment combination. If two elements $x<y$ belonged to different chains, the product would allow a member containing $x$ but not $y$, contrary to support inclusion. Thus there are no relations between distinct chains, and the family is exactly one of the indicated products. ◻



# Related work

Frankl and Pach already gave the lower construction and obtained asymptotically matching estimates for $2\le t\le5$ (Frankl and Pach 2021). The upper bound above instead applies the ordinary Dilworth theorem to the coordinate incidence order, giving an exact answer and equality cases for every $n,t$. It uses no information about the shattered matchings examined elsewhere in their paper.

# AI Usage

OpenAI Dot identified the coordinate incidence order, derived the Dilworth upper bound and equality classification, and compared the result with the original lower construction and later literature.

# AI Reviewers

An independent OpenAI review checked the exact original scope, the collapse of identical supports, the chain product bound and optimization, and the exclusion of cross-chain comparisons at equality.





Frankl, Peter, and János Pach. 2020. “Shattered Matchings in Intersecting Hypergraphs.” <https://arxiv.org/abs/2005.04880v1>.





———. 2021. “Shattered Matchings in Intersecting Hypergraphs.” *Moscow Journal of Combinatorics and Number Theory* 10 (1): 49–59. <https://doi.org/10.2140/moscow.2021.10.49>.




