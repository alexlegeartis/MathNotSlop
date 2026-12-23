# Original question

Diameter is the largest symmetric-difference size of two family members. Wagner (Wagner 2020, sec. 3.1, p. 7 of the preprint) takes all $r$-sets and all $(r+1)$-sets containing one fixed point, where the odd diameter bound is $d=2r+1$. He says:

> it is plausible that for $n\ge n_0(d)$ this is the best one can do to avoid 3-chains.

His examples also show why the sufficiently-large-$n$ condition matters.

# Exact bound

Let $r\ge1$, $\ell\ge2$ and $n\ge8(r+2)^2$. The maximum cardinality of a family in $2^{[n]}$ of diameter at most $2r+1$ containing no chain of $\ell+1$ distinct members is $$\binom{n-1}{r}+\sum_{j=0}^{\ell-2}\binom n{r-j},$$ with binomial coefficients of negative lower index set to zero. The three-member chain case is $\ell=2$.

For equality, take the indicated full ranks below the top rank and all $(r+1)$-sets containing a fixed point. There are at most $\ell$ ranks. Two top sets intersect, and every other pair has sum of sizes at most $2r+1$; the diameter condition follows.

## Localization

A double ball of radius $r$ is the union of two Hamming balls whose centers differ in one coordinate. Frankl’s stability theorem (Frankl 2017, Theorem 1, Eq. (10)) bounds the size of any family of diameter at most $2r+1$ lying in no double ball by $$2\sum_{j=0}^{r}\binom{n-1}{j}-\binom{n-r-2}{r}+1.$$ Write $B=\binom{n-1}{r}$, $T=\sum_{j<r}\binom{n-1}{j}$ and $D=\binom{n-r-2}{r}$. For $q=r/(n-r)\le1/8$, successive binomial ratios give $T/B\le q/(1-q)\le1/7$. Also $$\frac D B=\prod_{j=0}^{r-1}\left(1-\frac{r+1}{n-1-j}\right)
   \ge 1-\frac{r(r+1)}{n-r}\ge\frac34.$$ Thus $D-2T>1$, making Frankl’s bound strictly smaller than $2B$. The displayed construction has at least $2B$ members, so an extremizer is contained in a double ball.

## Chains inside a double ball

Let $x$ be the free coordinate of the double ball, and write $A$ for the common center restricted to $[n]\setminus\{x\}$. Taking complements if necessary reverses every inclusion and allows us to assume $|A|=a\le(n-1)/2$. Put $b=n-1-a$, so $b\ge3r$. Fix the intersection $U$ of a member with $A$. With $i=|A\setminus U|$, the remaining positions consist of up to $m=r-i$ elements from $b$ coordinates, along with an optional $x$. For each $i\le r$ there are $\binom ai$ such fibers.

There is a random chain with uniform marginal on each of the $m+2$ ranks of this fiber. Start at its top with $V\cup\{x\}$, where $V$ is a uniform $m$-set from the $b$ coordinates. Delete $x$ with probability $\binom bm/\binom{b+1}m$; otherwise delete a uniform element of $V$. For $m=0$ the second branch has probability zero. The result is a uniform $m$-set on $b+1$ coordinates. Continue deleting uniformly.

The expected number of chosen members on the chain is at most $\ell$, so the sum of their densities in the ranks is at most $\ell$. This bounds their number by the sum of the $\ell$ largest rank sizes. The top rank has size $\binom bm$, and ranks $0,\ldots,m$ have sizes $\binom{b+1}{j}$. The top two ranks are both at least as large as any lower rank: for $m\ge1$ and $b\ge3m$, $\binom{b+1}{m-1}=\binom b{m-1}+\binom b{m-2}\le
(1/2+1/4)\binom bm$, and the lower sizes increase with the rank. The fiber contributes at most $$\binom b{r-i}+\sum_{j=0}^{\ell-2}\binom{b+1}{r-i-j}.$$ Summing with multiplicities $\binom ai$ and applying Vandermonde’s identity proves the bound, since $a+b=n-1$.

#### Related work.

The full-layer-plus-star construction for $\ell=2$ is Wagner’s, and his paper already refutes Frankl’s earlier proposed formula. The new step is the exact bound in each translated double ball after applying Frankl’s stability theorem. No optimal cutoff in $n$, nor the all-$n$ antichain question, is asserted.

#### AI Usage.

OpenAI Dot developed the center-fiber decomposition, the uniform-rank chain and the exact sum over fibers. This proof does not use a solver.

#### AI Reviewers.

A separate OpenAI agent independently checked the original scope, the use of the stability theorem, the random-chain marginals and the binomial bound.





Frankl, Peter. 2017. “A Stability Result for Families with Fixed Diameter.” *Combinatorics, Probability and Computing* 26 (4): 506–16. <https://doi.org/10.1017/S0963548316000456>.





Wagner, Adam Zsolt. 2020. “Refuting Conjectures in Extremal Combinatorics via Linear Programming.” *Journal of Combinatorial Theory, Series A* 169: 105130. <https://doi.org/10.1016/j.jcta.2019.105130>.




