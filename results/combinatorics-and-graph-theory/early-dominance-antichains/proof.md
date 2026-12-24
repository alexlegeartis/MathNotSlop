# Original question

For a partition $\lambda$ of $n$, order the parts decreasingly and append zeros. Write $\lambda\succeq\nu$ if $\sum_{i=1}^k\lambda_i\ge\sum_{i=1}^k\nu_i$ at every $k$. Let $P_n$ be this dominance poset and $p(n)$ the number of its elements. Early [@early2013 p. 2177] stated the lower bound $\Omega(p(n)n^{-3/2})$ on its width and wrote:

> It would be interesting to find a constructive proof that $a(n)$ is at least as large as the lower bound.

The known bound follows by dividing the size by the height. Indeed, longest-chain-height levels also realize the bound by an exhaustive construction, so the contribution here is a strictly stronger bound with a compact level description and efficient selection. Early also gave explicit block antichains of size $\exp(c\sqrt n)$ along sequences, improving his displayed $c$ to $0.555\ldots$, still below the Hardy--Ramanujan exponent $\pi\sqrt{2/3}$. The underlying study of chain lengths appeared in an FPSAC 2003 contribution and Early's 2004 thesis [@early2004]; we cite the 2013 journal text for the verified wording. The exact-width problem, the structure of the longest-chain subposet, and union-of-chains questions are separate.

::: theorem
**Theorem 1**. *For every $n\ge1$, some integer $s$ has $$\biggl|\biggl\{\lambda\vdash n:\sum_i\lambda_i^2=s\biggr\}\biggr|
   \ge c\,p(n)n^{-5/4}$$ for an absolute $c>0$. This family is an antichain. The least modal $s$ can be found by $O(n^4)$ integer additions and comparisons on $O(\sqrt n)$-bit integers. Given the preprocessing table, its members can be enumerated with polynomial delay.*
:::

# The variance bound

Strict majorization gives $\sum_i\lambda_i^2>\sum_i\nu_i^2$ whenever $\lambda\succ\nu$: equivalently, every nontrivial balancing transfer from parts $a,b$ with $a\ge b+2$ reduces the square sum by $2(a-b-1)>0$. Thus each level is an antichain. Moon and Rosenberg [@moonrosenberg2026] study the number of possible scores; here we bound the size of a fiber.

Choose a partition uniformly. If $M_j$ counts its parts of size $j$, write $X=\sum_j j^2 M_j$. Put $p(t)=0$ for $t<0$. Deleting prescribed copies of parts gives, for $j\ne k$ and $a,b\ge1$, $$\mathbb P(M_j\ge a)=\frac{p(n-ja)}{p(n)},\qquad
\mathbb P(M_j\ge a,M_k\ge b)=\frac{p(n-ja-kb)}{p(n)}.$$ The Hardy--Ramanujan asymptotic [@hardyramanujan1918] implies, uniformly in $0\le u\le n$, $$\frac{p(n-u)}{p(n)}\le C\exp(-c_0u/\sqrt n).
\tag{1}$$ Indeed $p(v)\asymp e^{\kappa\sqrt v}/(v+1)$ for $v\ge0$, with $\kappa=\pi\sqrt{2/3}$, after enlarging constants at finitely many $v$. When $u\le n/2$ the rational factor is bounded by two and $\sqrt n-\sqrt{n-u}\ge u/(2\sqrt n)$. For the remaining $u$ compare by monotonicity with $p(\lceil n/2\rceil)$ and use the first half bound, decreasing $c_0$ if necessary.

For the covariance between $M_j$ and $M_k$, expand both multiplicities as sums of their tail indicators. If $t=n-ja-kb\ge26$, the log-concavity of $p$ past $25$ [@desalvopak2015 Theorem 1.1] gives $$p(t)\,p(n)\le p(n-ja)\,p(n-kb):$$ for fixed $s=ja$, the ratio $p(x+s)/p(x)$ is nonincreasing for $x\ge26$, and one compares $x=t$ and $x=t+kb$. If $t<0$ the joint probability is zero, again contributing nonpositively. Each remaining summand is at most $p(25)/p(n)$. The indices $j,k,a,b$ can all be restricted to $[1,n]$, and $j^2k^2\le n^4$, so all exceptional weighted covariance contributes at most $O(n^8/p(n))=o(1)$.

For the diagonal contribution, (1) and $M_j^2=\sum_{a=1}^{M_j}(2a-1)$ give $$\mathbb E M_j^2 \le
2C\frac{\exp(-c_0j/\sqrt n)}{(1-\exp(-c_0j/\sqrt n))^2}.$$ For $j\le\sqrt n$, the summands $j^4\mathbb E M_j^2$ are $O(nj^2)$; for $j>\sqrt n$ the denominator is bounded below and the exponential tail summed over blocks of width $\sqrt n$ is $O(n^{5/2})$. Hence $\operatorname{Var}X=O(n^{5/2})$. Chebyshev's inequality puts at least half of the partitions in an interval of $O(n^{5/4})$ consecutive integer scores, yielding the asserted modal size. In particular, $p(n)n^{-5/4}\asymp n^{-9/4}\exp(\pi\sqrt{2n/3})$.

# Deterministic construction and enumeration

Let $D_j(a,s)$ count partitions of $a$ with parts at most $j$ and square sum $s$. The only nonzero initial entry is $D_0(0,0)=1$. Separating partitions with a part $j$ from those without gives $$D_j(a,s)=D_{j-1}(a,s)+D_j(a-j,s-j^2),$$ where negative indices have zero value. Compute in increasing $a$ for each $j$, on $0\le j,a\le n$ and $0\le s\le n^2$. Counts are at most $p(n)$, since for each $a\le n$ one can add $n-a$ ones injectively; hence they have $O(\sqrt n)$ bits. The $O(n^4)$ additions, together with address arithmetic, use $O(n^4(\sqrt n+\log n))$ bit operations with indexed access. Two consecutive $j$-layers suffice for choosing the least maximizer of $D_n(n,s)$.

For enumeration retain all $j$-layers. At state $(j,a,s)$ try each multiplicity $m$ of $j$ for which $D_{j-1}(a-jm,s-j^2m)>0$. Each retained branch has a valid output. Between two outputs, backtracking and descent span at most $2n$ levels, each with at most $n+1$ candidate probes. This gives polynomial delay, without enumerating the full dominance poset or computing its width.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot identified the question, developed the multiplicity-tail variance proof and coefficient algorithm, and drafted the note.

# AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot reviewer checked the publisher's exact question, the log-concavity input, uniform ratio and covariance estimates, and the algorithm and its bit complexity.
