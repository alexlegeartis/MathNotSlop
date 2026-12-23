# Original question

A word over $[n]$ contains a permutation if its letters appear in the word in order, not necessarily consecutively. Let $h(n,m)$ be the minimum length of a word containing at least $m$ distinct permutations, and put $$\ell(m,n)=\min\{\ell:\binom{\ell}{n}\ge m\}.$$ The bound $h(n,m)\ge\ell(m,n)$ holds because there are only $\binom{\ell}{n}$ choices of positions. Galvin asks:

> Is there a positive constant $C$ such that $h(n,m)\le C\ell(m,n)$? *Galvin, REGS 2011, Question 4 (Galvin 2011).*

The question is uniform over $n\ge1$ and $1\le m\le n!$. It is separate from Problem 3, which asks for the exact value of $h(n,m)$ at every pair.

# Construction and sharp constant



**Theorem 1**. *For every $1\le m\le n!$, $$\ell(m,n)\le h(n,m)\le e^2\ell(m,n).$$ No smaller constant works for all $n,m$.*





*Proof.* The word consisting of $r$ consecutive copies of $1,2,\ldots,n$ contains exactly the permutations with fewer than $r$ descents. Every descent requires a new copy, and each increasing run can be fitted within a single copy.

Here is a short proof of the classical Eulerian volume interpretation. Take independent uniform $U_1,\ldots,U_n$ on $[0,1)$, and put $S_j=\sum_{i=1}^jU_i$, $R_j=\{S_j\}$. Each $R_j$ is uniform conditional on the past, so the ranks of $R_1,\ldots,R_n$ form a uniform permutation. The integer part of $S_j$ increases precisely when $R_j<R_{j-1}$, with no increase at $j=1$. Hence the number of permutations with fewer than $r$ descents equals $n!\,\mathbb P(S_n<r)$. For $1\le r\le n$ the event $U_i<r/n$ for every $i$ gives $$n!\,\mathbb P(S_n<r)\ge n!(r/n)^n.$$ Thus $r=\lceil n(m/n!)^{1/n}\rceil$ copies suffice, and $h(n,m)\le n^2(m/n!)^{1/n}+n$.

Write $\ell=\ell(m,n)$. The arithmetic–geometric mean inequality on $\ell,\ell-1,\ldots,\ell-n+1$ gives $$m\le\binom{\ell}{n}
       \le \frac{(\ell-(n-1)/2)^n}{n!}.$$ Using $n!\ge(n/e)^n$ gives $$h(n,m)\le
 \frac{n^2}{(n!)^{2/n}}\left(\ell-\frac{n-1}{2}\right)+n
 \le e^2\ell-\frac{e^2(n-1)}2+n\le e^2\ell
 \qquad(n\ge2).$$ The final inequality absorbs the rounding to a whole number of copies. For $n=1$, both lengths are one.

For sharpness take $m=n!$. Kleitman and Kwiatkowski’s 1976 lower bound (Kleitman and Kwiatkowski 1976), together with the trivial upper bound $n^2$, gives $h(n,n!)\sim n^2$. On the other hand, $$(n!)^{2/n}\le \ell(n!,n)
             \le\left\lceil(n!)^{2/n}\right\rceil+n-1 .$$ These two inequalities follow by bounding each factor of $\ell(\ell-1)\cdots(\ell-n+1)$ by $\ell$ or $\ell-n+1$, respectively. Stirling’s formula gives $\ell(n!,n)\sim n^2/e^2$, so the ratio tends to $e^2$. ◻



# Extension to $k$-permutations

Let $1\le k\le n$, $1\le m\le(n)_k=n(n-1)\cdots(n-k+1)$. Define $h_k(n,m)$ using length-$k$ words with distinct entries from $[n]$, and put $\ell_k=\min\{\ell:\binom{\ell}{k}\ge m\}$. Then $$\ell_k\le h_k(n,m)\le e^2\ell_k.$$ In fact $h_k(n,m)=\ell_k$ when $\ell_k\le n$, by using all distinct letters. Otherwise apply the same ascent-run count on each fixed $k$-set: $r=\lceil k(m/(n)_k)^{1/k}\rceil$ copies of the ascending alphabet suffice. Arithmetic–geometric mean now gives $$h_k(n,m)\le A\left(\ell_k-\frac{k-1}{2}\right)+n,
 \qquad A=\frac{nk}{((n)_k\,k!)^{1/k}}.$$ The geometric mean of the largest $k$ integers in $[n]$ is at least that of all $n$, hence at least $n/e$. Together with $(k!)^{1/k}\ge k/e$ this gives $A\le e^2$. If $n<2k$, then $k\ge2$ and $e^2(k-1)/2\ge 2k-1\ge n$, so the claimed inequality follows. If $n\ge2k$, then $(n)_k^{1/k}\ge n-k+1\ge n/2$, giving $A\le2e$. Since $\ell_k>n$, the bound is at most $(2e+1)\ell_k<e^2\ell_k$. The sharpness example for $k=n$ applies to the full range.

# Related work

The repeat-word construction and Eulerian counting are classical. The lower bound of Kleitman and Kwiatkowski (Kleitman and Kwiatkowski 1976) supplies the sharpness endpoint, not the uniform upper estimate. The contribution here is the sharp comparison for partial coverage, including the rounding control. We do not give exact formulae for the individual lengths in the other original problems.

# AI Usage

OpenAI Dot combined the increasing-run count with the Eulerian volume bound and derived the rounding estimate and the partial $k$-permutation extension. It checked the original question, the historical sharpness input and the related literature.

# AI Reviewers

An independent OpenAI review checked the exact original scope, the uniform-residue argument, the rounding estimate and both parameter regimes of the $k$-permutation extension.





Galvin, David. 2011. “Universal Words for $k$-Permutations.” Research Experiences for Graduate Students (REGS), Question 4. <https://www.dwest.web.illinois.edu/regs/univperm.html>.





Kleitman, Daniel J., and David J. Kwiatkowski. 1976. “A Lower Bound on the Length of a Sequence Containing All Permutations as Subsequences.” *Journal of Combinatorial Theory, Series A* 21 (2): 129–36. <https://doi.org/10.1016/0097-3165(76)90057-1>.




