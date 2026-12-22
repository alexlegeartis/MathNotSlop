#### Question.

In the Fields Institute problem list (Glen 2013), Question 5 asks, among other things, to improve the known bounds for $\tau(n)$, the maximum sum of lengths of all runs. We answer that alternative of its first request, not the exact-formula or optimizer questions.

#### Proof.

A run is a maximal interval of minimum period $p$ and length at least $2p$. Write $L_p$ for the sum of lengths of all period-$p$ runs in the word. Put $a=1/12$ and $w_p=(1-an/p)_+$. For a run of length $L$, $$L\le an(L/p)+w_p L.$$ Use Czarkowski’s Theorems 30–31 (Czarkowski 2026): the sum of exponents $L/p$ is at most $cn$, with $c=23/10$ in general and $c=22/10$ for binary words. It remains to bound $\sum_p w_pL_p$.

Two different runs of period $p$ overlap in at most $p-1$ letters, by the usual same-period gluing lemma. If there are $k$ of them, their starts are at least $p+1$ apart, so $(k-1)(p+1)+2p\le n$. Their summed lengths are at most $n+(k-1)(p-1)$: in increasing start order, ends strictly increase (containment would give too much overlap), and each new interval overlaps the union so far in at most $p-1$ letters. In particular $$L_p\le n+2p \quad(n/5<p\le n/4),\qquad
 L_p\le n+p \quad(n/4<p\le n/3).$$ For $p>n/3$ there is at most one run of period $p$. Two runs of successive such periods $p,p+1$ overlap in at most $2p-1$ letters, since otherwise Fine–Wilf makes their overlap constant and the length-$p$ block there makes the period-$p$ run constant. Thus $L_p+L_{p+1}\le n+2p-1$ there (also if either run is absent). For low consecutive periods Glen–Simpson’s Theorem 7 (Glen and Simpson 2013) gives $L_p+L_{p+1}\le3n$ by pointwise multiplicity.

In each of the ranges $(an,n/5]$ and $(n/3,n/2]$, pair consecutive integer periods from the left, leaving at most one unpaired period at the right. For a low pair put $B_p=3n$; for a high pair put $B_p=n+2p-1$. The following is an explicit bound for each $n$: $$\begin{aligned}&cn^2a+\sum_{\text{pairs }(p,p+1)}w_{p+1}B_p\\ &\quad
 +\sum_{n/5<p\le n/4}w_p(n+2p)
 +\sum_{n/4<p\le n/3}w_p(n+p)
 \\ &\quad+3n\,\mathbf{1}_{\text{low singleton}}+n\,\mathbf{1}_{\text{high singleton}}.\end{aligned}$$ An empty range contributes zero. The low singleton is bounded by the same multiplicity theorem with an adjacent period, and the high singleton by uniqueness.

Define $w(x)=1-a/x$ and $$b(x)=
 \begin{cases}
 3/2 & a<x\le 1/5,\\
 1+2x & 1/5<x\le 1/4,\\
 1+x & 1/4<x\le 1/3,\\
 1/2+x & 1/3<x\le 1/2.
 \end{cases}$$ Replacing the pair term by $n[w_p b(p/n)+w_{p+1}b((p+1)/n)]$ costs at most $(3/2)n(w_{p+1}-w_p)$ in the low range and $n(w_{p+1}-w_p)$ in the high range. The sum of the differences is at most one per range. On each interval $wb$ is increasing and lies in $[0,3/2]$, so the grid sum divided by $n$ differs from its integral by at most $3(3/2)/n$ (the variation on the full grid cells and the two partial boundary cells). Including both singletons, the total additive loss is at most $25n$. Consequently $$\tau(n)\le n^2\left[ca+\int_a^{1/2}(1-a/x)b(x)\,dx\right]+25n.$$ The coefficient is $$\frac c{12}+\frac{383}{800}
 -\frac1{12}\left[\frac32\log\frac{12}{5}+\log\frac54+
 \log\frac43+\frac12\log\frac32\right].$$ The stated rounded bounds follow; e.g., lower-bound each logarithm by the first four terms of $2\sum_{j\ge0}((r-1)/(r+1))^{2j+1}/(2j+1)$ for its ratio $r>1$. Taking the minimum with Glen–Simpson’s bound gives an all-$n$ improvement for all sufficiently large $n$ without weakening the available bound at any small $n$.

# Related Work

Glen and Simpson (Glen and Simpson 2013) gave the preceding upper coefficient and a quadratic lower bound. Czarkowski (Czarkowski 2026) bounds the sum of exponents, a different statistic; the period-specific argument above converts it into an improvement for the sum of lengths.

# AI Usage

OpenAI agents combined the exponent bound with a period-dependent length budget and derived the explicit integral. The exponent estimate itself is the computer-assisted theorem of Czarkowski.

# AI Reviewers

An independent OpenAI agent checked the same-period spacing, the consecutive-period overlap bound, the finite sum and integral, and the original question’s scope.





Czarkowski, Arkadiusz. 2026. “Improved Bounds on the Sum of Exponents of Runs in a String.” In *37th Annual Symposium on Combinatorial Pattern Matching*, 369:23:1–18. LIPIcs. <https://doi.org/10.4230/LIPIcs.CPM.2026.23>.





Glen, Amy. 2013. “Total Run Length, Question 5 in Open Problems, Challenges in Combinatorics on Words.” Fields Institute Workshop, April 22–26. <https://www.fields.utoronto.ca/programs/scientific/12-13/words/OpenProblemList.pdf>.





Glen, Amy, and Jamie Simpson. 2013. “The Total Run Length of a Word.” *Theoretical Computer Science* 501: 41–48. <https://doi.org/10.1016/j.tcs.2013.06.004>.




