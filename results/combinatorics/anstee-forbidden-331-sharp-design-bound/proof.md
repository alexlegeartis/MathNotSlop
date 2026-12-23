# Original problem and prior result

Let $\operatorname{forb}(m,F)$ be the largest size of a family of distinct subsets of $[m]$ whose incidence matrix contains no copy of $F$ after row and column permutations. For the matrix $$F=\begin{bmatrix}1&1&1&1\\1&1&1&1\\1&0&0&0\end{bmatrix},$$ Anstee (Anstee 2013, Problem 1.21) proposed $5\binom m2/3+m+2$ as the exact value at orders with a twofold triple system. The revised survey (Anstee 2025, Problem 1.20) repeats the question. Wagner (Wagner 2020, sec. 3.4) already refuted it and gave the stronger lower bound $11\binom m2/6+m+1$ when a Steiner $2$-design with block size four exists. We give the matching universal upper bound.

# A bound on each pair fiber

Fix a pair $P\subseteq[m]$ and define its fiber $\mathcal S=\{A\setminus P:P\subseteq A\in\mathcal F\}$ in an avoiding family $\mathcal F$. Write $U=\bigcup\mathcal S$ and $M=|U|$. Each $x\in U$ can be omitted from at most two members of $\mathcal S$: otherwise three omitting and one containing set give $F$ on the rows $P\cup\{x\}$. Let $f(s)=1/\binom{s+2}{2}$, a decreasing convex function on $s\ge0$. We show that $\sum_{S\in\mathcal S}f(|S|)\le11/6$.

An empty fiber and $M\le1$ are immediate. For $M\ge2$, convexity bounds the values for nonempty $S$ by the chord $$f(|S|)\le f(M)+\frac{M-|S|}{M-1}\bigl(f(1)-f(M)\bigr).$$ If $\varnothing\notin\mathcal S$, total omissions are at most $2M$, and $|\mathcal S|\le2M+1$ since only one member can equal $U$. Thus the weight is at most $$(2M+1)f(M)+\frac{2M}{M-1}(f(1)-f(M))
 =\frac{2M^2+20M+6}{3(M+1)(M+2)}<\frac{11}{6}.$$ If $\varnothing\in\mathcal S$, its weight is one and it uses one omission at every coordinate. The remaining members have at most $M$ total omissions and number at most $M+1$. The resulting bound is $$1+(M+1)f(M)+\frac M{M-1}(f(1)-f(M))
 =1+\frac{M^2+10M+6}{3(M+1)(M+2)}\le\frac{11}{6}.$$ The last inequality is equivalent to $(3M+1)(M-2)\ge0$. Equality holds precisely when $M=2$ and all four subsets of $U$ occur.

# The global bound and its equality cases

Sum the fiber weights over all pairs. A member of size $s\ge2$ contributes $1/\binom s2$ at each of its $\binom s2$ pairs, hence contributes exactly one. The empty set and singletons contribute at most $m+1$ further members. Therefore $$\operatorname{forb}(m,F)\le \frac{11}{6}\binom m2+m+1.$$ Equality forces all sets of sizes zero and one and the full two-dimensional fiber at every pair. In particular every pair lies in exactly one four-member set, and these four-sets form a Steiner $2$-design with block size four. Each pair belongs to the family and lies in the two triples of its block through that pair. The fiber description forbids any other triples or larger members beyond the blocks. Conversely, Wagner’s construction consists of precisely all those sets: each pair fiber contains all subsets of its two residual block elements, so avoids the configuration.

Wagner’s application of Wilson’s design existence theorem gives such designs at all sufficiently large orders congruent to $1$ or $4$ modulo 12. Padding the ground set from one of these orders gives a matching leading term for all orders. We do not determine exact maxima at nondesign orders.

#### AI Usage.

OpenAI Dot developed the pair charge and the convex omission bound, then identified the equality fibers. The proof uses no computational checks.

#### AI Reviewers.

A separate OpenAI agent independently checked the original scope and Wagner’s prior result, the fiber inequalities and the design equality classification.





Anstee, Richard P. 2013. “A Survey of Forbidden Configuration Results.” *Electronic Journal of Combinatorics*, DS20. <https://www.combinatorics.org/files/Surveys/ds20/ds20v1-2013.pdf>.





———. 2025. “A Survey of Forbidden Configuration Results.” *Electronic Journal of Combinatorics*, DS20v2. <https://www.combinatorics.org/files/Surveys/ds20/ds20v2-2025.pdf>.





Wagner, Adam Zsolt. 2020. “Refuting Conjectures in Extremal Combinatorics via Linear Programming.” *Journal of Combinatorial Theory, Series A* 169: 105130. <https://doi.org/10.1016/j.jcta.2019.105130>.




