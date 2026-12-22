# Extremal simplicial complexes for every parameter (Nill–Vorwerk, 2008)

Research led by OpenAI Dot.

A pure $(n-1)$-dimensional simplicial complex is *$(n,k)$-extremal* if any two distinct facets meet in at most $k$ vertices and, for each facet $F$ and each $k$-element subset $G\subseteq F$, some other facet $F'$ satisfies $F\cap F'=G$. Nill and Vorwerk give examples for $k=1$ and $k=n-1$ and ask which parameters admit such a complex (Nill and Vorwerk 2008, Definition 5.4 and Question 5.7).

> *“For which $1\le n$ and $k\le n-1$ does some $(n,k)$-extremal simplicial complex $\Delta$ exist?”* *[Nill and Vorwerk (2008), Question 5.7, p. 225](https://lematematiche.dmi.unict.it/index.php/lematematiche/article/download/75/71/300#page=13)*

**Theorem 1**. *For every $n\ge1$ and $0\le k<n$ there is a finite $(n,k)$-extremal simplicial complex. For every prime power $q\ge n$, one such complex has $nq$ vertices and $q^{k+1}$ facets.*

*Proof.* Choose distinct $a_1,\ldots,a_n$ in $\mathbb F_q$. For each polynomial $f$ of degree at most $k$, including the zero polynomial, form the set $$F_f=\{(i,f(a_i)):1\le i\le n\}.$$ Take these sets as the facets. Distinct polynomials give distinct sets, because their nonzero difference has at most $k<n$ roots. Each facet has $n$ vertices, and the same root bound gives $|F_f\cap F_h|\le k$ whenever $f\ne h$. Constant polynomials show that every pair $(i,y)$ with $y\in\mathbb F_q$ occurs.

Now fix a $k$-element subset $G$ of $F_f$ and let $I$ be its set of first coordinates. Put $$h(X)=f(X)+\prod_{i\in I}(X-a_i),$$ with empty product $1$ when $k=0$. Then $h\ne f$, its degree is at most $k$, and $h(a_j)=f(a_j)$ holds exactly for $j\in I$. Thus $F_f\cap F_h=G$. ◻

## Related Work

The array of polynomial evaluations is classical: it is a Reed–Solomon evaluation array (Reed and Solomon 1960), and interpolation on any $k+1$ coordinates gives its orthogonal-array property. The point here is that the same array provides the exact facet intersections in Nill and Vorwerk’s definition. The construction does not address their Stanley-depth questions. Targeted searches through December 2026 for the exact question did not identify an earlier explicit application of the array to this question.

## AI Usage

An OpenAI research agent traced the question to Definition 5.4 and Question 5.7 and applied the classical evaluation array to produce the exact-intersection construction. The proof uses no numerical computation or formal verification.

## AI Reviewers

An independent OpenAI reviewer checked the facet intersection argument, including the empty-product case and the scope of the original question.

## References

Nill, Benjamin, and Kathrin Vorwerk. 2008. “Stanley’s Conjecture, Cover Depth and Extremal Simplicial Complexes.” *Le Matematiche* 63 (2): 213–28. <https://lematematiche.dmi.unict.it/index.php/lematematiche/article/view/75>.

Reed, Irving S., and Gustave Solomon. 1960. “Polynomial Codes over Certain Finite Fields.” *Journal of the Society for Industrial and Applied Mathematics* 8 (2): 300–304. <https://doi.org/10.1137/0108018>.
