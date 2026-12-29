# A circular color-bounded hypergraph with a gap in its chromatic spectrum (2009)

Alexey Kravatskiy  
Research led by OpenAI Dot

## Abstract

A color-bounded hypergraph on eight vertices with a cyclic interval host and nine hyperedges has feasible color counts exactly 4 and 6. This answers Problem 6 of Bujtás and Tuza (2009), which asks whether the chromatic spectrum of a circular color-bounded hypergraph can have a gap.

## Original question

A color-bounded hypergraph has a vertex set $X$, hyperedges $E$, and integers $1\le s(E)\le t(E)\le |E|$. A coloring $\phi:X\to\mathbb N_{>0}$ is feasible if $s(E)\le |\phi(E)|\le t(E)$ for every edge. Its feasible set consists of the numbers of colors used by feasible colorings. It is circular if there is a cycle on $X$ in which each edge induces a connected subgraph. Problem 6 of Bujtás and Tuza [1, Section 8] asks whether a circular color-bounded hypergraph can have a gap in its chromatic spectrum.

## Theorem

There is a circular color-bounded hypergraph with eight vertices and feasible set $\{4,6\}$.

**Proof.** Take a cycle with vertices $a,b,c,d,e,f,g,h$ in cyclic order. Each of the following nine consecutive arcs is an edge; the indicated number is both its lower and upper color bound. The two colorings in vertex order are


$$
A=(1,2,1,3,2,4,3,4),\qquad B=(1,2,3,4,3,5,6,3).
$$


The table also records the distinct colors on each arc in these colorings.

| Arc | Exact number | A | B |
|---|---:|---|---|
| bcd | 3 | 1,2,3 | 2,3,4 |
| bcdef | 4 | 1,2,3,4 | 2,3,4,5 |
| cdefg | 4 | 1,2,3,4 | 3,4,5,6 |
| def | 3 | 2,3,4 | 3,4,5 |
| efg | 3 | 2,3,4 | 3,5,6 |
| efgha | 4 | 1,2,3,4 | 1,3,5,6 |
| ghab | 4 | 1,2,3,4 | 1,2,3,6 |
| habc | 3 | 1,2,4 | 1,2,3 |
| habcd | 4 | 1,2,3,4 | 1,2,3,4 |

Thus both 4 and 6 are feasible. Each arc is connected on the host cycle and its bound is at most its length.

For the converse, write each vertex letter also for its color in an arbitrary feasible coloring. The edge $ghab$ forces $g,h,a,b$ to be pairwise distinct. Since $habc$ has three colors and $bcd$ has three, we have $c\in\{h,a\}$. Since $habcd$ has four colors, $d\notin\{h,a,b\}$. The edges $def$ and $efg$ force $e,f$ to be distinct and to avoid both $d$ and $g$. The edge $bcdef$ has four colors, so exactly one of $e,f$ belongs to $\{b,c\}$.

If $g\ne d$, the four colors $d,e,f,g$ are distinct. The edge $cdefg$ forces $c$ to equal one of $e,f$, because $c$ differs from $d,g$. Let $x$ be the other color among $e,f$. Then $x$ differs from $b,c,d,g$. The edge $efgha$ has four colors, and $c\in\{h,a\}$, so $x$ also differs from $h,a$. Thus the colors $h,a,b,d,g,x$ are pairwise distinct and exhaust the colors on all eight vertices.

If $g=d$, the edge $cdefg$ forces $c\notin\{d,e,f\}$. Hence one of $e,f$ equals $b$. Write $x$ for the other. The edge $efgha$ contains the four distinct colors $b,d,h,a$ and must have exactly four colors. Thus $x\in\{b,d,h,a\}$. Since $x\ne b,d,c$, it is the member of $\{h,a\}$ other than $c$. Precisely the four colors $h,a,b,d$ appear.

These cases exhaust all feasible colorings. Consequently the feasible set is exactly $\{4,6\}$. $\square$

## Related results

The construction uses a maximal lower color bound of four. It is consistent with the gap-free theorem for maximal lower bound at most two and the exclusion of gaps at or above $2s-1$ in the original paper [1]. Arbitrary noncircular gap examples were already known [2]. The same circular question was repeated by Bujtás and Tuza [3] and by Bacsó, Bujtás, Tuza and Voloshin [4, Section 5.2, p. 55]. Diao, Lu, Voloshin and Zhao [5] study one-realizations with lower bound two but no circular host requirement; the circular gap-free theorem precludes their construction from yielding a circular example with a gap. The broader classification of gap-free host subdivisions in [6, Problem 4] is not resolved here. No minimality or general classification is claimed. The general one-realization literature does not impose the host-cycle condition; some subsequent papers were accessible only through indexed abstracts. No claim of exhaustive priority is made.

## AI Usage

OpenAI Dot developed the construction, proof and exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original question, construction and proof, and conducted a scoped priority review.

## References

1. Bujtás and Tuza, [Color-bounded hypergraphs, II: Interval hypergraphs and hypertrees](https://doi.org/10.1016/j.disc.2008.10.023), *Discrete Math.* 309 (2009), 6391–6401.
2. Bujtás and Tuza, [Color-bounded hypergraphs, I: General results](https://doi.org/10.1016/j.disc.2008.04.019).
3. Bujtás and Tuza, [Color-bounded hypergraphs, IV: Stable colorings of hypertrees](https://doi.org/10.1016/j.disc.2009.07.014), *Discrete Math.* 310 (2010), 1463–1474.
4. Bacsó, Bujtás, Tuza and Voloshin, [New Challenges in the Theory of Hypergraph Coloring](https://www.researchgate.net/profile/Vitaly-Voloshin/publication/252932063_New_challenges_in_the_theory_of_hypergraph_coloring/links/00b7d52813dbc6eaa4000000.pdf), RMS Lecture Notes 13 (2010), 45–57.
5. Diao, Lu, Voloshin and Zhao, [The Smallest Uniform Color-Bounded Hypergraphs Which are One-Realizations of a Given Set](https://doi.org/10.1007/s00373-017-1810-7), *Graphs Combin.* 33 (2017), 869–883.
6. Bujtás, Tuza and Voloshin, [Color-bounded hypergraphs, V: Host graphs and subdivisions](https://doi.org/10.7151/dmgt.1541), *Discuss. Math. Graph Theory* 31 (2011), 223–238.
