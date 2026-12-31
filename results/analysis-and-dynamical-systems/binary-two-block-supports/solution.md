# Forbidden words in binary two-block factors (1994)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 15 December 2026; revised 31 December 2026.

## Abstract

We disprove a conjecture recorded by V. de Valk in 1994 about shortest forbidden words in binary one-dependent processes, and classify the supports of all binary two-block factors of independent identically distributed inputs. Either every binary word occurs, or the support is specified by a single forbidden word. Up to exchange of the letters the possibilities are a constant run, two equal runs of ones separated by a single zero, and an odd alternating word. In particular $10101$ and $11011$ both occur as shortest forbidden words, neither of which is on his list. We also determine the minimal Hilbert space representation dimension for every process with one of these shortest words, even without assuming a block-factor representation. 

## The question and two counterexamples

A stationary binary process on $\mathbb Z$ is *one-dependent* if its past through time $i$ is independent of its future from $i+2$, for every $i$. This holds in particular for a *two-block factor*

$$
X_i=f(U_i,U_{i+1})
$$

of independent identically distributed inputs taking values in an arbitrary measurable space, with $f$ measurable. The probability $[w]$ of a word is its cylinder probability at consecutive positions; stationarity makes the initial position immaterial. The empty word has probability one. A word occurs if $[w]>0$; otherwise it is forbidden. A shortest forbidden word, meaning that every strictly shorter word occurs, is a minimal zero-cylinder in the terminology of de Valk [p. 143](https://ir.cwi.nl/pub/13206/13206D.pdf#page=147).

De Valk's monograph [Introduction, p. 23, no. 15](https://ir.cwi.nl/pub/13206/13206D.pdf#page=27) and [Chapter V, §7, p. 156, no. 2](https://ir.cwi.nl/pub/13206/13206D.pdf#page=160) records the conjecture that a binary one-dependent process can have no shortest forbidden words other than $101$, $010$, $1^N$ and $0^N$, with minimal Hilbert space representation dimensions $2,2,N,N$, respectively. Chapter V reproduces the manuscript of his 1993 article [de Valk 1993](https://doi.org/10.1214/aop/1176989130); we use the exact conjecture as printed in the 1994 monograph. Polishchuk and Positselski [Chapter 7, §7, p. 147](https://doi.org/10.1090/ulect/037/07) still recorded the proposed list in 2005. The conjecture about the list is false, whereas its dimension assertions for those particular words are true.

Here are two counterexamples with independent uniform inputs from $\{a,b,c\}$.

1.  Output one precisely on the pairs $aa,ab,ba$. In $101$ the central zero must come from $bb$, since both its endpoints belong to $\{a,b\}$. Thus $10101$ is impossible: its middle one would also have to come from $bb$.

2.  Output one precisely on $aa,bc$. Two consecutive ones require $aaa$. Consequently $11011$ is impossible: its zero would have to come from $aa$.

In each example every shorter word occurs: the first is the alternating construction for $a=2$ and the second is the mixed construction for $a=2$ in Section 4.

**Theorem 1.** For a binary two-block factor, either all finite words occur, or there is one nonempty word $w$ such that a word occurs if and only if it does not contain $w$ as a contiguous subword. The word $w$ is unique and, up to exchanging zero and one, belongs to the list

$$
1^a,\qquad 1^a0\,1^a,\qquad 1(01)^a,\qquad a\ge1.
$$

Every language in this list, and the full language, is realizable (see Section 4). The last two families agree at $a=1$. De Valk [p. 145](https://ir.cwi.nl/pub/13206/13206D.pdf#page=149) already gave two-block factors having shortest forbidden words $101$, $010$, $1^N$ and $0^N$; our result extends these constructions, proves the full language classification, and verifies the corresponding dimensions. The classification concerns two-block factors, not all one-dependent processes. Their distinction is essential in general [Aaronson–Gilat–Keane–de Valk 1989](https://doi.org/10.1214/aop/1176991499). The key is that every finite collection of occurring and forbidden words can be represented exactly by a finite graph, even if the original input space is arbitrary. The graph can then be reduced to the two classes of vertices whose loops have different colors.

## Reduction to finite colored graphs

A finite nonempty complete directed graph, including all loops, has color zero or one on every ordered pair. All vertices are given positive input probability. A word is readable if it labels a walk, with repetitions allowed. This is the language of a two-block factor of uniform inputs on the vertex set.

**Lemma 2.** For each integer $L\ge1$, a binary two-block factor on an arbitrary input space has the same occurring words of length at most $L$ as some such finite graph.

*Proof.* For each occurring word of length at most $L$, take a separate tuple of independent inputs witnessing that word. Use distinct indices for all positions of all tuples. The joint event has positive probability. Prescribe also the colors $f(U_i,U_j)$ on every ordered pair of distinct indices, choosing one of the finitely many assignments that still has positive probability.

Regard the indices as types. Replace each type by $R$ independent copies, requiring the prescribed directed colors on all pairs of copies of distinct types, and imposing no requirement within a type. This event still has positive probability. Indeed, clone one type at a time. Integrate first in that variable, using Fubini: its success probability is a measurable function of the remaining variables, with strictly positive integral. With $R$ independent copies the inner probability is the $R$th power of that function; its integral is still positive. The same argument applies when some other types have already been cloned. No regular conditional distributions are needed.

Almost surely no tuple of distinct indices among all these copies reads a forbidden word of length at most $L$, by independence and a finite union of null events. Choose a realization with this property and the prescribed colors. The argument requires distinct indices, not distinct values, so atoms cause no difficulty.

Order the copies within each type. Color each unordered pair there by the directed color from the earlier copy to the later one. For $R$ sufficiently large, finite Ramsey [Ramsey 1930](https://doi.org/10.1112/plms/s2-30.1.264) gives a monochromatic subsequence of $L+1$ copies within every type. Use its color for the loop of that type, and use the prescribed colors between types. Every walk of length at most $L$ lifts to a tuple of distinct copies: use the chosen copies of each type in increasing order of occurrence. Thus even a loop is read in the required direction. No forbidden word of these lengths is introduced, and all original witnesses remain readable. □

## Classification on a finite graph

Assume not every word is readable. Write $H$ for the vertices with a one-loop and $R$ for those with a zero-loop. Every pair $h\in H$, $z\in R$ has the same color in both directions. Otherwise on these two vertices the edge color is precisely the loop color of the initial vertex or precisely that of the final vertex, giving all words.

The one-edges inside $R$ form an acyclic graph: a directed one-cycle there would allow every word by moving along the cycle for a one and waiting at a vertex for a zero. If $H$ is empty, let $\ell$ be the greatest length of a one-path in $R$, allowing length zero. The language then avoids precisely $1^{\ell+1}$. Each shorter run can start at the initial vertex of a fixed longest path and follow it for the required length; returning to the initial vertex is a zero-edge by acyclicity. Extra zeros use loops. The case $R$ empty follows by exchanging colors.

**Lemma 3.** If some pair between $H$ and $R$ has color one, all edges inside $R$ have color zero. The color-reversed assertion holds as well.

*Proof.* Fix $h\in H$, $z\in R$ with both cross edges of color one. A run of at least two ones can be read from $z$ to $z$ by visiting $h$ and waiting there as needed. Suppose there is a one-edge $u\to v$ inside $R$. Choose it incident with $z$ if possible. A single one can then use $u\to v$. All these runs can be joined by any positive number of zeros. Indeed $v\to u$ is zero by acyclicity. Also $z\to u$ and $v\to z$ are zero: if the selected edge touches $z$ these are a loop and a reverse edge, and otherwise no internal one-edge touches $z$. All waiting is at zero-loops. This would give every word. □

*Proof.* The case in which one class is empty was settled above, so assume both are nonempty. If all cross pairs have color zero, the lemma implies that all internal edges of $H$ have color one. A run of at least $a=\ell+1$ ones, where $\ell$ is the maximum one-path length in $R$, must lie in $H$. Thus $1^a0\,1^a$ is forbidden. Conversely, put each such long run on a one-loop of $H$. Realize every shorter run by a terminal subpath of a fixed longest one-path in $R$. Its last vertex $s$ has no outgoing one-edge. A single zero between runs is possible unless both runs are long: cross edges are zero, and $s$ sends only zeros. For two or more zeros use $s$ at all intermediate vertices, since each run ends in $H$ or at $s$. Leading and trailing zeros are handled in the same way. This proves the claimed language. All cross pairs of color one give the complementary case.

It remains to treat the case where both cross colors occur. By Lemma 3, each class is internally monochromatic in its own loop color. The sets of one-neighbors in $H$ of vertices in $R$ are nested. Otherwise two incomparable sets give two vertices of each class with cross colors one on the diagonal and zero off the diagonal. Every one of those four vertices then has outgoing edges of both colors within that set, again giving every word.

There is therefore a vertex $h_*$ in $H$ adjacent in color one to every vertex having an outgoing one-edge: choose it in the smallest nonempty one-neighborhood of a vertex in $R$. Nestedness covers every such vertex in $R$, and the monochromatic class covers all of $H$. Similarly there is a vertex $z_*$ universal for the vertices with any outgoing zero-edge. All edges are now symmetric.

Take any forbidden word minimal under contiguous subword inclusion. It cannot have the form $P11S$: walks for $P1$ and $1S$ exist, and joining the endpoint of the first walk before its last edge to the initial vertex of the second walk after its first edge, through $h_*$, yields $P11S$. The same argument with $z_*$ rules out $00$. The word must alternate. Both individual letters occur, so the forbidden word is nonempty and has length at least two.

Finally, if such a word starts with one, any walk for the suffix after that one must start at a vertex having only incoming zeros: an incoming one-edge would complete a walk for the whole word. If any minimal forbidden word ends with zero, its prefix before that zero must end at a vertex having only outgoing ones. The edge from the latter vertex to the former gives a contradiction. The reversed colors give the other exclusion. Thus every minimal forbidden word starts and ends with the same color, and those colors agree across all minimal forbidden words. The alternating words of that form have odd length and are comparable by contiguous inclusion, so there is exactly one minimal forbidden word. All other forbidden words contain it (choose a shortest forbidden contiguous subword). This includes only the odd alternating patterns with parameter $a\ge1$, since both letters occur.

This proves the classification on finite graphs. For a general two-block factor with a shortest forbidden word $w$, apply Lemma 2 for every $L\ge |w|$. In each finite graph the unique forbidden pattern must be $w$, since $w$ is missing and every shorter word occurs. Taking $L$ arbitrarily large gives the full language. Uniqueness follows because two forbidden patterns defining the same language must each contain the other. □

## Realizing all the languages

The following constructions show that every listed language occurs for uniform independent inputs on a finite alphabet.

*Proof.* The full language is given by outputting the first of two independent fair bits. For $1^a$, take a chain on $a$ vertices with exactly the successive forward edges colored one. For $1^a0\,1^a$, add one further vertex whose loop is one and whose edges to and from the chain are zero. All unspecified edges, including the chain loops, have color zero. The finite-graph arguments above give exactly the asserted languages.

For the alternating family use independent uniform inputs from $\{0,\ldots,m-1\}$ and put

$$
X_i=\min(U_i,U_{i+1})\bmod 2.
$$

Write $w_m=1(01)^{m-1}$ for $m\ge1$. We show that $w_m$ is forbidden in the $m$-vertex graph, but $w_{m-1}$ (when $m\ge2$) and the complement of $w_m$ are readable. Since all vertices of a walk for $w_m$ would be incident with one-edges, their input labels would be positive. For $m=1$ the word $w_1=1$ is missing. For $m\ge2$, deleting the first and last edges of the hypothetical walk and subtracting one from its remaining vertex labels gives a walk for $w_{m-1}$ in the graph on $m-1$ levels, because subtraction reverses the parity of the minimum. Induction excludes it.

Conversely, $w_1$ is readable on two levels at the one-loop of vertex 1. If $w_{m-1}$ is readable on $m$ levels, raising all these labels by one complements the word; prepend and append vertex 1 to obtain one-edges at both ends and realize $w_m$ on $m+1$ levels. Also, by prepending and appending vertex 0 to a walk for $w_{m-1}$ on $m$ levels we realize the complement of $w_m$. For $m=2$, the two vertex loops have different colors and their cross edges are zero, so the mixed case already proves the sole forbidden pattern $101$. For $m\ge3$, the cross edges from vertex 1 to vertices 0 and 2 have different colors. The classification therefore gives an odd alternating forbidden pattern. As $w_m$ is missing, that pattern must occur in $w_m$; the two readable words just constructed exclude all shorter alternating patterns of the same initial color and all possible patterns of the opposite initial color. Hence the unique forbidden pattern is $w_m$. This proves realizability, including $a=m-1$ and the color complements. Uniform independent inputs on the finite graph yield a stationary one-dependent law, since the past and future separated by one position use disjoint input indices. □

## Representation dimensions

The classification was restricted to two-block factors. The dimension theorem below, however, requires only stationarity and one-dependence. In de Valk's convention [p. 123](https://ir.cwi.nl/pub/13206/13206D.pdf#page=127), a finite-dimensional Hilbert space representation has column vectors $x,y$ and real matrices $A_0,A_1$ with

$$
x^{\mathsf T}y=1,\qquad A_0+A_1=yx^{\mathsf T},\qquad
 [w]=x^{\mathsf T} A_{w_1}\cdots A_{w_n}y.
$$

Its minimal dimension is the least possible dimension of the underlying space (allowing all real Hilbert space representations in de Valk's definition; a finite minimum exists below).

**Theorem 4.** For a stationary one-dependent binary process with a shortest forbidden word $1^a$, $1^a0\,1^a$, or $1(01)^a$, the minimal dimension is respectively $a$, $a+1$, or $a+1$. This holds also after exchanging colors.

*Proof.* We give a rank argument refining the length bound of de Valk [Theorem 5.1, pp. 143--145](https://ir.cwi.nl/pub/13206/13206D.pdf#page=147), whose remark already uses the span of powers of a single letter operator. Let $V$ be the real span of the functions $f_v(u)=[uv]$ on finite words, including the empty word. Define $A_b f_v=f_{bv}$, which is well-defined since $(A_b f_v)(u)=f_v(ub)$. Put $y=f_\varnothing$, $\phi(f)=f(\varnothing)$. For any words $u,v$, stationarity and one-dependence give $[u0v]+[u1v]=[u][v]$. Thus $A_0+A_1=y\phi$ on $V$. A forbidden word $w$ has zero operator product: it sends $f_v$ to $f_{wv}=0$, since every extension $uwv$ has probability zero. Each $A_b$ has nullity at most one: if $A_b f=0$ and $\phi(f)=0$, both letter operators kill $f$, so $f(u0)=f(u1)=0$ for every $u$, and $f$ vanishes on the empty word as well. In particular $\phi$ is injective on the kernel of either letter operator.

For linear maps $S,T$, restriction of $T$ to $\ker(ST)$ has kernel $\ker T$ and image contained in $\ker S$. Hence nullity is subadditive under products, even before finite dimensionality has been proved. A forbidden word has zero product, so $V$ is finite dimensional. Choosing a real orthonormal coordinate representation of $V$ gives the required matrices and the vectors representing $y,\phi$; also $\phi(y)=1$. Its dimension is minimal, since any other finite-dimensional representation factors the matrix $([uv])_{u,v}$ through its representation space, whereas the column span of this matrix is $V$. Write $A=A_1$, $B=A_0$. Since the forbidden word begins with one and the remaining suffix occurs, $A$ has nonzero kernel. The image of $A$ cannot contain $y$, as $V$ is spanned by $y,Ay,A^2y,\ldots$ by $B=y\phi-A$. If the image contained $y$, it would contain every $A^j y$ and $A$ would be surjective, contrary to its nonzero kernel in finite dimension. Thus $B$ is invertible: $Bf=0$ gives $Af=y\phi(f)$, forcing $\phi(f)=0$ and then $f=0$. Applying subadditivity to the zero product again, now with $B$ of nullity zero, gives $\dim V$ at most the number of ones in the forbidden word.

For $1^a$, the matrix $([1^{i+j}])_{0\le i,j<a}$ has a positive antidiagonal and zeros beyond it, giving the lower bound $a$. For $1(01)^a$, the same applies to $([(10)^{i+j}])_{0\le i,j\le a}$, since $(10)^a$ occurs but $(10)^{a+1}$ contains the forbidden word. This gives $a+1$.

For $1^a0\,1^a$, put $r_i=[1^i]$. The rank of $(r_{i+j})_{i,j\ge0}$ equals $\dim V$, since not only the columns $A^j y$ but also the rows $\phi A^i$ span the respective spaces: expand every $B$ as $y\phi-A$ in the generating vectors and the word evaluations. For $u,v\ge a$, the word $1^u0\,1^v$ contains the forbidden word, so one-dependence across the zero position gives

$$
r_{u+v+1}=r_u r_v .
$$

In particular $r_a,r_{a+1}>0$ by minimality. Comparing the expressions with indices $(u+1,a)$ and $(u,a+1)$ gives $r_{u+1}=t r_u$ for $u\ge a$, with $t=r_{a+1}/r_a$. The equality $r_{2a+1}=r_a^2$ now gives $r_n=t^{n+1}$ for all $n\ge a$. Also $r_{a-1}>t^a$ since the shorter word $1^{a-1}0\,1^a$ has probability $r_{a-1}r_a-r_{2a}>0$. The Hankel matrix is the sum of the rank-one matrix $(t^{i+j+1})$ and a matrix supported on the leading $a$-by-$a$ block with nonzero antidiagonal and zeros beyond it. Its rank is exactly $a+1$: the column at index $a$ spans the geometric part, and subtracting suitable multiples of it from the first $a$ columns leaves the invertible block. Exchanging the labels of the letter operators proves the color-reversed assertions. □

## Relation to earlier work

Matúš [Sections 2--3](https://doi.org/10.1090/S0002-9939-96-03094-8) represents two-block-factor laws as superdiagonals of jointly exchangeable, dissociated arrays and uses directed colored graphs to derive probability inequalities. This is a relevant earlier use of finite graph events, distinct from preserving exact finite word supports by cloning and Ramsey's theorem. Alon and Feldheim [Theorem 2 of the arXiv version](https://arxiv.org/abs/1402.1975v1) already use Ramsey theory to obtain a uniform positive probability of constant blocks for arbitrary sliding-window processes. Their argument selects one monochromatic sample; Lemma 2 clones prescribed types to preserve all occurring and forbidden words through a fixed length. Polishchuk and Positselski [Chapter 7, Sections 4, 7--8](https://doi.org/10.1090/ulect/037/07) give the one-dependence identity and a general Hilbert space representation, and derive probabilities from the run sequence; Borodin, Diaconis and Fulman [Theorem 4.1 and Corollary 7.3](https://doi.org/10.1090/S0273-0979-2010-01306-9) give determinantal formulas. Broman [Theorem 1.3](https://doi.org/10.1214/009117904000000595) proves that one-dependent determinantal processes associated with degree-one trigonometric polynomials are two-block factors. These describe broader probability identities or particular families, not the exact support classification proved here. We do not classify all one-dependent laws or all their shortest forbidden words.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/a002d41c15510bb214d061df2b4e0b1a2e9e064e/results/analysis-and-dynamical-systems/binary-two-block-supports/lean) verifies both counterexamples as actual stationary, one-dependent processes on the integers, the full support classification for arbitrary measurable two-block factors, the finite graph realizations (including full support), and both bounds for the minimum Hilbert space representation dimension for all stationary one-dependent laws with the designated shortest words, without additional theorem premises. Finite Ramsey theory is proved in the development, and the finite-alphabet bi-infinite i.i.d. laws are constructed via normalized Haar measure on a compact product of finite groups.

## AI Usage

OpenAI Dot identified the source question, developed the arguments, and prepared the exposition and formalization.

## AI Reviewers

Separate AI reviewers checked the source question and the mathematical argument; an independent Lean replay checked all nineteen modules.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis-and-dynamical-systems/binary-two-block-supports/note.pdf) gave the same classification and dimension formula. The revision clarifies the two clauses of the conjecture, the exact finite approximation, and the use of the residual space; it replaces the alternating construction's proof with a shorter argument using the classification, adds earlier related work, and records complete verification. The results are unchanged.

## References

- Jon Aaronson, David Gilat, Michael Keane, and Vincent de Valk. An algebraic construction of a class of one-dependent processes. *The Annals of Probability* 17(1):128–143, 1989. [DOI](https://doi.org/10.1214/aop/1176991499).
- Noga Alon and Ohad N. Feldheim. A note on general sliding window processes. *Electronic Communications in Probability* 19(66):1–7, 2014. [DOI](https://doi.org/10.1214/ECP.v19-3341), [arXiv:1402.1975v1](https://arxiv.org/abs/1402.1975v1).
- Alexei Borodin, Persi Diaconis, and Jason Fulman. On adding a list of numbers (and other one-dependent determinantal processes). *Bulletin of the American Mathematical Society* 47(4):639–670, 2010. [DOI](https://doi.org/10.1090/S0273-0979-2010-01306-9), [arXiv:0904.3740v1](https://arxiv.org/abs/0904.3740v1).
- Erik I. Broman. One-dependent trigonometric determinantal processes are two-block-factors. *The Annals of Probability* 33(2):601–609, 2005. [DOI](https://doi.org/10.1214/009117904000000595), [arXiv:math/0503654v1](https://arxiv.org/abs/math/0503654v1).
- Vincent de Valk. Hilbert space representations of $m$-dependent processes. *The Annals of Probability* 21(3):1550–1570, 1993. [DOI](https://doi.org/10.1214/aop/1176989130).
- Vincent de Valk. [One-dependent processes: two-block-factors and non-two-block-factors](https://ir.cwi.nl/pub/13206/13206D.pdf). CWI Tracts 85, Centrum voor Wiskunde en Informatica, Amsterdam, 1994.
- František Matúš. On two-block-factor sequences and one-dependence. *Proceedings of the American Mathematical Society* 124(4):1237–1242, 1996. [DOI](https://doi.org/10.1090/S0002-9939-96-03094-8).
- Alexander Polishchuk and Leonid Positselski. Hilbert series of Koszul algebras and one-dependent processes. In *Quadratic algebras*, University Lecture Series 37, pp. 133–152. American Mathematical Society, Providence, RI, 2005. [DOI](https://doi.org/10.1090/ulect/037/07).
- F. P. Ramsey. On a problem of formal logic. *Proceedings of the London Mathematical Society* 30(1):264–286, 1930. [DOI](https://doi.org/10.1112/plms/s2-30.1.264).
