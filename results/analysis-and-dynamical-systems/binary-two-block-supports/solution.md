# Forbidden Words in Binary Two-Block Factors

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026

## Abstract

We classify the supports of binary two-block factors of independent identically distributed inputs. Either every binary word occurs, or the support is specified by a single forbidden word. Up to exchange of the letters the possibilities are a constant run, two equal runs of ones separated by a single zero, and an odd alternating word. In particular $10101$ and $11011$ both occur as shortest forbidden words, disproving a conjecture of de Valk. We also determine the minimal representation dimension associated with each of the listed shortest words, even without assuming a block-factor representation.

## 1. The question and two counterexamples

A stationary binary process on $\mathbb Z$ is *one-dependent* if its past through time $i$ is independent of its future from $i+2$, for every $i$. This holds in particular for a *two-block factor*

$$
X_i=f(U_i,U_{i+1})
$$

of independent identically distributed inputs, with $f$ measurable. A finite word $w$ occurs if its probability $[w]$ is positive; otherwise it is forbidden. A shortest forbidden word is a minimal zero-cylinder in the terminology of de Valk [1, p. 143].

De Valk [1, Introduction, §12, no. 15; p. 156, no. 2] proposed that in the binary one-dependent case the only shortest forbidden words are constant words, $101$ and $010$. Here are two counterexamples with independent uniform inputs from $\{a,b,c\}$.

1. Output one precisely on the pairs $aa,ab,ba$. In $101$ the central zero must come from $bb$, since both its endpoints belong to $\{a,b\}$. Thus $10101$ is impossible: its middle one would also have to come from $bb$.

2. Output one precisely on $aa,bc$. Two consecutive ones require $aaa$. Consequently $11011$ is impossible: its zero would have to come from $aa$.

In each example every shorter word occurs, as the constructions in Section 4 will show.

**Theorem 1.** For a binary two-block factor, either all finite words occur, or there is one nonempty word $w$ such that a word occurs if and only if it does not contain $w$ as a contiguous subword. Up to exchanging zero and one, the possibilities for $w$ are exactly

$$
1^a,\qquad 1^a0\,1^a,\qquad 1(01)^a,\qquad a\ge1.
$$

The last two families agree at $a=1$. The classification concerns two-block factors, not all one-dependent processes. Their distinction is essential in general [2].

## 2. Reduction to finite colored graphs

A finite nonempty complete directed graph, including all loops, has a color zero or one on every ordered pair. A word is readable if it labels a walk, with repetitions allowed. This is the language of a two-block factor of uniform inputs on the vertex set.

**Lemma 2.** For each integer $L\ge1$, a binary two-block factor on an arbitrary input space has the same occurring words of length at most $L$ as some such finite graph.

*Proof.* For each occurring word of length at most $L$, take a separate tuple of independent inputs witnessing that word. Use distinct indices for all positions of all tuples. The joint event has positive probability. Prescribe also the colors $f(U_i,U_j)$ on every ordered pair of distinct indices, choosing one of the finitely many assignments that still has positive probability.

Regard the indices as types. Replace each type by $R$ independent copies, requiring the prescribed directed colors on all pairs of copies of distinct types, and imposing no requirement within a type. This event still has positive probability. Indeed, clone one type at a time. Conditional on all other variables, a positive conditional success probability for that variable becomes its $R$th power, and is still positive on a set of positive probability.

Almost surely no tuple of distinct indices among all these copies reads a forbidden word of length at most $L$, by independence and a finite union of null events. Choose a realization with this property and the prescribed colors. The argument requires distinct indices, not distinct values, so atoms cause no difficulty.

Order the copies within each type. Color each unordered pair there by the directed color from the earlier copy to the later one. For $R$ sufficiently large, finite Ramsey [3] gives a monochromatic subsequence of $L+1$ copies within every type. Use its color for the loop of that type, and use the prescribed colors between types. Every walk of length at most $L$ lifts to a tuple of distinct copies: use the chosen copies of each type in increasing order of occurrence. Thus even a loop is read in the required direction. No forbidden word of these lengths is introduced, and all original witnesses remain readable. □

## 3. Classification on a finite graph

Assume not every word is readable. Write $H$ for the vertices with a one-loop and $R$ for those with a zero-loop. Every pair $h\in H$, $z\in R$ has the same color in the two directions. Otherwise on these two vertices the edge color is precisely the loop color of the initial vertex or precisely that of the final vertex, giving all words.

The one-edges inside $R$ form an acyclic graph: a directed one-cycle there would allow every word by moving along the cycle for a one and waiting at a vertex for a zero. If $H$ is empty, let $\ell$ be the greatest length of a one-path in $R$, allowing length zero. The language then avoids precisely $1^{\ell+1}$. Each shorter run can start at the initial vertex of a fixed longest path and follow it for the required length; returning to the initial vertex is a zero-edge by acyclicity. Extra zeros use loops. The case $R$ empty follows by exchanging colors.

**Lemma 3.** If some pair between $H$ and $R$ has color one, all edges inside $R$ have color zero. The color-reversed assertion holds as well.

*Proof.* Fix $h\in H$, $z\in R$ with both cross edges of color one. A run of at least two ones can be read from $z$ to $z$ by visiting $h$ and waiting there as needed. Suppose there is a one-edge $u\to v$ inside $R$. Choose it incident with $z$ if possible. A single one can then use $u\to v$. All these runs can be joined by any positive number of zeros. Indeed $v\to u$ is zero by acyclicity. Also $z\to u$ and $v\to z$ are zero: if the selected edge touches $z$ these are a loop and a reverse edge, and otherwise no internal one-edge touches $z$. All waiting is at zero-loops. This would give every word. □

If all cross pairs have color zero, the lemma implies that all internal edges of $H$ have color one. A run of at least $a=\ell+1$ ones, where $\ell$ is the maximum one-path length in $R$, must lie in $H$. Thus $1^a0\,1^a$ is forbidden. Conversely, put each such long run on a one-loop of $H$. Realize every shorter run by a terminal subpath of a fixed longest one-path in $R$. Its last vertex $s$ has no outgoing one-edge. A single zero between runs is possible unless both runs are long: cross edges are zero, and $s$ sends only zeros. For two or more zeros use $s$ at all intermediate vertices, since each run ends in $H$ or at $s$. Leading and trailing zeros are handled in the same way. This proves the claimed language. All cross pairs of color one give the complementary case.

It remains to treat the case where both cross colors occur. By Lemma 3, each class is internally monochromatic in its own loop color. The sets of one-neighbors in $H$ of vertices in $R$ are nested. Otherwise two incomparable sets give two vertices of each class with cross colors one on the diagonal and zero off the diagonal. Every one of those four vertices then has outgoing edges of both colors within that set, again giving every word.

There is therefore a vertex $h_*$ in $H$ adjacent in color one to every vertex with any outgoing one-edge: choose it in the smallest nonempty one-neighborhood from $R$. Similarly there is a vertex $z_*$ universal for the vertices with any outgoing zero-edge. All edges are now symmetric.

Take any forbidden word minimal under contiguous subword inclusion. It cannot have the form $P11S$: walks for $P1$ and $1S$ exist, and replacing the common middle vertex by $h_*$ joins the walk for $P$ to that for $S$ by two one-edges. The same argument with $z_*$ rules out $00$. The word must alternate.

Finally, if such a word starts with one, a walk for the suffix after that one must start at a vertex having only incoming zeros. If any minimal forbidden word ends with zero, its prefix before that zero must end at a vertex having only outgoing ones. The edge from the latter vertex to the former gives a contradiction. The reversed colors give the other exclusion. Thus all minimal forbidden words have the same initial and final color. Alternating words with those endpoints are comparable by inclusion, so exactly one minimal forbidden word exists.

This proves the classification on finite graphs. For a general two-block factor with a shortest forbidden word $w$, apply Lemma 2 for every $L\ge |w|$. In each finite graph the unique forbidden pattern must be $w$, since $w$ is missing and every shorter word occurs. Taking $L$ arbitrarily large gives the full language.

## 4. Realizing all the languages

The full language is given by outputting the first of two independent fair bits. For $1^a$, take a chain on $a$ vertices with exactly the successive forward edges colored one. For $1^a0\,1^a$, add one further vertex whose loop is one and whose edges to and from the chain are zero. All unspecified edges, including the chain loops, have color zero. The finite-graph arguments above give exactly the asserted languages.

For the alternating family use independent uniform inputs from $\{0,\ldots,m-1\}$ and put

$$
X_i=\min(U_i,U_{i+1})\bmod 2.
$$

We prove by induction on $m\ge1$ that this language avoids precisely $w_m=1(01)^{m-1}$. For $m=1$ only zero is possible. For $m\ge2$ view a proposed word as coloring the successive edges of a path. Mark all vertices incident to a one-edge. Each marked vertex must receive an input of at least one. Assign zero to all unmarked vertices, thereby realizing all edges touching one of them.

Each maximal interval of consecutive marked vertices starts and ends with a one-edge, and every zero-edge inside is flanked by one-edges. Indeed a marked endpoint of a zero-edge must be incident to a one-edge on the opposite side. Within each interval, subtracting one from the required input labels complements every output and leaves $m-1$ levels. By induction the sole obstruction is an occurrence of $0(10)^{m-2}$ in the original interval. Both of its ends are zero-edges, so this is equivalent to an occurrence of $w_m$ after including the flanking ones. Conversely every appearance of $w_m$ has all its vertices marked. The intervals can be labeled independently because all remaining edges touch unmarked vertices. This finishes the induction and proves Theorem 1.

## 5. Representation dimensions

The following statement uses only one-dependence, not a two-block representation. In de Valk's convention [1, p. 123], a finite-dimensional Hilbert space representation has column vectors $x,y$ and real matrices $A_0,A_1$ with

$$
x^{\mathsf T}y=1,\qquad A_0+A_1=yx^{\mathsf T},\qquad
 [w]=x^{\mathsf T} A_{w_1}\cdots A_{w_n}y.
$$

Its minimal dimension is the least possible dimension of the underlying space.

**Theorem 4.** For a stationary one-dependent binary process with a shortest forbidden word $1^a$, $1^a0\,1^a$, or $1(01)^a$, the minimal dimension is respectively $a$, $a+1$, or $a+1$. This holds also after exchanging colors.

*Proof.* We give the needed rank argument, refining the length bound of de Valk [1, Theorem 5.1]. Let $V$ be the real span of the functions $f_v(u)=[uv]$ on finite words, including the empty word. Define $A_b f_v=f_{bv}$, which is well-defined since $(A_b f_v)(u)=f_v(ub)$. Put $y=f_\varnothing$, $\phi(f)=f(\varnothing)$. One-dependence gives $A_0+A_1=y\phi$ on $V$. A forbidden word has zero operator product since every extension on both sides has probability zero. Each $A_b$ has nullity at most one: if $A_b f=0$ and $\phi(f)=0$, both letter operators kill $f$, so $f$ vanishes on every word.

Nullity is subadditive under products, hence $V$ is finite dimensional. Its dimension is minimal: it gives a representation, and any representation factors the matrix $([uv])_{u,v}$ through its space. Write $A=A_1$, $B=A_0$. Since the forbidden word begins with one and the remaining suffix occurs, $A$ has nonzero kernel. The image of $A$ cannot contain $y$, as $V$ is spanned by $y,Ay,A^2y,\ldots$ by $B=y\phi-A$. Thus $B$ is invertible: $Bf=0$ gives $Af=y\phi(f)$, forcing $\phi(f)=0$ and then $f=0$. It follows that $\dim V$ is at most the number of ones in the forbidden word.

For $1^a$, the matrix $([1^{i+j}])_{0\le i,j<a}$ has a positive antidiagonal and zeros beyond it, giving the lower bound $a$. For $1(01)^a$, the same applies to $([(10)^{i+j}])_{0\le i,j\le a}$, since $(10)^a$ occurs but $(10)^{a+1}$ contains the forbidden word. This gives $a+1$.

For $1^a0\,1^a$, put $r_i=[1^i]$. The rank of $(r_{i+j})_{i,j\ge0}$ equals $\dim V$, since not only the columns $A^j y$ but also the rows $\phi A^i$ span the respective spaces: expand every $B$ as $y\phi-A$ in the generating vectors and the word evaluations. For $u,v\ge a$, one-dependence across the zero position gives

$$
r_{u+v+1}=r_u r_v .
$$

In particular $r_a,r_{a+1}>0$ by minimality. Comparing the expressions with indices $(u+1,a)$ and $(u,a+1)$ gives $r_{u+1}=t r_u$ for $u\ge a$, with $t=r_{a+1}/r_a$. The equality $r_{2a+1}=r_a^2$ now gives $r_n=t^{n+1}$ for all $n\ge a$. Also $r_{a-1}>t^a$ since $[1^{a-1}0\,1^a]>0$. The Hankel matrix is the sum of the rank-one matrix $(t^{i+j+1})$ and a matrix supported on the leading $a$-by-$a$ block with nonzero antidiagonal and zeros beyond it. Its rank is exactly $a+1$: the column at index $a$ spans the geometric part, and subtracting suitable multiples of it from the first $a$ columns leaves the invertible block. □

**AI usage.** OpenAI Dot developed the arguments and drafted this note.

## References

1. V. de Valk. [One-dependent processes: two-block-factors and non-two-block-factors](https://ir.cwi.nl/pub/13206). CWI Tract 85, 1994. [Introduction, p. 23, no. 15](https://ir.cwi.nl/pub/13206/13206D.pdf#page=27); [Conjectures and open problems, p. 156, no. 2](https://ir.cwi.nl/pub/13206/13206D.pdf#page=160).

2. J. Aaronson, D. Gilat, M. Keane and V. de Valk. [An algebraic construction of a class of one-dependent processes](https://www.jstor.org/stable/2244201). Ann. Probab. 17 (1989), 128–143.

3. F. P. Ramsey. [On a problem of formal logic](https://doi.org/10.1112/plms/s2-30.1.264). Proc. London Math. Soc. (2) 30 (1930), 264–286.
