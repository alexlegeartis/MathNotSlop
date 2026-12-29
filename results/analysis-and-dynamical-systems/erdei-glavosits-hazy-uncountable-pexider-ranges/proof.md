# Continuum-sized ranges of the sum-product functional equation (2023)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract
A positive real subsemiring $A$ can satisfy $A+A=A=A\cdot A$ and carry a Borel map $F:A\to\mathbb R$ whose image has cardinality continuum, with $F(x+y)=F(xy)=\max\{F(x),F(y)\}$. This resolves the uncountable-range problem of Erdei, Glavosits and Házy and its continuum-sized reprise.

## Original questions
Erdei, Glavosits and Házy's [Problem 5.1, pp. 782–783](https://dea.lib.unideb.hu/server/api/core/bitstreams/a8abb59f-e619-4a10-bf27-94cb35196fc3/content#page=11) asks for $A\subseteq(0,\infty)$ closed under addition and multiplication and functions $f:A+A\to Y$, $g:A\cdot A\to Y$ satisfying $f(x+y)=g(xy)$ for every $x,y\in A$, such that:

> “the ranges of these functions are uncountable.”

The paper appeared online on 16 October 2023 and in the 2024 journal volume. A [December 2023 survey by Glavosits, Erdei and Házy, §8, p. 10](https://ojs.uni-miskolc.hu/index.php/multi/article/download/2324/2021/11246#page=8) strengthens the requirement to continuum-sized ranges. We address both formulations with a single construction.

## Result

There exists an $F_\sigma$ set $A\subseteq(0,\infty)$ satisfying the stronger equalities
$$
 A+A=A=A\cdot A
$$
and a Borel map $F:A\to\mathbb R$ whose image has cardinality $2^{\aleph_0}$, such that
$$
 F(x+y)=F(xy)=\max\{F(x),F(y)\}\quad (x,y\in A).
$$
In particular set $f=g=F$, or compose these maps with a common map into an uncountable target $Y$. Every prescribed nonempty $Y$ with $|Y|\le 2^{\aleph_0}$ can in fact be the exact common range of functions on the same $A$; for $|Y|>2^{\aleph_0}$ a common range of size continuum is obtained. The Borel assertion is for the specifically exhibited real-valued map and not asserted for arbitrary sets $Y$, which need not have a topology.

## Proof

### A compact perfect set of free real generators

There is a compact perfect set $B\subset(1,2)$ algebraically independent over $\mathbb Q$. This is classical (Mycielski, 1964, §4(2)). The following nested-interval construction is included for completeness.

Enumerate all nonzero rational polynomials in a positive finite number of indeterminates as $P_1,P_2,\ldots$, recording arity $r_j$. Begin with a compact nondegenerate interval $I_\varnothing\subset(1,2)$. At stage $n$, each of the $2^{n-1}$ preceding nondegenerate intervals is to have two disjoint nondegenerate closed children strictly inside it. First select disjoint open subintervals for all $2^n$ children, of lengths at most $2^{-n}$. In the product of those $2^n$ open intervals, avoid the zero sets of every polynomial $P_j$ with $j\le n$, substituted into every ordered tuple of distinct child-coordinate indices of length $r_j\le2^n$. Each resulting polynomial in the $2^n$ coordinates is nonzero, since the substitution uses distinct variable indices. The zero set of a nonzero polynomial has empty interior (e.g. by iterating the univariate fact); it is closed. A finite union of these sets is nowhere dense, so there is a vector of centers in the product avoiding all of them. Shrink around these centers to nondegenerate compact children, short enough that every relevant polynomial is nonzero throughout the corresponding product of closed child intervals. This is possible by continuity and finitely many constraints. Keep the children disjoint and strictly inside their parents.

The intersection $B$ of the successive finite unions of closed children is compact, nonempty, and homeomorphic to the binary sequence space: each branch gives a unique point, distinct branches give different points, and the lengths tend to zero. Consequently it is perfect of size continuum. Given different $b_1,\ldots,b_r\in B$ and any nonzero rational polynomial in $r$ variables, choose a stage after the points lie in distinct children and its polynomial appears in the first $n$ constraints. Their evaluation is nonzero. This is precisely algebraic independence of $B$.

### A positive polynomial semiring and a support map

Let $\mathbb Q_{\ge0}[X_b:b\in B]$ be the subset with nonnegative rational coefficients, each polynomial depending on finitely many formal variables. Remove the zero polynomial. Evaluation $X_b\mapsto b$ is injective on the entire rational polynomial ring: the difference of distinct polynomials depends on finitely many distinct members of $B$ and is nonzero by algebraic independence. Let $A$ be the set of values of all nonzero polynomials with nonnegative rational coefficients. They evaluate strictly positively, because every $b>1$ and all nonzero coefficients are positive. Sums and products remain nonzero of this form. Moreover $A$ contains 1 and is closed under multiplication by every positive rational, so each $a\in A$ equals $a\cdot1$ and $a/2+a/2$, proving $A\cdot A=A+A=A$.

For a nonzero polynomial $P$, write $S(P)\subseteq B$ for the finite set of labels of variables having positive exponent in at least one monomial with nonzero coefficient. Since there is no cancellation under addition and multiplication of these polynomials,
$$
 S(P+Q)=S(P)\cup S(Q),\qquad S(PQ)=S(P)\cup S(Q).
$$
For multiplication, if a variable occurs in $P$ take a monomial of $P$ containing it and any monomial of the nonzero $Q$; their product has this variable and a positive coefficient, and contributions can only increase the coefficient. Similarly for variables in $Q$. No other variables can occur. The sum argument is immediate because all coefficients are nonnegative.

Define
$$
 F(P(b:b\in B))=\begin{cases}
 0,& S(P)=\varnothing,\\
 \max S(P),& S(P)\ne\varnothing .
 \end{cases}
$$
Injective evaluation gives well-definedness. Since $B\subset(1,2)$, both support-union identities yield
$$
 F(x+y)=\max\{F(x),F(y)\}=F(xy).
$$
The common image is exactly $B\cup\{0\}$: $F(b)=b$ for $b\in B$ and $F(1)=0$, and every output is one of these. In particular these values occur on the actual source domains $A+A$ and $A\cdot A$, which both equal $A$. 

### Descriptive regularity

For each $m\ge1$, enumerate nonzero polynomials $P\in\mathbb Q_{\ge0}[T_1,\ldots,T_m]$ in which each variable occurs with positive degree in at least one monomial. These families are countable. The evaluation set $P(B^m)$ is compact by continuity and the compactness of $B^m$. It is permitted here for coordinates $b_i$ to repeat; the resulting polynomial in the distinct variables still contains every distinct label because no coefficient cancels. Its support is exactly $\{b_1,\ldots,b_m\}$. The union of these compact evaluation sets and the positive rational constants is precisely $A$, so $A$ is $F_\sigma$ in $\mathbb R$. For any closed $C\subseteq\mathbb R$,
$$
 \{x\in A:F(x)\in C\}
 =\bigcup_{m,P}P\bigl(\{(b_1,\ldots,b_m)\in B^m:\max_i b_i\in C\}\bigr)
 \ \cup\ (\mathbb Q_{>0}\text{ if }0\in C).
$$
Each inner set is closed in a compact product and each image under $P$ is compact. Positive rationals are a countable union of singletons. The reverse and forward inclusions follow from the support formula even with repeated coordinates and the uniqueness of the evaluated formal polynomial. Thus inverse images of all closed sets are $F_\sigma$, proving Borel measurability (in fact this gives the stronger closed-preimage property directly).

### Arbitrary targets

Given any uncountable set $Y$, choose a map $\eta:B\cup\{0\}\to Y$ with image of cardinality $\min(|Y|,2^{\aleph_0})$; this exists by the equality of cardinalities and ordinary choice. Set $f=\eta\circ F|_{A+A}$ and $g=\eta\circ F|_{A\cdot A}$. Both ranges are uncountable, and $f(x+y)=g(xy)$ for every $x,y\in A$. This answers Problem 5.1 for any possible uncountable target; a countable target cannot meet its explicit range requirement. Taking $Y=\mathbb R$ and the original $F$ (or choosing a common continuum-sized image in any $Y$ of sufficient cardinality) answers the stronger December continuum formulation. 



## Related work
The original paper's Theorem 5.1 and its proof (pp. 780–782), also presented as Theorem 7.1 of the December survey, already give countably infinite ranges by assigning the largest prime index in a positive rational multiquadratic representation. The largest-support label is thus inherited from that construction. The present argument uses free polynomial generators indexed by a perfect algebraically independent set to attain continuum-sized ranges. The existence of such a set is classical: Mycielski’s [1964 article](https://doi.org/10.4064/fm-55-2-139-147), p. 139, credits von Neumann, and §4(2), p. 144, establishes a more general independent-set theorem.

The constancy result of Glavosits and Lajkó (2016) concerns positive parts of ordered fields; our semiring is not of that form. Ji and Qiu’s paper, published online in December 2026, has an abstract concerning a classification over fields rather than this positive-semiring existence problem. We distinguish its stated scope without claiming a comparison with every result in the inaccessible full text.

## AI Usage
OpenAI Dot developed the positive-polynomial construction and mathematical argument.

## AI Reviewers
A separate OpenAI Dot reviewer independently checked the proof, the exact original questions, and the scoped literature comparison. No human peer review or formal verification of this note is claimed.

## References
1. P. Erdei, T. Glavosits and A. Házy. *On the functional equation $f(x+y)=g(xy)$*. Aequationes Mathematicae, 98:773–786, 2024. Published online 16 October 2023. [DOI](https://doi.org/10.1007/s00010-023-01004-6).
2. T. Glavosits, P. Erdei and A. Házy. *Variations on a theme*. Multidiszciplináris Tudományok, 13(4):3–11, 2023. [DOI](https://doi.org/10.35925/j.multi.2023.4.1).
3. J. Mycielski. *Independent sets in topological algebras*. Fundamenta Mathematicae, 55:139–147, 1964. [DOI](https://doi.org/10.4064/fm-55-2-139-147).
4. T. Glavosits and K. Lajkó. *Pexiderization of some logarithmic functional equations*. Publicationes Mathematicae Debrecen, 89(3):355–364, 2016. [DOI](https://doi.org/10.5486/PMD.2016.7563).
5. H. Ji and D. Qiu. *A complete classification of a functional equation over fields*. Aequationes Mathematicae, 101, Article 3, 2027. Published online 12 December 2026. [DOI](https://doi.org/10.1007/s00010-026-01348-9).
