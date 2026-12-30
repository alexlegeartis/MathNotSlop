# Closed images do not increase Cairns's cohesion (1994)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## Abstract

A continuous closed surjection cannot increase Cairns's ordinal cohesion: if the domain has defined cohesion, so does the range, and its cohesion is no larger. The proof uses the boundary of the inverse image of a closed nowhere dense set and transfinite induction. It extends Cairns's results for open and perfect maps to arbitrary closed surjections, answering the closed-map branch of his 1994 question. The quotient-map branch is explained by earlier results of Franklin and Cairns.

## Original questions and theorem

Cairns introduced an ordinal invariant of $T_1$ spaces called cohesion in his 1994 article [1], motivated by Arhangel'skii's absolute dimension [3]. He established that continuous open and perfect surjections do not raise cohesion. Question 6.4 in that article (p. 58) asks:

> Is there a closed (or even, just a quotient) map which raises cohesion?

His 1995 Oxford thesis [2, §3.7, Question 3.2, p. 68] asks explicitly:

> Is cohesion preserved under closed maps? quotient maps?

Here preservation means nonincrease of defined cohesion, as in Cairns's mapping theorems. We prove that every continuous closed surjection has this property, without a compactness requirement on fibers. The quotient examples already follow from Franklin's representation theorem and Cairns's earlier calculations, as recalled below.

**Theorem.** Let $X,Y$ be $T_1$ spaces and $f:X\to Y$ a continuous closed surjection. If $\operatorname{coh}X$ is defined, then $\operatorname{coh}Y$ is defined and
$$
\operatorname{coh}Y\leq\operatorname{coh}X.
$$

## Definitions and hereditary inequality

Use Cairns's definition (1994, §2, p. 39; 1995, §3.1, pp. 46–47). The symbol $-1$ is placed below all ordinals, and $\operatorname{coh}X=-1$ iff $X=\varnothing$. For an ordinal $\alpha$, $\operatorname{coh}X\leq\alpha$ means that every nowhere dense subspace $A$ of $X$ has defined cohesion strictly less than $\alpha$ (empty subspaces have rank $-1$). The cohesion, if defined, is the least such bound. A nonempty $T_1$ space has cohesion 0 iff it is discrete (Cairns, Prop. 2.2).

We recall Cairns's hereditary bound (1994, Prop. 2.1, p. 39; 1995, Prop. 3.1.2, pp. 46–47): if $A\subseteq X$ and $\operatorname{coh}X\leq\alpha$, then $\operatorname{coh}A\leq\alpha$. Indeed a subset nowhere dense in $A$ is nowhere dense in $X$: if $U$ is nonempty open in $X$ and included in $\operatorname{cl}_X B$, where $B\subseteq A$, then $U$ meets $B$, and the nonempty relative open set $U\cap A$ is contained in $\operatorname{cl}_A B$. This contradicts nowhere density in $A$. Applying the recursive definition gives the hereditary assertion.

## A boundary-lifting lemma

Let $f:X\to Y$ be a continuous closed surjection and let $D$ be a closed nowhere dense subset of $Y$. Put
$$E=f^{-1}(D),\qquad B=E\setminus\operatorname{int}_X E=\partial_X E.$$
Then $B$ is closed and nowhere dense in $X$, and the restriction
$$f|_B:B\to D$$
is a continuous closed surjection.

To prove this, continuity makes $E$ closed. The boundary $B$ is closed and has empty interior, since every open set contained in $E$ lies in its interior. Also $f(B)\subseteq D$. If $y\in D\setminus f(B)$, its nonempty fiber lies entirely in $\operatorname{int}_X E$. Closedness of $f$ then makes
$$V=Y\setminus f(X\setminus\operatorname{int}_X E)$$
an open neighborhood of $y$. Every point of $V$ has all its preimages in $\operatorname{int}_X E$, and by surjectivity has at least one such preimage; hence $V\subseteq D$. This contradicts the nowhere density of $D$. Thus $f(B)=D$. Any relatively closed subset of $B$ is closed in $X$, because $B$ itself is closed, and its image under the restriction is closed in $Y$ and therefore in $D$. This proves the claimed properties including the empty-set case.

The elementary open-neighborhood property of a closed surjection is classical. One can equivalently use the familiar identity $f(\operatorname{cl}_X f^{-1}(S))=\operatorname{cl}_Y S$ for every $S\subseteq Y$: continuity gives one inclusion and closedness the reverse. Taking $S=Y\setminus D$ and using saturation of $f^{-1}(D)$ gives $f(B)=D\cap\operatorname{cl}_Y(Y\setminus D)=D$. The closure identity is standard; the point here is that the restriction to this boundary remains a closed surjection.

## Proof of the closed-image theorem

We prove by transfinite induction on $\alpha\in\{-1\}\cup\operatorname{Ord}$ that every continuous closed surjection from a space with cohesion at most $\alpha$ has range of cohesion at most $\alpha$.

The case $\alpha=-1$ follows from surjectivity. Fix an ordinal $\alpha\geq0$ and assume the result for every smaller bound (including $-1$). Let $f:X\to Y$ be a continuous closed surjection with $\operatorname{coh}X\leq\alpha$. Take an arbitrary nowhere dense subset $C$ of $Y$ and let $D=\operatorname{cl}_Y C$. Then $D$ is closed and nowhere dense in $Y$. Apply the lemma to get a closed nowhere dense subspace $B$ of $X$ and a continuous closed surjection $f|_B:B\to D$. The defining inequality for $X$ gives an actual bound $\beta=\operatorname{coh}B<\alpha$; this includes the case $B=\varnothing$ with $\beta=-1$. By the induction hypothesis,
$$\operatorname{coh}D\leq\beta<\alpha.$$
By the hereditary inequality, $\operatorname{coh}C\leq\operatorname{coh}D<\alpha$. This holds for every nowhere dense subspace $C$ of $Y$, establishing $\operatorname{coh}Y\leq\alpha$.

No assumption about a largest ordinal below $\alpha$ is needed: the specific $B$ determines its own $\beta<\alpha$. The argument therefore works without change at successor and limit stages. In particular at $\alpha=0$, a nonempty $D$ would contradict surjectivity from the empty boundary; this is also consistent with the elementary fact that any closed surjective image of a discrete space is discrete. Evaluating at the actual cohesion of $X$ proves the theorem.

In comparison, Cairns's Theorem 5.1 (1994, pp. 55–56) handles open maps by showing the entire inverse image of a nowhere dense set is nowhere dense. His Theorem 5.4 (1994, pp. 56–57) uses existence of a closed irreducible restriction of a perfect map (Lemma 5.3) to make the entire inverse image nowhere dense. We instead take only the boundary of the pullback. This takes away the need for either openness or compact fibers, and is the specific extension of the earlier argument.

## The quotient branch: consequences of earlier results

Let $S=\{0\}\cup\{1/n:n\geq1\}$ with the usual real topology, and let $Y=S^2$. The set of nonisolated points of $Y$ is
$$D=(S\times\{0\})\cup(\{0\}\times S).$$
It is closed and nowhere dense, since all points with both coordinates nonzero are isolated and dense. In $D$ the only nonisolated point is $(0,0)$, whose singleton is closed nowhere dense. Hence the Cantor–Bendixson scattered lengths of $S,D,Y$ are respectively 2,2,3. Cairns's Theorem 3.2 (1994, pp. 45–46) gives their cohesions as respectively 1,1,2. Alternatively, each nowhere dense subset of $D$ is contained in the singleton $(0,0)$, and each nowhere dense subset of $Y$ is contained in $D$, so the same values follow directly from the definition.

Let $\mathcal A=C(S,Y)$ be the set of all continuous maps from $S$ to $Y$. Form the topological disjoint sum
$$X=\coprod_{a\in\mathcal A} S_a,$$
each $S_a$ a copy of $S$, and define $q:X\to Y$ on that summand by $q|_{S_a}=a$. Constant maps give surjectivity; continuity holds on all summands. To prove quotientness, suppose $q^{-1}(U)$ is open in $X$ but $U\subseteq Y$ is not open. In the first-countable target $Y$, choose $y\in U$ and a sequence $y_n\in Y\setminus U$ converging to $y$. The map $a:S\to Y$ sending $0$ to $y$ and $1/n$ to $y_n$ is continuous. Its summand contradicts openness of $a^{-1}(U)=\{0\}$ in $S$. Thus $U$ is open iff $q^{-1}(U)$ is open, as claimed. This is the standard construction of Franklin, Proposition 1.12 (1965), p. 112, for sequential spaces, reproduced here in the first-countable case for completeness.

Each summand $S_a$ is clopen in $X$. If $A\subseteq X$ is nowhere dense, its intersection with each summand is nowhere dense there, so contains at most the single nonisolated point of that summand. Consequently $A$ is discrete, giving $\operatorname{coh}X\leq1$. A limit point of any summand is a nonempty nowhere dense singleton in $X$, so $\operatorname{coh}X=1$. The sum is metrizable (use the usual bounded metric on each component and distance 2 between components), locally compact, and Tychonoff. This gives a quotient $q$ from cohesion 1 to cohesion 2, answering the raising question positively for quotient maps. By the preceding theorem $q$ is not closed.

The same construction works for the first-countable target $Y=\mathbb Q$. Cairns's Theorem 2.7 (1994, p. 42) already proves that cohesion is undefined on $\mathbb Q$. Thus quotient maps need not even preserve *definedness* of cohesion, which also addresses the wording of the 1995 thesis.

## Related work and scope

The invariant, the hereditary inequality, the computation of cohesion for scattered spaces, and the monotonicity results for open and perfect maps are due to Cairns [1, 2]. The inspiration from Arhangel'skii [3] is an ordinal dimension of a different kind. The boundary-lifting lemma uses only the familiar neighborhood property of closed maps; the contribution here is its application to Cairns's transfinite recursion. The quotient counterexamples are consequences of Franklin [4, Proposition 1.12, p. 112] and Cairns's Theorems 2.7 and 3.2, not a separate new result.

## References

1. P. A. Cairns, *Cohesion in Topological Spaces*, Topology Proceedings 19 (1994), 37–61. [Question 6.4, p. 58](http://topology.nipissingu.ca/tp/reprints/v19/tp19003.pdf#page=23); [journal volume](https://topology.nipissingu.ca/tp/reprints/v19/r2.htm).
2. P. A. Cairns, *Boundary properties and construction techniques in general topology*, D.Phil. thesis, University of Oxford, 1995. [DOI](https://doi.org/10.5287/ora-x5bbaejdd); [Question 3.2, p. 68](https://ora.ox.ac.uk/objects/uuid%3Ab0235cac-0478-47a8-858a-5e195d257770/files/m96c148f916a5798eb01ac9d8856e36ba#page=69).
3. A. V. Arhangel'skii, *Cleavability over reals*, Topology Appl. 48 (1992), 163–178. [Publisher](https://www.sciencedirect.com/science/article/pii/016686419290024T).
4. S. P. Franklin, *Spaces in which sequences suffice*, Fund. Math. 57 (1965), 107–115. [DOI](https://doi.org/10.4064/fm-57-1-107-115); [Proposition 1.12, p. 112](https://matwbn.icm.edu.pl/ksiazki/fm/fm57/fm5717.pdf#page=4).

## AI Usage

OpenAI Dot developed the closed-image proof and exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original questions, mathematical proof, and related literature.
