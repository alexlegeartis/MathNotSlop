# Nondegenerate closure triangles in uniform contexts (2007)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## Original question

Gábor Czédli, [*2-uniform congruences in majority algebras and a closure operator*](https://doi.org/10.1007/s00012-007-2021-5), Algebra Universalis 57(1) (2007), 63–73, conjecture at the end of the paper ([author PDF p. 10](https://www.math.u-szeged.hu/~czedli/m/publ.pdf/czedli_2-uniform-congruences-in-majority-algebras-and-a-closure-operator.pdf#page=10)). The original asks for a nondegenerate triangle in every finite uniform indecomposable subdirect context whose two sides have at least three elements and whose relation is not the full Cartesian product.

## Notation

Represent a context by its simple bipartite incidence graph $G$ on disjoint vertex classes $A^{(0)},A^{(1)}$. Subdirectness means no isolated vertices; indecomposability then means connectedness, since disconnected components give separate diagonal blocks in the relation, and conversely. Uniformity is constant degree separately on each side.

For a vertex $v$, $N(v)$ is its neighbor set; for any set $S$, write $N(S)=\bigcup_{v\in S}N(v)$. For $X$ on one side write $X^\perp$ for the common-neighbor set. Let $C_0(X)=(X^\perp)^\perp$, and $\Psi(X)$ be the collection of images of maps selecting one neighbor of every member of $X$. The source's closure pair is determined by


$$
C_{n+1}(X)=C_n(X)\cap\bigcap_{Y\in\Psi(X)}N(C_n(Y)),\qquad
 C(X)=\bigcap_{n\ge0}C_n(X).
$$


Each closure is taken on its appropriate side. Source Lemma 1 establishes that these are closure operators decreasing in $n$. A nondegenerate triangle is a triple $a,b,c$ in one side whose three pair closures have empty intersection.

## Theorem

Every finite connected noncomplete bipartite graph whose degrees are constant separately on both sides contains a nondegenerate triangle for $C$.

## Proof

The decreasing closure maps stabilize simultaneously in a finite context. Consequently


$$
C(X)\subseteq N(C(Y))\qquad(Y\in\Psi(X)). \tag{1}
$$


Every neighbor set $N(v)$ is also $C$-closed because it is Galois-closed: $v$ is a common neighbor, forcing $C_0(N(v))=N(v)$.

Choose a root $r$ with a nonneighbor in the opposite class. Let $T$ be its twin class, the vertices with neighbor set $N(r)$. Equal degrees on the root side give


$$
C_0(T)=\{x:N(r)\subseteq N(x)\}=T,
$$


so $T$ is $C$-closed. Write $\delta(x)=\operatorname{dist}_G(x,T)$, and let


$$
B_j=\{x:\delta(x)\le j,\ \delta(x)\equiv j\pmod2\}.
$$


Each $B_j$ lies on a single side. We show by induction that every $B_j$ is $C$-closed. The base is $B_0=T$. For $j\ge1$, every vertex of $B_j$ at positive distance from $T$ has a neighbor one step nearer, hence in $B_{j-1}$. If the distance is zero, $j$ is even and at least 2, and any neighbor of the vertex belongs to $B_{j-1}$. Choose such neighbors with image $Y\subseteq B_{j-1}$. If $B_{j-1}$ is closed, (1) gives


$$
C(B_j)\subseteq N(C(Y))\subseteq N(B_{j-1})\subseteq B_j.
$$


The last containment uses the distance bound and parity along an edge. Extensivity gives $C(B_j)=B_j$.

Choose $u$ at maximal distance $d=\delta(u)$. The nonneighbor of $r$ is a nonneighbor of all $T$, so $d\ge3$. All neighbors $v\in N(u)$ have distance $d-1$. Put $B=B_{d-2}$, a nonempty closed set on the side of $u$. Every $N(v)$, $v\in N(u)$, meets $B$: follow a shortest path from $v$ to $T$ one step.

However


$$
B\cap\bigcap_{v\in N(u)}N(v)=\varnothing. \tag{2}
$$


Otherwise some $w\in B$ has $N(u)\subseteq N(w)$, and equal degrees force equality. Twins not belonging to $T$ have equal distances to $T$ (use the first neighbor on either shortest path as a neighbor of the other twin); if one belongs to $T$, both do. Hence $\delta(w)=d$, impossible for $w\in B$.

Let $V\subseteq N(u)$ be inclusion-minimal with the intersection in (2) empty when restricted to $V$. It has at least two members. For distinct $v_1,v_2\in V$, minimality supplies


$$
b\in B\cap\bigcap_{v\in V\setminus\{v_1\}}N(v),\qquad
 c\in B\cap\bigcap_{v\in V\setminus\{v_2\}}N(v).
$$


The witnesses cannot coincide, as that would put their common point in the full intersection. Write $a=u$, distinct from both. Each closed $N(v)$, $v\in V$, contains $a$ and at least one of $b,c$. Thus


$$
C(\{a,b\})\cap C(\{a,c\})\subseteq \bigcap_{v\in V}N(v).
$$


Since $C(\{b,c\})\subseteq B$, the triple intersection is empty by minimality. This proves the conjecture.

## Algebraic consequence

A majority term satisfies $m(x,x,y)=m(x,y,x)=m(y,x,x)=x$. Let $A$ be a finite majority algebra in which $\alpha,\beta,\alpha\wedge\beta$ are uniform congruences. Passing to the quotient by their meet gives uniform congruences of trivial meet. Restrict to a block of their join in the idempotent majority reduct; the map into the product of the two congruence quotients is injective by the trivial meet. The image is a uniform connected subdirect incidence context. If noncomplete, our theorem produces a nondegenerate triangle, whereas source Proposition 3 puts the majority value of the three vertices in all three pair closures. This is impossible. The context is complete, which is exactly permutability of the congruence pair on the join block; lifting through the meet gives the result. In particular finite uniform majority algebras are congruence permutable. This is the consequence already envisaged by the original paper, not a second claimed historical resolution.

## Related work

The original Proposition 2 establishes the 2-uniform case using closed arcs of a cycle. The 2009 Problem 1 and 2011 Problem 8 reprises omit the explicit exclusion of the complete context; the literal complete case has no nondegenerate triangle, so the original noncomplete restriction is essential.

The underlying graph obstruction is a known consequence of the half-ball Helly characterization by Bandelt–Dählmann–Schütte (1987); see Bandelt–Chepoi (2008), §3.2 Theorem 3.3(a),(e), author PDF pp. 12–13. A Helly bipartite graph must have a second common neighbor in the interval $I(r,u)$ of the neighbors of $u$ lying in that interval when $d(r,u)\ge3$. For a farthest $u$ all its neighbors lie there, giving a strictly nearer twin if degrees are uniform. Siggers (2022), Lemma 4.2 and Claim 4.3, establishes an efficient dismantling under an actual three-ary near-unanimity graph polymorphism. Our additional step is proving that the recursively defined $C$ itself closes parity balls and constructing a witness triple, without assuming any compatible majority operation. Neither the known graph obstruction nor the general algebraic consequences of graph polymorphism theory are claimed as new.

## References

1. Gábor Czédli. *2-uniform congruences in majority algebras and a closure operator*. Algebra Universalis 57(1) (2007), 63–73. [DOI:10.1007/s00012-007-2021-5](https://doi.org/10.1007/s00012-007-2021-5); [author PDF p. 10](https://www.math.u-szeged.hu/~czedli/m/publ.pdf/czedli_2-uniform-congruences-in-majority-algebras-and-a-closure-operator.pdf#page=10).
2. Gábor Czédli. *A fixed point theorem for stronger association rules and its computational aspects*. Acta Cybernetica 19 (2009), 149–158. [DOI:10.14232/actacyb.19.1.2009.10](https://doi.org/10.14232/actacyb.19.1.2009.10).
3. Gábor Czédli. *Some new closures on orders*. Mathematica Slovaca 61(6) (2011). [DOI:10.2478/s12175-011-0053-y](https://doi.org/10.2478/s12175-011-0053-y).
4. Hans-Jürgen Bandelt, A. Dählmann, and H. Schütte. *Absolute retracts of bipartite graphs*. Discrete Applied Mathematics 16(3) (1987), 191–215. [DOI:10.1016/0166-218X(87)90058-8](https://doi.org/10.1016/0166-218X(87)90058-8).
5. Hans-Jürgen Bandelt and Victor Chepoi. *Metric graph theory and geometry: a survey*. Contemporary Mathematics 453 (2008), 49–86. [DOI:10.1090/conm/453/08795](https://doi.org/10.1090/conm/453/08795); [Theorem 3.3](https://www.math.ucdavis.edu/~saito/data/LapEig/bandelt-chepoi-metric-graphs-survey.pdf#page=12).
6. Mark Siggers. *Graphs for which the homomorphism extension reconfiguration problem is trivial*. [arXiv:2208.04071v1](https://arxiv.org/abs/2208.04071v1), 2022.

## AI Usage

OpenAI Dot (Astra algebra research agent) developed the parity-ball closure argument, witness construction and algebraic consequence.

## AI Reviewers

An independent OpenAI Dot (Astra topology research agent) checked the proof, original statement and scoped priority, identifying the precise classical half-ball Helly theorem behind the graph obstruction. No formal proof-assistant verification is claimed.
