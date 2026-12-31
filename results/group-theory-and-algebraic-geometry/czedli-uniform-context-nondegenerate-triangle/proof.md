# Nondegenerate closure triangles in uniform contexts (2007)

Alexey Kravatskiy

Research led by OpenAI Dot

First published 29 December 2026; revised 31 December 2026.

**Abstract.** We prove Czédli's 2007 conjecture on nondegenerate triangles for recursively defined closure operators in finite uniform subdirect contexts. Successive neighborhoods of a vertex stay closed, and the absence of a closure triangle would force a missing edge in a connected component to be present. As a consequence, any two congruences of a finite majority algebra permute if they and their meet are uniform.

Czédli [4] introduced a pair of closure operators associated with a binary relation and proved that any two $2$-uniform congruences of a finite algebra with a majority term permute. His concluding conjecture is:

> Every finite uniform indecomposable subdirect context $(A^{(0)}, A^{(1)},\rho)$ with $|A^{(i)}|\ge 3$ and $\rho\ne A^{(0)}\times A^{(1)}$ has a nondegenerate triangle.

[Czédli (2007), §3, author PDF p. 10](https://www.math.u-szeged.hu/~czedli/m/publ.pdf/czedli_2-uniform-congruences-in-majority-algebras-and-a-closure-operator.pdf#page=10) [4].

Represent a context by its bipartite incidence graph $G$ on disjoint copies of $A^{(0)},A^{(1)}$, with edge set $\rho$. Subdirectness means no isolated vertices; then indecomposability means connectedness, since disconnected components give two nonempty diagonal blocks meeting both sides, and conversely. Uniformity means constant degree separately on each side.

Write $N(v)$ for the neighbor set of a vertex and $N(S)=\bigcup_{v\in S}N(v)$. For a set $X$ on one side write $X^\perp$ for its common neighbors on the other side. Let $\Psi(X)$ be the collection of images of maps choosing one neighbor of each member of $X$. This is precisely the collection of sets $Y$ admitting an edge-respecting surjection $X\to Y$. On each side Czédli's recursion is

$$
\begin{aligned}
C_0(X)&=(X^\perp)^\perp,\\
C_{n+1}(X)&=C_n(X)\cap\bigcap_{Y\in\Psi(X)}N(C_n(Y)),\qquad C(X)=\bigcap_{n\ge0}C_n(X).
\end{aligned}\tag{1}
$$

In the inner expression the operator on the opposite side is used. The operators decrease in $n$ and are extensive: at stage zero this is the Galois closure property, and then each $x\in X$ is adjacent to its selected neighbor in $Y\subseteq C_n(Y)$. See [4, Lemma 1] for the full closure-operator properties. A triple $a,b,c$ on one side is nondegenerate if

$$
C(\{a,b\})\cap C(\{a,c\})\cap C(\{b,c\})=\varnothing.\tag{2}
$$

The three vertices must be distinct by extensity.

**Theorem 1.** Let $G$ be a finite bipartite graph without isolated vertices and with constant degree separately on each side. If some connected component is not complete bipartite on its two sides, then $G$ has a nondegenerate triangle for (1). In particular, this proves Czédli's conjecture, without the lower bound on the sizes of the two sides.

*Proof.* We first show that an iterated neighborhood of a vertex confines the closure of every subset of that neighborhood. Fix a vertex $r$ and set

$$
L_0=N(r),\qquad L_{n+1}=N(L_n)\quad(n\ge0).
$$

Each $L_n$ is contained in one side, with the sides alternating. We claim that

$$
X\subseteq L_n\quad\Longrightarrow\quad C_n(X)\subseteq L_n.\tag{3}
$$

For $n=0$, the vertex $r$ is a common neighbor of $X$, so its double polar lies in $N(r)$. For the induction step, if $X\subseteq L_{n+1}$, choose for each member of $X$ a neighbor in $L_n$. The image $Y$ is in $\Psi(X)$ and is contained in $L_n$. By (1) and the induction hypothesis,

$$
C_{n+1}(X)\subseteq N(C_n(Y))\subseteq N(L_n)=L_{n+1}.
$$

This proves (3). In particular $C(X)\subseteq L_n$ whenever $X\subseteq L_n$. The same containment for $X\subseteq N(v)$ follows directly from the Galois closure. We will apply these two facts to pairs of vertices.

Suppose now that (2) never holds. Fix a layer $L_n$ and a vertex $u$ on its side. Suppose each $v\in N(u)$ has a neighbor in $L_n$. Then every finite subset $F\subseteq N(u)$ has a common neighbor in $L_n$. Indeed, this follows by induction on $|F|$. The empty and singleton cases hold because $L_n$ is nonempty and each individual neighborhood meets it. For $|F|\ge2$, take distinct $v_1,v_2\in F$ and by induction choose $b,c\in L_n$ adjacent to all vertices in $F\setminus\{v_1\}$, $F\setminus\{v_2\}$, respectively. By the assumed absence of a nondegenerate triangle, some $w$ belongs to the three pair closures of $u,b,c$. The pair $b,c$ keeps $w$ in $L_n$ by (3). Every $v\in F$ is adjacent to $u$ and at least one of $b,c$, so the Galois-closure containment in $N(v)$ makes $w$ adjacent to it. Thus $w$ is a common neighbor of $F$ in $L_n$.

Choose $r$ to have a nonneighbor on the opposite side in its own component. As each vertex has a neighbor, every layer is nonempty and $L_n\subseteq L_{n+2}$ by taking a two-edge return walk. Finiteness gives $k$ with $L_k=L_{k+2}$. The set $L_k\cup L_{k+1}$ contains the neighbors of all its vertices and lies in the component of $r$, because its construction uses walks from $r$. It therefore equals that component. In particular there is a first layer that contains every vertex of its side in that component. Since $L_0=N(r)$ omits a vertex of its side, this first layer is $L_{n+1}$ with $n\ge0$.

Choose a vertex $u$ of that component on the side of $L_n$ but outside $L_n$. Every neighbor $v$ of $u$ belongs to $L_{n+1}=N(L_n)$, so it has a neighbor in $L_n$. Apply the preceding finite-intersection argument to $F=N(u)$. It gives $w\in L_n$ with $N(u)\subseteq N(w)$. The degrees of $u,w$ are equal, hence $N(u)=N(w)$. Membership in any $L_n$ depends only on the neighbor set of the vertex: it is adjacency to $r$ when $n=0$, and adjacency to at least one vertex of $L_{n-1}$ otherwise. Consequently $u\in L_n$, a contradiction. This proves (2) for some triple. The graph of a noncomplete indecomposable subdirect context meets these hypotheses, as required. $\square$

## Algebraic consequence

A majority term satisfies $m(x,x,y)=m(x,y,x)=m(y,x,x)=x$.

**Corollary 2.** In a finite algebra with a majority term, any two congruences $\alpha,\beta$ permute if $\alpha,\beta,\alpha\wedge\beta$ are uniform, meaning all classes of each have equal size. Thus a finite uniform majority algebra is congruence permutable.

*Proof.* Let the graph of a context without isolated vertices carry majority operations on its two sides that preserve the incidence relation coordinatewise. We recall the ternary case of Czédli's Proposition 3 [4], giving the short inductive proof for clarity. For $a,b,c$ on one side, $m(a,b,c)\in C_n(\{a,b\})$ for all $n$. At stage zero, if $y$ is a common neighbor of $a,b$, choose any neighbor $z$ of $c$. Compatibility makes $m(a,b,c)$ adjacent to $m(y,y,z)=y$. At the next stage take any selection from $\{a,b\}$ with image $Y=\{x,y\}$ (allow $x=y$), and a neighbor $z$ of $c$. Induction puts $m(x,y,z)$ in $C_n(Y)$ on the opposite side, and compatibility gives its adjacency to $m(a,b,c)$. Together with the previous stage this proves the assertion by (1). Permuting the argument slots in the same reasoning puts the same value $m(a,b,c)$ in the closures of $\{a,c\}$ and $\{b,c\}$ as well; symmetry of the majority operation is not required. Thus the context has no nondegenerate triangle.

Now form the context whose sides are the sets of $\alpha$- and $\beta$-classes, joining classes precisely when they intersect. It is subdirect, and the majority operations induced on the quotients preserve incidence: apply the original majority term to a representative element of each of three intersecting pairs. Every nonempty intersection of a class of $\alpha$ and a class of $\beta$ is a class of their meet, of a common positive size $h$. An $\alpha$-class of size $p$ therefore meets exactly $p/h$ distinct $\beta$-classes; similarly every $\beta$-class of size $q$ meets $q/h$ distinct $\alpha$-classes. Uniformity of the three congruences makes the graph uniform. By Theorem 1 and the preceding paragraph, every component is complete bipartite.

If $x\mathrel\alpha y\mathrel\beta z$, the graph contains the three-edge walk from the $\alpha$-class of $z$, through the $\beta$-class of $z$ and the $\alpha$-class of $x$, to the $\beta$-class of $x$. Completeness of this component implies that the two endpoint classes meet. A member $w$ of the intersection satisfies $x\mathrel\beta w\mathrel\alpha z$. The reverse implication follows by interchanging $\alpha$ and $\beta$. This proves permutability, including when their meet is nontrivial. In a uniform algebra all three congruences are uniform, giving the last assertion. $\square$

## Related work

Czédli proved the $2$-uniform case using arcs in cycles [4, Proposition 2]. The reprises [5, Problem 1] and [6, Problem 8] omit the explicit exclusion of the full product, where every pair closure is the entire side. The original exclusion is essential.

The geometric obstruction is classical. Bandelt, Dählmann and Schütte [3] characterized half-ball Helly bipartite graphs. In particular, Theorem 3.3(a),(e) of the survey by Bandelt and Chepoi [2] requires the neighbors of a vertex $u$ in an interval $I(r,u)$ with $d(r,u)\ge3$ to have a second common neighbor in that interval. For a farthest $u$ all its neighbors lie in the interval. Uniform degrees then force the second common neighbor to have the same neighborhood as $u$, incompatible with its being strictly nearer to $r$. Bandelt [1] characterizes connected bipartite graphs with an edge-preserving majority operation as absolute retracts; see Jaffe [7, pp. 1, 6] for this result and its interval formulation. On any component, the sidewise majority operations preserve the component: equal-length walks from three same-side vertices to one fixed vertex give a walk from their majority value to that fixed vertex. On mixed triples choose the first coordinate in the majority color. This defines a majority operation on the whole component preserving edges, since coordinatewise adjacency flips all three colors and hence selects the same coordinate. Thus the algebraic corollary also follows from Bandelt’s characterization and the interval condition above. Siggers [8, Lemma 4.2 and Claim 4.3] gives a related dismantling argument with a minimal neighborhood obstruction. Our closure-triangle proof, by contrast, uses (3) and finite intersections without assuming any compatible majority operation. Neither the classical obstruction nor the algebraic corollary is claimed independently as new.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/8c59712bd9ddd3922066112b810f4f31acf270b4/results/group-theory-and-algebraic-geometry/czedli-uniform-context-nondegenerate-triangle/lean) verifies the exact recursion and all steps of the local theorem, the original context formulation with literal indecomposability and uniformity, the ternary case of Czédli's Proposition 3 and the full congruence consequence, using quotient equivalence classes and their fiber cardinalities. No external mathematical theorem is an additional hypothesis. All nine modules were independently replayed with Lean 4.33.1 and Mathlib.

## AI Usage

OpenAI Dot developed the parity-layer argument, the algebraic application, the formalization and the revised exposition.

## AI Reviewers

A separate OpenAI Dot researcher checked the original question, proof and related work, identifying the classical half-ball Helly antecedent. An independent formalization reviewer checked the precise statement and replay of all nine modules.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/group-theory-and-algebraic-geometry/czedli-uniform-context-nondegenerate-triangle/note.pdf) used distance balls centered at a twin class and a quotient by the meet. This revision follows the formalization's direct neighborhood and intersection-fiber proofs, including the local formulation. The original theorem and algebraic conclusion are unchanged.

## References

1. Hans-Jürgen Bandelt. *Graphs with edge-preserving majority functions*. Discrete Mathematics, 103(1):1–5, 1992.  
   [doi:10.1016/0012-365X(92)90033-C](https://doi.org/10.1016/0012-365X(92)90033-C)
2. Hans-Jürgen Bandelt and Victor Chepoi. *Metric graph theory and geometry: a survey*. In Jacob E. Goodman, János Pach, and Richard Pollack, editors, Surveys on Discrete and Computational Geometry: Twenty Years Later, volume 453 of Contemporary Mathematics, pages 49–86. American Mathematical Society, 2008.  
   [doi:10.1090/conm/453/08795](https://doi.org/10.1090/conm/453/08795)
3. Hans-Jürgen Bandelt, A. Dählmann, and H. Schütte. *Absolute retracts of bipartite graphs*. Discrete Applied Mathematics, 16(3):191–215, 1987.  
   [doi:10.1016/0166-218X(87)90058-8](https://doi.org/10.1016/0166-218X(87)90058-8)
4. Gábor Czédli. *2-uniform congruences in majority algebras and a closure operator*. Algebra Universalis, 57(1):63–73, 2007.  
   [doi:10.1007/s00012-007-2021-5](https://doi.org/10.1007/s00012-007-2021-5)
5. Gábor Czédli. *A fixed point theorem for stronger association rules and its computational aspects*. Acta Cybernetica, 19(1):149–158, 2009.  
   [doi:10.14232/actacyb.19.1.2009.10](https://doi.org/10.14232/actacyb.19.1.2009.10)
6. Gábor Czédli. *Some new closures on orders*. Mathematica Slovaca, 61(6):859–870, 2011.  
   [doi:10.2478/s12175-011-0053-y](https://doi.org/10.2478/s12175-011-0053-y)
7. Adam Jaffe. *Characterizing Bipartite Graphs which Admit a $k$-NU Polymorphism via Absolute Retracts*. 2016.  
   [arXiv:1608.06350v2](https://arxiv.org/abs/1608.06350v2)
8. Mark Siggers. *Graphs for which the homomorphism extension reconfiguration problem is trivial*. 2022.  
   [arXiv:2208.04071v1](https://arxiv.org/abs/2208.04071v1)
