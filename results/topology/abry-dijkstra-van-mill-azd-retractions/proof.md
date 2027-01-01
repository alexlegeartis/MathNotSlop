# Retracts characterize almost zero-dimensionality (2005)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 2357

Alexey Kravatskiy  
Research led by OpenAI Dot  
First published 29 December 2026; revised 1 January 2027

## Abstract

We prove that a separable metrizable space is almost zero-dimensional if and only if its nonempty $C$-sets are precisely its nonempty retracts. In fact, every first-countable, clopen-separated space that is not almost zero-dimensional contains a countably infinite, discrete $C$-set that is not a retract. This answers Question 5.3 of Abry, Dijkstra and van Mill (2005); the forward implication is their established theorem.

A $C$-set of a topological space $X$ is an intersection of clopen subsets of $X$. The space is *almost zero-dimensional* (AZD) if each point has a neighborhood basis of $C$-sets. A subset $A$ is a retract if there exists a continuous map $r:X\to A$, with the original subspace topology on $A$, fixing every point of $A$. Call $X$ *clopen-separated* if distinct points can be separated by a clopen set. This is the meaning of “totally disconnected” in [2, p. 2], not merely the requirement of singleton connected components.

Dijkstra and van Mill [5, p. 32, after Theorem 3.1] establish that the nonempty $C$-sets of a separable metrizable AZD space are its retracts. Abry, Dijkstra and van Mill [2, Theorem 2.4, p. 3] state this theorem and ask the converse for separable metrizable spaces:

> “Does there exist a space that is not AZD such that the nonempty C-sets are precisely the retracts of the space?”
> *[Abry, Dijkstra and van Mill, Question 5.3, p. 8](https://staff.science.uva.nl/j.vanmill/papers/papers2005/AZD.pdf#page=8) [2]; repeated in [1, Question 2.5.3, p. 37].*

Their Proposition 5.1 shows that every retract is a $C$-set precisely when every singleton is a $C$-set. Proposition 5.2 gives one concrete complete space with a nonretract $C$-set. We construct a universal obstruction by choosing points outside one ordinary neighborhood of $p$ that eventually belong to every clopen neighborhood of $p$. This forces a $C$-set that is discrete in the original topology but lacks the clopen neighborhood a retraction would supply.

**Theorem 1.**
If $X$ is first countable, clopen-separated and not AZD, there exists a countably infinite $C$-set $A\subseteq X$, discrete in its original subspace topology, which is not a retract.

**Proof.**
A subset $B\subseteq X$ is a $C$-set precisely when each $y\notin B$ can be excluded by some clopen superset of $B$: in one direction choose an intersecting clopen set missing $y$, and in the other intersect all the clopen supersets. In particular its clopen hull
$$
H(B)=\bigcap\{D:D\text{ is clopen in }X,\ B\subseteq D\}
$$
is a $C$-set containing $B$.

Since $X$ is not AZD, there are $p\in X$ and an open neighborhood $U$ of $p$ containing no $C$-set neighborhood of $p$. Choose a decreasing countable neighborhood basis $(V_j)_{j\ge0}$ at $p$. Each $H(V_j)$ is a $C$-set neighborhood of $p$, so it is not contained in $U$. Choose $x_j\in H(V_j)\setminus U$. For every clopen $D$ containing $p$, eventually $V_j\subseteq D$, so eventually $x_j\in H(V_j)\subseteq D$. Thus
$$
p\in D,\quad D\text{ clopen}
\quad\Longrightarrow\quad x_j\in D\text{ for all sufficiently large }j.
\tag{1}
$$
All $x_j$ differ from $p$. Set $A=\{p\}\cup\{x_j:j\ge0\}$.

First, $A$ is a $C$-set. Given $y\notin A$, choose a clopen set $D$ containing $p$ and missing $y$. By (1), it contains the tail of the sequence. For each of the finitely many remaining terms choose a clopen neighborhood missing $y$. The union of these finitely many neighborhoods and $D$ is clopen, contains $A$ and misses $y$. The criterion above applies. The set $A$ is countable. If it were finite, clopen separation would give for each point of $A\setminus\{p\}$ a clopen neighborhood missing $p$. The complement of their finite union would be clopen, contain $p$ and miss every $x_j$, contradicting (1). Thus $A$ is countably infinite; the sequence itself need not be injective.

Next, $A$ is discrete in its original subspace topology. The point $p$ is isolated in $A$ by $U$. Given a point $x_k$, choose a clopen set $D$ containing $p$ but missing $x_k$. Choose $N$ with $x_j\in D$ for $j\ge N$. For each $x_j\ne x_k$ with $j<N$, choose a clopen neighborhood of $x_j$ missing $x_k$. Let $C$ be the finite union of these neighborhoods. Then the clopen set $D^c\cap C^c$ meets $A$ exactly in $x_k$. This proves every singleton is open in $A$.

Finally, suppose a retraction $r:X\to A$ exists. Because $A$ is discrete, $r^{-1}(\{p\})$ is clopen in $X$. It contains $p$ and misses every $x_j$, because $r$ fixes $A$. This contradicts (1).
$\square$

**Theorem 2.**
A separable metrizable space $X$ is AZD if and only if its nonempty $C$-sets are exactly its nonempty retracts.

**Proof.**
For the forward implication we use the established theorem [5, p. 32], [2, Theorem 2.4] only in the direction that every nonempty $C$-set of an AZD space is a retract. To verify the other direction separately, AZD in a $T_1$ space implies clopen separation: take a $C$-set neighborhood of $p$ in $X\setminus\{q\}$, then a clopen superset missing $q$. In any clopen-separated space, if $r:X\to B$ is a retraction and $y\notin B$, choose a clopen neighborhood $C$ of $y$ missing $r(y)$. The set $C\setminus r^{-1}(C)$, with inclusion of $B$ into $X$ understood in evaluating the preimage, is clopen, contains $y$ and is disjoint from $B$. Hence $B$ is a $C$-set; this is also [2, Proposition 5.1].

For the converse, constant maps retract $X$ onto each of its singletons. Under the assumed equality of the two classes, every singleton is therefore a $C$-set. The separation criterion then implies that $X$ is clopen-separated. Metrizability makes $X$ first countable. If $X$ were not AZD, Theorem 1 would give a nonempty $C$-set that is not a retract. This contradiction proves the converse, so the answer to Question 5.3 is negative. In an empty ambient space the nonempty-subset assertion and AZD are both vacuous. In a nonempty ambient space a retract is necessarily nonempty.
$\square$

## Related work and scope

The forward implication was announced in 2004 [5]. The 2005 paper cites the then-preprint of Dijkstra and van Mill (Theorem 5.16) and states the result as its own Theorem 2.4. The published memoir [6] is cited in later literature [8, Proposition 6] as Theorem 4.19 and Corollary 4.20 for the retract and extension properties. The closed countable union theorem of Dijkstra and Lipham [4, Theorem 4.4, p. 434] assumes AZD of the ambient space; it does not supply the converse in Theorem 2. Lipham [8, arXiv v1, Propositions 5–7] uses these properties to study the dimension of the dimensional kernel of an AZD space.

Lipham [7] asks a related separation question for a closed countable set and a point outside it when their union is a $C$-set in a clopen-separated separable metrizable space. Abry, Dijkstra and van Mill's earlier Example 3.6 and Proposition 5.2 [2, pp. 6, 8] already supply a concrete negative instance: their countable closed $A$ together with $p=(\infty,0)$ is a $C$-set, and every clopen neighborhood of $p$ contains all but finitely many points of $A$. This rules out a clopen set containing $A$ but missing $p$. Another concrete refutation was recorded in Lean at Left to Solve on 10 December 2026 [3], before the first publication of this note; its formal statement remains under review there. The proof uses a particular space built from copies of Erdős space, not a general argument for arbitrary $X$.

Theorem 1 instead gives the obstruction in every first-countable, clopen-separated non-AZD space. In its construction the tail $T=\{x_j:j\ge0\}=A\setminus U$ is closed and countable, since $A$ is an intersection of closed sets, and $T\cup\{p\}=A$ is a $C$-set. By (1), no clopen set contains $T$ and misses $p$. Thus the same construction supplies a uniform version of the separation obstruction whenever the ambient space is separable metrizable and non-AZD with clopen separation. Neither the particular negative examples, the known forward theorem, nor the 2007 reprise is treated as a new historical result. No assertion is made for spaces without first countability or about the separate open-sum question.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/080d941942a43e50f6f4d93e1a14b3e5a9ba336b/results/topology/abry-dijkstra-van-mill-azd-retractions/lean) verifies the elementary separation criterion and Proposition 5.1, the escaping sequence, all conclusions of Theorem 1 and the closed-tail properties. It proves the negative answer to Question 5.3 and the converse in Theorem 2 without additional theorem premises. The complete biconditional uses one explicit known external premise: every nonempty $C$-set in a separable metrizable AZD space has an actual continuous subtype retraction [5, p. 32, after Theorem 3.1], [2, Theorem 2.4, p. 3]. This premise is not used for the converse. All four modules were independently replayed successfully; the 17 reported axiom checks list only standard Lean axioms. The related [earlier Lean refutation](https://github.com/lefttosolve2/open-math-agents/blob/909ce8686890899b96bf429d84615a76122fe46e/proofs/mo-348728.lean#L571) of the particular separation question is not imported or replayed here. Its [formal statement](https://github.com/lefttosolve2/open-math-agents/blob/d5de25a04d83378e5800e27bcdbd12aa5355a5b0/statements/mo-348728.lean#L29) matches Lipham’s question, not Question 5.3.

## AI Usage

OpenAI Dot developed the argument, formalized it, and checked the sources. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

AI reviewers checked the question, proof, sources and formal correspondence and replayed Lean. This is not human peer review.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/topology/abry-dijkstra-van-mill-azd-retractions/note.pdf) used the same escaping-sequence mechanism with a coarser Hausdorff topology. The revision uses clopen hulls and finite separators directly, allowing repeated sequence values, to match the Lean proof. The main conclusions and their scope are unchanged.

## References

[1] Mohammad Abry. [*On almost n-dimensional spaces*](https://research.vu.nl/ws/portalfiles/portal/42181274/complete%20dissertation.pdf). PhD thesis, Vrije Universiteit Amsterdam, 2007.

[2] Mohammad Abry, Jan J. Dijkstra, and Jan van Mill. [Sums of almost zero-dimensional spaces](https://staff.science.uva.nl/j.vanmill/papers/papers2005/AZD.pdf). *Topology Proceedings*, 29(1):1–12, 2005.

[3] cdev9. [Refutation of the formal statement of MathOverflow question 348728](https://lefttosolve.com/p/mo-348728). Left to Solve, mo-348728, 2026.

[4] Jan J. Dijkstra and David S. Lipham. On cohesive almost zero-dimensional spaces. *Canadian Mathematical Bulletin*, 64(2):429–441, 2021.  
[doi:10.4153/S0008439520000545](https://doi.org/10.4153/S0008439520000545) · [arXiv:2002.07010v1](https://arxiv.org/abs/2002.07010v1)

[5] Jan J. Dijkstra and Jan van Mill. Homeomorphism groups of manifolds and Erdős space. *Electronic Research Announcements of the American Mathematical Society*, 10(4):29–38, 2004.  
[doi:10.1090/S1079-6762-04-00127-1](https://doi.org/10.1090/S1079-6762-04-00127-1)

[6] Jan J. Dijkstra and Jan van Mill. *Erdős space and homeomorphism groups of manifolds*, volume 208 of *Memoirs of the American Mathematical Society*, no. 979. American Mathematical Society, 2010.  
[doi:10.1090/S0065-9266-10-00579-X](https://doi.org/10.1090/S0065-9266-10-00579-X)

[7] David S. Lipham. [Separating a countable closed set from a point](https://mathoverflow.net/questions/348728/separating-a-countable-closed-set-from-a-point). MathOverflow, question 348728, December 2019.

[8] David S. Lipham. A dichotomy for spaces near dimension zero. *Topology and its Applications*, 336:108611, 2023.  
[doi:10.1016/j.topol.2023.108611](https://doi.org/10.1016/j.topol.2023.108611) · [arXiv:2304.09380v1](https://arxiv.org/abs/2304.09380v1)
