# The sharp length bound for wrapped arcs

Maki, Wetzel and Wichiramala (2005), p. 651, conjectured that every wrapped arc has length at least three times its endpoint distance. Movshovich and Wetzel (2025), Conjecture 3, restated the same question.

A rectifiable arc is a continuous rectifiable map $\gamma:[0,1]\to\mathbb R^2$. If its endpoints are $P,Q$ with $P\ne Q$, it is wrapped if every line meeting the closed segment $[P,Q]$ has at least two parameter preimages. Repeated visits to the same point count.

**Theorem.** For a wrapped arc of length $L$ with convex hull $H$ and $d=|P-Q|>0$,
\[
L\ge p(H)+d\ge3d.
\]
Here the perimeter of a segment is twice its length. The factor $3$ is sharp, and the bound $L\ge3d$ requires only all perpendicular lines crossing the relative interior of the endpoint segment.

**Crossing lemma.** Let $f:[0,1]\to\mathbb R$ be continuous and of bounded variation, with endpoints $a,b$ and range $[m,M]$. If all levels strictly between $a$ and $b$ have at least two parameter preimages, then
\[
\operatorname{Var}f\ge2(M-m)+|a-b|.
\]

Indeed, let $E$ consist of values at interior local maxima or minima, including non-strict ones. This set is countable, since every such value equals the maximum or minimum on some closed rational-endpoint interval containing the time in its interior. For a level strictly between $a$ and $b$ outside $E$, there are at least three preimages: if exactly two, the opposite initial and final signs of $f-r$ force one zero time with equal signs on its two sides, a local extremum. For levels between $m$ and $\min(a,b)$ or between $\max(a,b)$ and $M$, the equal endpoint signs and opposite range-extremum sign imply at least two preimages.

Take nested finite partitions with dense union containing the two endpoints. Write $c_j(r)$ for the number of adjacent partition nodes with values strictly on opposite sides of $r$. Then $\int_{\mathbb R}c_j(r)\,dr\le\operatorname{Var}f$. At a level outside $E$ and the countable set of all partition-node values, each interior preimage has both signs in every neighborhood. Choose pairwise disjoint neighborhoods of any finite collection of such preimages. Eventually each contains nodes of both signs, hence contributes at least one sign change. Fatou's lemma gives the claimed lower bound, with multiplicity at least three on the interval between endpoints and two on the rest of the range, except for countably many levels.

Apply the lemma to $f_u(t)=u\cdot\gamma(t)$ for each unit direction $u$. Wrapping supplies its hypothesis for intervening endpoint levels. Thus
\[
\operatorname{Var}f_u\ge 2w_H(u)+|u\cdot(Q-P)|.
\]
Here $w_H(u)$ is the width of $H$. Taking $u=(Q-P)/d$ proves $L\ge3d$. Integrate the same inequality over $u_\theta=(\cos\theta,\sin\theta)$, $0\le\theta\le\pi$. Cauchy's formula gives $\int_0^\pi w_H(u_\theta)\,d\theta=p(H)$. Each fixed partition's projected variation sum integrates to twice the polygonal length, by $\int_0^\pi|u_\theta\cdot v|\,d\theta=2|v|$. Along nested dyadic partitions these sums increase to the projected variations and arc length; monotone convergence gives $\int_0^\pi\operatorname{Var}f_{u_\theta}\,d\theta=2L$. Also $\int_0^\pi |u_\theta\cdot(Q-P)|\,d\theta=2d$. Hence $L\ge p(H)+d$. Monotonicity of widths and containment of $[P,Q]$ give $p(H)\ge2d$.

The triple traversal $P\to Q\to P\to Q$ is wrapped: every line containing the segment has infinitely many preimages; every line meeting it only in its relative interior has three; every line meeting it only at an endpoint has two. Its length is $3d$. This equality example is not simple, as permitted by the original definition.

The original article proves the bound for the stronger tightly wrapped class (Lemma 12). The present argument treats the literal wrapped class, using the classical level-crossing principle and Cauchy's perimeter formula. The 2025 restatement names the same question; the perimeter strengthening is a consequence of the proof, not another historical question.

## References

- J. M. Maki, J. E. Wetzel, and W. Wichiramala, [Drapeability](https://doi.org/10.1007/s00454-005-1189-8), *Discrete & Computational Geometry* 34 (2005), 637–657, pp. 649, 651. [Author's copy](https://www.researchgate.net/profile/John-Wetzel-2/publication/220453164_Drapeability/links/5997354aa6fdcc2615786d41/Drapeability.pdf#page=15).
- Y. Movshovich and J. Wetzel, [Drapeability and Λ-Frames](https://doi.org/10.3390/geometry2040018), *Geometry* 2 (2025), Article 18, Conjecture 3.

