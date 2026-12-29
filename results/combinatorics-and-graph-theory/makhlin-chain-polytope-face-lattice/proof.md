# A combinatorial face lattice for chain polytopes (2015)

Alexey Kravatskiy

Research led by OpenAI Dot

**Abstract.** Every nonempty face of the chain polytope of a finite poset is described by its zero coordinates and a subgraph formed by tight maximal chains. A partition of split vertices gives a necessary and sufficient acyclicity criterion for these data. Deletion of zero coordinates determines face inclusion, and the number of partition classes gives the dimension. The characterization applies to arbitrary finite posets.

## Original question
For a finite poset $P$, Stanley [1986](https://doi.org/10.1007/BF02187680) defines the chain polytope
$$
 C(P)=\left\{x\in\mathbb R^P:
 x_v\ge0,\quad\sum_{v\in A}x_v\le1
 \ \text{for every chain }A\subseteq P\right\}.
$$
It suffices to impose the inequalities for maximal chains. Stanley describes its facets and vertices, but leaves open a general combinatorial description of the faces analogous to connected compatible partitions for the order polytope (Theorem 1.2 and p. 12 of [Stanley (1986)](https://doi.org/10.1007/BF02187680)). Makhlin [2015](https://mathoverflow.net/questions/225732/face-structures-of-chain-polytopes) asks whether such a description has been found:
> “My question is: has, by any chance, a less messy approach been discovered since then?”
>
> [Igor Makhlin, MathOverflow question 225732, 10 December 2015.](https://mathoverflow.net/questions/225732/face-structures-of-chain-polytopes)

We give a description in terms of contractions and directed acyclicity, including the order and dimensions of all faces.

## Combinatorial data
Let $Z\subseteq P$, and set $Q=P\setminus Z$ with its induced order. Adjoin a new minimum $s$ and maximum $t$ to $Q$ and direct the Hasse diagram of the augmented poset upwards. Denote the resulting directed acyclic graph by $D_Q$. A directed path from $s$ to $t$ corresponds to a maximal chain in $Q$; for $Q=\varnothing$ it has no actual poset vertices.

We consider pairs $(Z,H)$ of the following two types:

- $H=\varnothing$;
- $Q\ne\varnothing$ and $H$ is a nonempty union of directed $s$–$t$ paths in $D_Q$, including exactly the vertices and arcs of those paths.

For the second type write $K=V(H)\setminus\{s,t\}$. Introduce two symbols $v^-,v^+$ for each $v\in K$, and put $s^-=s^+=s$, $t^-=t^+=t$. Form a partition of these symbols by identifying $u^+$ with $v^-$ for every arc $u\to v$ in $H$. Write $[w]$ for the equivalence class of a symbol $w$.

On the classes form a directed graph by inserting:

- an arrow $[v^-]\to[v^+]$ for every $v\in K$;
- an arrow $[u^+]\to[v^-]$ whenever $u<v$ in $K\cup\{s,t\}$ and $u\to v$ is not an arc of $H$.

Comparability in the second rule is taken in the entire augmented poset of $Q$, not merely in $H$. A pair $(Z,H)$ is called admissible when the quotient graph is acyclic (a loop is a cycle). Pairs of the first type are always admissible.

**Theorem.**
The nonempty faces of $C(P)$ are in bijection with admissible pairs $(Z,H)$. At a relative-interior point of the face, $Z$ is exactly the zero set, and the tight maximal chains of the induced poset $Q$ are exactly the $s$–$t$ paths of $H$.

Let $(Z,H)$ and $(Z',H')$ represent faces $F$ and $F'$, respectively. Then $F\subseteq F'$ if and only if $Z\supseteq Z'$ and the projection of $H'$ to $Q\cup\{s,t\}$ is a subgraph of $H$. Here the projection joins the endpoints of every positive-length directed path in $H'$ whose endpoints are retained and whose internal vertices are deleted. The projection of the empty graph is empty.

If $H=\varnothing$, then $\dim F=|Q|$. Otherwise, with $c$ the number of partition classes and $r=|K|$,
$$
 \dim F=c-2+|Q|-r.
$$
The empty face is adjoined as a separate least element.


For example, consider the five-element poset with covers
$a<b$, $b<c$, $d<c$, $a<e$, and $d<e$.
Its maximal chains are $abc$, $ae$, $dc$, and $de$. Their weights cannot all be one at a strictly positive point: the equalities for $dc$ and $de$ force $x_c=x_e$, and those for $abc$ and $ae$ then force $x_b=0$. In the quotient criterion, if all four paths are selected, the arcs identify $a^+$ with $b^-$ and $e^-$, $d^+$ with $c^-$ and $e^-$, and $b^+$ with $c^-$. The strict arrow $[b^-]\to[b^+]$ is therefore a loop. The cycle condition detects this obstruction without solving a system of linear inequalities.

## Proof of the characterization
### Removing zero coordinates
The polytope is full dimensional, since sufficiently small positive coordinates satisfy all chain inequalities strictly. A nonempty face is determined by the defining inequalities that are tight at a relative-interior point. Inclusion of nonempty faces reverses inclusion of their sets of tight inequalities.

Fix the zero set $Z$. Setting the coordinates in $Z$ to zero reduces the inequalities exactly to those of $C(Q)$, since chains restrict to chains and every chain of $Q$ is a chain of $P$. The restriction of a tight maximal chain of $P$ to $Q$ must be maximal in $Q$. Otherwise a further element of $Q$ could be added, increasing the sum beyond one by strict positivity. Conversely a maximal chain of $Q$ extends to a maximal chain of $P$, and such an extension cannot add any element of $Q$. Its weight therefore remains the same. In particular every maximal $P$-chain whose restriction is tight is tight as well.

Thus the zero set together with the tight maximal chains of $Q$ determines the original face. If no chain is tight, taking $x_v=1/(|Q|+1)$ for $v\in Q$ realizes the pair $(Z,\varnothing)$, with the empty case interpreted as the zero vector.

### Necessity
Let $x\in C(Q)$ have strictly positive coordinates and at least one tight maximal chain. Define $H$ as the union of the paths of weight one. For each $v\in K$ let $a_v$ be the maximum weight of a chain strictly below $v$, allowing the empty chain, and set $b_v=a_v+x_v$. Put $a_s=b_s=0$ and $a_t=b_t=1$.

On a tight path through $v$, the weight before $v$ equals $a_v$. Otherwise replace the prefix by a heavier chain, and append $v$ and the same suffix; this contradicts the chain inequality. Hence the prefix including $v$ has weight $b_v$, and the suffix after $v$ has weight $1-b_v$.

For every arc $u\to v$ of $H$, a tight path realizing the arc gives $b_u=a_v$. Every critical vertex gives $a_v<b_v$. We also claim
$$
 b_u<a_v\quad\text{if }u<v\text{ and }u\to v\text{ is not in }H.
$$
If an element $w$ of $Q$ lies strictly between $u$ and $v$, concatenate a maximizing prefix through $u$ with $w$. It gives $a_v\ge b_u+x_w>b_u$, including $u=s$ or $v=t$ (at $t$, the maximal prefix weight is one). If there is no intermediate element, $u\to v$ is a cover, so $b_u\le a_v$. Equality would allow the prefix of a tight path through $u$ and the suffix of a tight path starting at $v$ to be concatenated across that cover. The resulting chain has weight one. It is maximal, since any added element has positive weight. Its arc $u\to v$ would belong to $H$, a contradiction. For the artificial endpoints $s,t$ the required inequality is also immediate, $0<1$.

Assign each entrance symbol the value $a_v$ and each exit symbol the value $b_v$. The equalities on the arcs of $H$ make this assignment constant on each equivalence class. All arrows in the quotient now represent strict increases. A directed cycle is impossible, so the pair is admissible. Furthermore any $s$–$t$ path of $H$ has weight one by telescoping the differences $b_v-a_v$ across the equalities $b_u=a_v$. The union introduces no spurious tight paths.

### Sufficiency
Suppose $H$ is a nonempty admissible union of paths. Topologically order the classes of its quotient graph and assign distinct real values increasing in that order. Every class lies on a walk from $[s]$ to $[t]$ consisting of identifications and strict split arrows, because every critical vertex lies on an $s$–$t$ path. Such paths contain actual vertices, hence $[s]\ne[t]$ and $[s]$ precedes $[t]$. Rescale the ordered values affinely to obtain a function $y$ with
$$
 y([s])=0,\qquad y([t])=1,
$$
strictly increasing along every quotient arrow.

For $v\in K$ set $x_v=y([v^+])-y([v^-])>0$. For each $w\in Q\setminus K$ put $x_w=\varepsilon>0$. Let $\delta$ be the minimum of the positive gaps $y([v^-])-y([u^+])$ over the comparable pairs $u<v$ that are not arcs of $H$. This set is nonempty because $(s,t)$ is such a pair, and its minimum is positive by the order chosen. Choose $\varepsilon<\delta/(|Q|+1)$.

Take any maximal chain in $Q$. Retain its critical vertices in order, together with $s,t$ at the ends. For consecutive retained vertices $u,v$, a selected arc is a cover of the augmented poset, so no intervening vertex is present and the gap is zero. Otherwise the gap is at least $\delta$, whereas the total weight of intervening noncritical vertices is at most $|Q|\varepsilon<\delta$. This applies also to a chain containing no critical vertices.

The sum of the weights at the critical vertices and the gaps at all retained transitions telescopes to $y([t])-y([s])=1$. Replacing each gap by the weight of the intervening noncritical vertices can only decrease this sum, strictly at every nonselected transition. Hence the chain has weight at most one, with equality exactly when every retained transition is an arc of $H$. In that case the chain contains no noncritical vertices and is precisely an $s$–$t$ path of $H$. Therefore the constructed point is feasible and its tight paths are exactly the specified ones.

Extend by zero on $Z$. All other coordinates are positive and all remaining maximal-chain inequalities are strict. This realizes the desired pair in the relative interior of a face. As each edge of $H$ lies on a full path, $H$ is determined by its full path family. Together with necessity, this proves the bijection.

## Inclusion and dimension
If $F\subseteq F'$, then tight-inequality reversal gives $Z\supseteq Z'$. When $H'$ is empty this condition is sufficient. Otherwise a tight maximal $P$-chain for $F'$ restricts to a path of $H'$ on $Q'$, and its restriction on $Q$ is obtained by deleting the vertices in $Q'\setminus Q$. Every path of $H'$ occurs in this way, by extending its corresponding maximal $Q'$-chain to $P$. Such a chain is tight on $F$ exactly when the projected path lies in $H$. If its projection is not a maximal $Q$-chain, it cannot be tight, and the projected path is indeed not a path of $H$.

Every arc of the projected graph lies on a projected full path: extend its defining directed subpath at both ends in $H'$. The extension is a path because $H'$ is acyclic. Conversely consecutive vertices on any projected full path form such an arc. Thus every projected path lies in $H$ exactly when the projected graph is a subgraph of $H$. If $Q$ is empty, a nonempty $H'$ projects to the arc $s\to t$, which cannot be contained in the empty $H$. This establishes the inclusion criterion in all cases.

When $H=\varnothing$, the strict feasible point constructed above has a neighborhood in the subspace given by the zero coordinates, of dimension $|Q|$. For $H\ne\varnothing$, give each equivalence class a real variable $y_B$, fixing $y_{[s]}=0$ and $y_{[t]}=1$, and assign an independent variable $z_w$ to each $w\in Q\setminus K$. Consider the affine map
$$
 \begin{aligned}
 x_v&=y_{[v^+]}-y_{[v^-]} &&(v\in K),\\
 x_w&=z_w &&(w\in Q\setminus K),\\
 x_p&=0 &&(p\in Z).
 \end{aligned}
$$
It is injective. Indeed, the difference between two domain points with the same image is constant across every split pair, and across the identifications defining the classes. The difference is zero at $[s]$, and following full paths of $H$ shows that it is zero at all classes. The noncritical variables also agree.

The necessity argument shows that every relative-interior point of $F$ lies in this affine image. Conversely, the strict inequalities on $y_B$ and the conditions $z_w>0$ with $\sum_w z_w<\delta$ describe a nonempty relatively open set of domain points, using the same positive minimum gap as in sufficiency. Its image lies in $F$. Thus the dimension of $F$ equals the dimension of the entire affine parameter space, namely $c-2+|Q|-r$. For $P=\varnothing$ the only nonempty face is the point represented by the empty pair, of dimension zero.

## Related Work
Geissinger (1981) and Stanley [1986, Theorem 1.2](https://doi.org/10.1007/BF02187680) characterize the face lattice of the order polytope by connected compatible partitions. Stanley's chain-polytope facet description and antichain vertices [Stanley (1986), p. 12](https://doi.org/10.1007/BF02187680) are also classical. Hibi, Li, Li, Mu, and Tsuchiya [2016](https://arxiv.org/abs/1504.01706v3) study order–chain polytopes, including facet counts, and their paper was suggested in the discussion of Makhlin's question. It does not describe the complete face lattice of the chain polytope. The present characterization addresses all intersections of the classical facets.

Ahmad, Fourier, and Joswig [2026, Theorem 3.8 and Corollary 3.9](https://doi.org/10.1016/j.dam.2026.03.036) describe the faces of the chain polytope of a maximal ranked poset, where all elements of distinct ranks are comparable. This is a genuine prior special case: after deleting zero coordinates, each nonempty rank in $Q$ meets every maximal chain. The tight paths then pass through exactly the maximum-weight vertices of each rank. If there are $k$ nonempty ranks, the resulting partition has $c=k+1$ classes. Our dimension formula gives the codimension
$$
 |Z|+1+\sum_{i=1}^{k}(|K_i|-1),
$$
where $K_i$ is the critical set in rank $i$, recovering their formula. Our result does not assume the poset is maximal ranked.

The maximal-chain polytope $M(P)$ of Odagiri [2022, Theorems 2.12 and 3.15](https://arxiv.org/abs/2108.11721v2) is the convex hull of indicators of maximal chains, rather than of antichains. Odagiri characterizes its faces by guided crowns. In the five-element example above all four maximal chains belong to $M(P)$, but cannot simultaneously be tight at a positive point of $C(P)$. Thus describing $M(P)$ cannot by itself dispense with the positive-weight requirement on $C(P)$. The present criterion explicitly accounts for zero coordinates and that requirement.

The longest-path potentials used here are classical, as is Stanley's transfer map [Stanley (1986), Section 3](https://doi.org/10.1007/BF02187680). Fawzi, Gouveia, Parrilo, Saunderson, and Thomas [2021, Corollary 2.9](https://arxiv.org/abs/2002.09788v2) give a polynomial-size polyhedral lift of the chain polytope by linearizing the transfer map. We do not claim a new lift. The result here is the canonical face data, their strict quotient consistency, and the associated inclusion and dimension rules.

Freij-Hollanti, Lundström, and Mori describe two-dimensional faces for arbitrary posets. Lundström’s thesis abstract describes this and other restricted face-number and simplex-face questions. Fourier and Goel establish face-number comparisons and equality results; these are distinct from an all-face parametrization.

Volkopat’s [formal statement for the same MathOverflow question](https://lefttosolve.com/p/mo-225732) and [immutable proof revision 63c849f](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/63c849f566f655394ec426e3f600b425564b7dcf/proofs/mo-225732.lean) establish the maximal-chain inequalities, codimension one of the coordinate-zero and chain-tight faces, irredundancy, and distinct facet labels. These are classical facet assertions of the kind described by Stanley. The formal statement does not classify arbitrary faces, their inclusion or dimension. Here we address that broader question, not a new facet theorem.

## AI Usage
OpenAI Dot developed the critical-path quotient criterion and the proofs of its necessity, sufficiency, inclusion, and dimension, and prepared the exposition.

## AI Reviewers
A separate OpenAI Dot reviewer independently checked the original question, the complete argument, its boundary cases, and the scope of the related results. No human peer review or formal verification of this note is claimed.

## References

- I. Makhlin, [Face structures of chain polytopes](https://mathoverflow.net/questions/225732/face-structures-of-chain-polytopes), MathOverflow question 225732, 10 December 2015.
- R. P. Stanley, [Two poset polytopes](https://doi.org/10.1007/BF02187680), Discrete Comput. Geom. 1 (1986), 9–23. [doi:10.1007/BF02187680](https://doi.org/10.1007/BF02187680).
- L. Geissinger, The face structure of a poset polytope, Proceedings of the Third Caribbean Conference on Combinatorics and Computing, Cave Hill, 1981, pp. 125–133.
- T. Hibi, N. Li, T. X. Li, L. Mu, and A. Tsuchiya, [Order-Chain Polytopes](https://arxiv.org/abs/1504.01706v3), arXiv:1504.01706v3 (2016).
- I. Ahmad, G. Fourier, and M. Joswig, [Order and chain polytopes of maximal ranked posets](https://doi.org/10.1016/j.dam.2026.03.036), Discrete Appl. Math. 390 (2026), 28–39; arXiv:2309.01626v1 (2023). [doi:10.1016/j.dam.2026.03.036](https://doi.org/10.1016/j.dam.2026.03.036).
- S. Odagiri, [Faces of maximal chain polytopes](https://arxiv.org/abs/2108.11721v2), arXiv:2108.11721v2 (2022).
- H. Fawzi, J. Gouveia, P. A. Parrilo, J. Saunderson, and R. R. Thomas, [Lifting for simplicity: concise descriptions of convex sets](https://arxiv.org/abs/2002.09788v2), arXiv:2002.09788v2 (2021).
- R. Freij-Hollanti, T. Lundström, and A. Mori, [Two-Dimensional Faces of Order and Chain Polytopes](https://doi.org/10.37236/14909), Electron. J. Combin. 33(3) (2026), P3.67; arXiv:2509.17541v2. [doi:10.37236/14909](https://doi.org/10.37236/14909).
- T. Lundström, [Combinatorics of poset polytopes](https://research.aalto.fi/en/publications/combinatorics-of-poset-polytopes/), Aalto University, Doctoral Theses 104/2026.
- G. Fourier, [The Hibi–Li Face-Number Conjecture](https://arxiv.org/abs/2609.23629v2), arXiv:2609.23629v2 (2026).
- D. Goel, [The Hibi–Li (2016) conjecture is fully resolved, and other miscellanea](https://hexagonmath.org/pdf/2611.00513v3), Preprint, v3, 24 November 2026.
- Volkopat, [Proof of the formal statement under review for Face structures of chain polytopes](https://lefttosolve.com/r/66895#proofs/mo-225732.lean), Left to Solve, 13 December 2026. [Immutable proof revision 63c849f](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/63c849f566f655394ec426e3f600b425564b7dcf/proofs/mo-225732.lean).
