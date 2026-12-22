# Near-perfect congruent partitions: connected and disconnected pieces (2010)

Alexey Kravatskiy  
Assisted by OpenAI Dot.

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

## Original question

For a fixed planar region and a prescribed number of pieces, a congruent packing is **near-perfect** if the uncovered area can be made arbitrarily small. Congruence allows all plane isometries. In [arXiv:1002.0122v3, §2 item 5](https://arxiv.org/pdf/1002.0122v3#page=2), R. Nandakumar asks whether:

> if the tiles are allowed to be non-convex and arbitrarily complex, can we always achieve, for any $N$, a ‘near-perfect’ congruent partition

The basic problem uses polygonal tiles, which ordinarily have connected interiors; the spiral example suggests that reading without stating it separately. We answer both readings. The broader family is [TOPP #73](https://topp.openproblem.net/p73), posed in 2009; the exact planar approximation question above occurs in the July 2010 revision.

## Theorem and proof

**Theorem.** For every scalene triangle $K$ there is $\varepsilon_K>0$ such that any pair of congruent polygonal pieces of $K$ with connected, pairwise disjoint interiors leaves area at least $\varepsilon_K$ uncovered. In fact, the same bound holds for congruent connected open subsets $U,V\subset K$ with $U\cap V=\varnothing$, when the unused area is measured as $|K|-|U|-|V|$. Thus an input triangle admits arbitrarily good two-piece congruent packings with connected polygonal pieces if and only if it is isosceles. If disconnected pieces are allowed, every bounded polygon has arbitrarily good congruent packings for every positive number of pieces.

For finite polygonal tiles, their boundaries are null sets; replacing each by its interior preserves covered area. Simply connected pieces are not required in the open-set theorem.

**Free-set lemma.** Let $h$ be an orientation-preserving fixed-point-free plane homeomorphism. If $W$ is open and connected with $W\cap hW=\varnothing$, then $W\cap h^mW=\varnothing$ for every nonzero integer $m$. This is the connected-set form of the Brouwer free-disk lemma. For any alleged orbit pair inside $W$, join the two points by a simple polygonal arc inside $W$ and take a small closed topological disk inside $W$ containing the arc. A free closed disk has disjoint iterates. Alternatively, use Lucien Guillou, *On the structure of homeomorphisms of the open annulus*, Ann. Fac. Sci. Toulouse Math. (6) 20 (2011), 367–378, [Lemma 2.1](https://www.numdam.org/item/AFST_2011_6_20_2_367_0.pdf#page=4), doi:10.5802/afst.1295 with $U=V=W$; the set of integer return times is an interval and omits both $1$ and $-1$. See also Frédéric Le Roux, *Free planar actions of the Klein bottle group*, Geom. Topol. 15 (2011), 1545–1567, [p.1556](https://msp.org/gt/2011/15-3/gt-v15-n3-p07-p.pdf#page=12), for the free closed disk property.

**Elementary translation proof (22 December revision).** In the applications, we need only translations. If an open connected $W$ disjoint from $W+v$ met $W+nv$ for a nonzero integer $n$, join two distinct orbit points inside $W$ by a simple arc. With $v=(h,0)$, project under $\Pi(x,y)=\exp(2\pi(y+\mathrm i x)/h)$. Choose the repeated projected point with earliest second visit; such a pair exists by compactness, because uniform continuity and the minimum nonzero lift displacement $h$ separate repeated parameter values by a positive distance. Between the two visits the projected arc is a Jordan loop, whose winding number around zero is nonzero and hence $\pm1$. Its two lifts differ by $\pm v$, a contradiction. This proves the translation lemma directly and also applies to the angular translation in the polar covering (an open half-plane).

**Lemma 1 (small motions).** Let $K$ be bounded, $D=\operatorname{diam}(K)$, and $M=\sup_{x\in K}\|x\|$ in fixed Cartesian coordinates. Suppose $U\subset K$ is open and connected and $gU\cap U=\varnothing$. If $g$ is translation by $v\ne0$, then $|U|\le D\|v\|$. If $g=R_\theta x+b$ is a nonidentity rotation with principal angle $-\pi\le\theta\le\pi$, then
$$
|U|\ \le D\bigl(M|\theta|+\tfrac\pi2\|b\|\bigr).
$$

*Proof.* For a translation, use Cartesian coordinates with the translation horizontal. By the free-set lemma, the section of $U$ on every horizontal line contains at most one representative in each coset modulo $\|v\|\mathbb Z$. Its one-dimensional measure is therefore at most $\|v\|$ (partition the line into fundamental periods and translate back). The vertical projection of $K$ has length at most $D$.

For a rotation with center $c$, the fixed point $c$ is not in $U$. Use the polar covering $(r,t)\mapsto c+r(\cos t,\sin t)$, with $r>0$, $t\in\mathbb R$, and take one path component $W$ of the full inverse image of $U$. It is open, connected, and maps onto $U$ by lifting paths starting at a chosen lift. The translation $h(r,t)=(r,t+\theta)$ has $W\cap hW=\varnothing$, since intersection would project into $U\cap gU$. The covering space is homeomorphic to the plane, so the free-set lemma applies; every angular section has one-dimensional measure $\le|\theta|$ by the same period argument as above.

The polar covering is injective on $W$. Otherwise $W$ would contain two points related by a nonzero deck shift $t\mapsto t+2\pi k$. The shifted component would then intersect $W$, hence equal it. A nonempty open angular section at one fixed positive radius would consequently be periodic with nonzero period, forcing infinite measure, a contradiction. The polar area formula for this injective lift gives
$$
|U|\le|\theta|\int_{r_{\min}}^{r_{\max}}r\,dr\le |\theta|D(\|c\|+M),
$$
where $r_{\max}-r_{\min}\le D$. Finally $\|b\|=2|\sin(\theta/2)|\,\|c\|$ and $2|\sin(\theta/2)|\ge 2|\theta|/\pi$. This also handles rotation centers tending to infinity. $\square$

**Lemma 2 (the mate-cover test).** Let $K$ be a scalene triangle. The only plane isometry $g$ with $K\subseteq gK\cup g^{-1}K$ is the identity.

*Proof.* Equivalently every $x\in K$ must have at least one mate among $gx,g^{-1}x$ in $K$. We use the following local implication. If $p$ has just one sign of mate, say $q=g^\sigma p$, and $q$ has just its inverse sign, then the germ of $K$ at $p$ maps onto the germ at $q$ by $g^\sigma$. The unavailable mates lie outside the closed $K$ and remain outside in small neighborhoods; the mate-cover condition thus yields the two opposite inclusions. In particular if $p,q$ are vertices then their interior angles agree.

A nonzero translation cannot mate a unique vertex on a supporting line parallel to that translation. Of the two such parallel supports at least one contains only a vertex, since two sides of a triangle cannot be parallel.

A reflection (including a half-turn by the same involution argument) satisfies $g=g^{-1}$, so the mate-cover condition forces $gK=K$, impossible for nonidentity when all sides differ.

For a nontrivial rotation about $c$, let $S$ consist of the points of $K$ farthest from $c$. Strict convexity of squared distance implies $S$ consists of vertices only, and $c\notin S$. Every mate of a point in $S$ that lies in $K$ must lie in $S$, since the radius is unchanged. A singleton $S$ is impossible; a pair gives two mutually unique mates (after the half-turn exception already handled), hence two equal interior angles. If all three vertices lie in $S$, their mate graph has no isolated vertex, hence at least two distinct edges of chord length $2r|\sin(\theta/2)|$. That implies two equal side lengths.

For a genuine glide reflection, choose coordinates $g(x,y)=(x+a,-y)$ with $a\ne0$. Both choices flip $y$, so the projection of $K$ to the $y$-axis must be a symmetric interval. If one extreme support contains an edge and the other a single vertex, every point of the edge would need to mate to the lone vertex on the opposite support; at most two points can do so. Otherwise both supports are unique vertices. The two choices $gx,g^{-1}x$ are distinct, so at each of those vertices only one can land at the other and the signs are automatically inverse. Their angles must therefore agree. This finishes the four isometry types. $\square$

**Proof of the theorem.** If the conclusion were false, there would be congruent connected open pairs $U_j,g_jU_j\subset K$ with disjoint interiors and $2|U_j|\to |K|$. Write $g_j(x)=Q_jx+b_j$ with $Q_j\in O(2)$. Nonemptiness and containment give $\|b_j\|\le2M$, so along a subsequence $g_j$ converges to an isometry $g$, including uniform convergence of maps and inverses on $K$. Every covered point belongs to $g_jK\cup g_j^{-1}K$. If $x\in K$ were outside $gK\cup g^{-1}K$, fix a small ball around it disjoint from that closed union and still disjoint from the transformed copies for all sufficiently large $j$, by Hausdorff convergence. The ball meets $K$ in positive area even if $x\in\partial K$. This contradicts the coverage assumption. By Lemma 2 the limit is the identity. Since determinant is continuous, for large $j$ the maps preserve orientation and are nonidentity translations or rotations with $\theta_j\to0,b_j\to0$. Lemma 1 then implies $|U_j|\to0$, the final contradiction.

For an isosceles triangle, reflection across its symmetry axis gives a perfect two-piece partition. Finally, for any bounded polygon and any prescribed $N$, choose all small axis-parallel grid rectangles of size $N\eta\times\eta$ contained in its interior. These finitely many rectangles cover all but a neighborhood of the boundary whose area tends to zero. Divide each chosen rectangle into $N$ unit-indexed vertical strips of width $\eta$. For each strip index $j$, take the union across chosen rectangles. The $N$ unions are translates by $j\eta$, and have disjoint interiors. They may be disconnected. Thus connectivity is exactly the issue controlling the universal approximation assertion in §2 item 5. $\square$

**Point-only contacts.** Closure connectedness is weaker than connected interior. For a triangle on its longest horizontal side with roof function $H$, take consecutive intervals $I_i=[2i\eta,(2i+2)\eta]$ with $H_i=\min_{I_i}H>\eta$. Use upper rectangles $[2i\eta,(2i+1)\eta]\times[\eta,H_i]$ and join neighbouring ones by bottom squares $[(2i+1)\eta,(2i+2)\eta]\times[0,\eta]$ (only between successive rectangles). The union and its translate by $(\eta,0)$ have disjoint interiors, connected closures, and lie in the triangle. Their covered area tends to the area of the triangle by continuity of $H$. This does not form a pair of ordinary simple polygonal tiles.

## Related work and scope

- R. Nandakumar, [arXiv:1002.0122v3](https://arxiv.org/abs/1002.0122v3), §2 item 5, is the explicit near-perfect question. [TOPP #73](https://topp.openproblem.net/p73) records the broader 2009 family, including the different worst-case convex optimization and exact decision issues. Use 2010 for the exact item unless the archived 2009 version is found with it explicitly.
- Nandakumar, [*Cutting Mutually Congruent Pieces from Convex Regions*, arXiv:1012.3106v3 (2011), §2 Lemma 1 and Corollary](https://arxiv.org/pdf/1012.3106#page=2) already gives positive deficit in some acute scalene triangles for **convex** pieces; it uses a straight separator obtained from convexity. Theorem above addresses arbitrary nonconvex connected pieces, for every scalene triangle.
- Nandakumar’s later [2020 exact convex-versus-nonconvex question](https://mathoverflow.net/questions/370302/a-claim-on-partitioning-a-convex-planar-region-into-congruent-pieces) explicitly asks connected pieces bounded by a simple curve and has a pentagon counterexample to the different assertion that an exact nonconvex tiling implies an exact convex tiling. His [September 2026 exact decision question](https://mathoverflow.net/questions/515286/given-a-polygon-to-decide-whether-it-can-be-cut-into-two-mutually-congruent-pol) cites his convex-only result in the background and separately permits nonconvex connected pieces. That is not a proof of the approximation assertion.
- Targeted searches for the exact near-perfect connected assertion, Brouwer-free-disk plus congruent packings, 2025–26 arXiv/Hexagon, and the author's follow-up did not find the nonconvex-deficit theorem. No priority claim.

## AI Usage

OpenAI Dot (Astra 6.3, Max reasoning) developed the argument, checked the sources, and drafted this note.

## AI Reviewers

An independent OpenAI Dot pass checked the limiting mate condition, the isometry cases, the polar-cover argument, and the disconnected construction. The proof has not been formalized in Lean.

