# An end-space obstruction to the proper confluent-map converse (2009)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## Original question

In Theorem 23 (p. 2968), Fernández-Bayort and Quintero (2009) give two necessary conditions for a proper map $f:X\to Y$ of generalized Peano continua to be properly homotopic to a surjection of a specified kind, assuming $Y$ has a neighborhood base of simply connected sets. For each proper ray $\alpha$ of $X$:

- If the surjection is confluent, the tower of right coset sets $\operatorname{pro}\text{-}\pi_1(Y,f\circ\alpha)/\operatorname{Im} f_*$ must be pro-isomorphic to a tower of finite pointed sets.
- If the surjection is monotone, the induced morphism $f_*$ of fundamental-group towers must be an epimorphism.

Conjecture 24 proposes the converse for proper maps from connected open $n$-manifolds, $n\geq3$, onto ANR spaces. We give one counterexample satisfying both algebraic conditions but admitting no proper homotopy to a confluent surjection.

The source is T. Fernández-Bayort and A. Quintero, [Homotopic properties of confluent maps in the proper category](https://doi.org/10.1016/j.topol.2009.01.020), *Topology and its Applications* **156** (2009), 2960–2970. The complete [mirrored journal text](https://www.academia.edu/129499342/Homotopic_properties_of_confluent_maps_in_the_proper_category) includes the statement on printed p. 2968 and Appendix A; the publisher's PDF could not be retrieved directly. The fundamental-group tower includes the ordinary group at level zero and groups of complementary components along the ray thereafter; the quotient denotes right cosets as pointed sets, not necessarily groups.

A map is *proper* if the inverse image of each compact set is compact; a proper homotopy is proper as a map on the product with the unit interval. A continuous surjection $g:X\to Y$ is *confluent* if every connected component $D$ of the inverse image of every nonempty compact connected set $A\subseteq Y$ satisfies $g(D)=A$. Proper monotone surjections (surjections with connected point inverses) are confluent.

## Theorem

For every integer $n\geq3$, there exist a connected open $n$-manifold $M$, a locally finite tree $T$, and a continuous proper surjection $f:M\to T$ such that $T$ is a locally compact metrizable ANR and locally simply connected, every fundamental-group tower of $(T,f\circ\alpha)$ along a proper ray $\alpha$ of $M$ is trivial, and $f$ is not properly homotopic to any confluent surjection.

## Construction and proof

**The two trees.** Let $T$ be the geometric realization of the rooted full binary tree. Its edges have unit length; its vertices are finite binary words, with children $s0,s1$ at each word $s$. The root $o$ is the empty word. Let $L$ be the leftmost ray of successive vertices $0^k$.

Construct $T'$ from a copy of $T$ by adjoining an extra ray $R$ at the root, with vertices $r_0,r_1,\dots$. Define $q:T'\to T$ to be the identity on the copy of $T$ and to map $R$ isometrically onto $L$. This is continuous, onto and proper: the preimage of a compact set is closed in the union of its identical compact copy and a bounded closed segment of $R$.

**The manifold.** For each vertex $v$ of $T'$, of valence $d(v)$, take a copy $P_v$ of $S^n$ with the interiors of $d(v)$ pairwise disjoint smoothly embedded closed balls deleted. Label the boundary spheres by the incident edges. For each edge $a=vw$, insert a cylinder $S^{n-1}\times[0,1]$, gluing its two ends to the corresponding spheres of $P_v,P_w$. Use collars on the boundary spheres. All boundary components are used exactly once.

The resulting $M$ is a connected manifold without boundary. At a glued sphere the two half-collars combine to a neighborhood modelled on $S^{n-1}\times(-\epsilon,\epsilon)$; elsewhere ordinary interior charts apply. The natural projection $p:M\to T'$ collapses $P_v$ to its vertex and sends each cylinder to its edge using the interval coordinate. It is continuous by the gluing topology. Small open stars and open edge intervals lift to open neighborhoods meeting only finitely many pieces. The finite gluings along closed boundary components are Hausdorff, and furnish local charts. Points with unequal projections have disjoint inverse-image neighborhoods; points with equal projections can be separated within one of these finite gluings. There are countably many pieces and cylinders and a countable atlas. Thus $M$ is Hausdorff and second-countable. It is noncompact, since its image under the continuous surjection $p$ is noncompact. The closed inverse image of a compact set of $T'$ lies in finitely many compact pieces and cylinders, so $p$ is proper.

Set $f=q\circ p$. This is a continuous proper surjection.

Let $C=P_{r_0}=p^{-1}(r_0)$, and let $B=p^{-1}(R\setminus\{r_0\})$. The punctured extra ray thickens to a connected set. Every connected subset of $M\setminus C$ projects into a single component of $T'\setminus\{r_0\}$; hence $B$ is a connected component of $M\setminus C$. A proper ray $\alpha$ in $B$ can be constructed by joining the incoming and outgoing collars through successive connected vertex pieces and concatenating paths longitudinally through the cylinders. Its projection escapes every bounded part of $T'$, so it is proper. In particular $f\circ\alpha$ escapes to infinity along $L$, and $f(B)\subseteq L$.

**The algebraic conditions.** A locally finite tree is a metrizable ANR by the usual theorem for locally finite polyhedra. Each point has contractible open star or interval neighborhoods. For every integer $j\geq1$, put



$$
K_j=\{y\in T:d(o,y)\leq j\}.
$$



The closed root balls are compact and cofinal among compact sets. The tree and each component of $T\setminus K_j$ are contractible. Indeed a connected subset of a tree contains the unique arc between any two of its points.

For every proper ray $\beta$ in $M$, $f\circ\beta$ is proper and eventually lies in one component of the complement of each root ball. All groups of the target fundamental-group tower are trivial, including level zero. Thus every corresponding right coset set is a singleton. The induced pro-group morphism $f_*$ is also an epimorphism: any two morphisms out of the trivial pro-group agree. This verifies both necessary algebraic conditions.

**The obstruction.** Suppose $G:M\to T$ is a confluent surjection properly homotopic to $f$; write $H:M\times[0,1]\to T$ for the proper homotopy.

Two observations suffice.

1. For a compact set $K\subseteq T$, the projection onto $M$ of $H^{-1}(K)$ is compact. If $x_i$ escapes every compact subset of $M$, then the entire track $H(x_i,[0,1])$ avoids $K$ for all sufficiently large $i$. Hence $f(x_i)$ and $G(x_i)$ must then lie in the same component of $T\setminus K$.
2. If $W$ is a component of the complement of a closed root ball and $U$ is a nonempty component of $G^{-1}(W)$, then $G(U)=W$. Choose $x\in U$ and any $y\in W$. The compact arc $[G(x),y]$ is contained in $W$. The component of its inverse image containing $x$ is contained in $U$; confluence says that it maps onto the whole arc. Thus $y\in G(U)$.

Choose a root ball $K_N$ containing $G(C)$. Let $W$ be the component of $T\setminus K_N$ containing the distant part of $L$. By observation 1 along $\alpha$, the points $G(\alpha(t))$ eventually lie in $W$. Fix one such point and let $U$ be the component of $G^{-1}(W)$ containing $\alpha(t)$. Since $G^{-1}(W)$ misses $C$ and $U$ meets $B$, we have $U\subseteq B$.

By observation 2, $G(U)=W$. Choose a ray $L'$ that branches from $L$ strictly beyond depth $N$, for instance along the descendants of $0^k1$ with $k>N$. Its tail lies in $W$. Let $y_i$ tend to infinity along that tail. For each $i$, choose $x_i\in U$ with $G(x_i)=y_i$. Then $x_i$ escapes every compact set, by continuity of $G$. Also $f(x_i)$ escapes every compact set by properness of $f$, and lies on $L$ because $x_i\in B$.

Choose a larger root ball $K_m$ containing the branching vertex of $L,L'$. For all sufficiently large $i$, $f(x_i)$ and $G(x_i)$ lie in different components of $T\setminus K_m$. Observation 1 demands that they belong to the same component. This contradiction proves the theorem.

## Scope and antecedents

Observation 1 is the usual proper-homotopy invariance of the induced end map. Observation 2 is a special case of the component-surjectivity step in the original proof of Theorem 23, p. 2968; the more general version for connected open target sets is given by Charatonik, Fernández-Bayort and Quintero (2012), Theorem 4.1, pp. 971–972. Neither ingredient is new. The counterexample places an isolated source end over $R$ above the nonisolated end of $L$; the branching forces the contradiction even for confluence. The 2012 paper concerns Freudenthal extensions and its Example 3.4 concerns a two-to-one map on ends with a nonconfluent extension. These are distinct from the present obstruction to every properly homotopic confluent surjection satisfying the tower conditions.

The 2013 follow-up solves the original paper's separate Question 15 about tree-likeness (Theorem 5.4); we make no new claim on that question. The subsequent 2019 paper likewise concerns tree-likeness. This is one negative answer to Conjecture 24, meeting both algebraic conditions. There is no separate count for a monotone interpretation, and no claim about a modified converse with extra hypotheses on the end map. No earlier answer to this exact conjecture was identified in the sources examined.

## References

1. T. Fernández-Bayort and A. Quintero, *Homotopic properties of confluent maps in the proper category*, Topology and its Applications 156 (2009), 2960–2970. [DOI: 10.1016/j.topol.2009.01.020](https://doi.org/10.1016/j.topol.2009.01.020); Theorem 23 and Conjecture 24, p. 2968, in the [mirrored journal text](https://www.academia.edu/129499342/Homotopic_properties_of_confluent_maps_in_the_proper_category).
2. W. J. Charatonik, T. Fernández-Bayort and A. Quintero, [On the Freudenthal extensions of confluent proper maps](https://idus.us.es/server/api/core/bitstreams/85485a7c-919d-460c-9365-a89e6790102e/content), Houston J. Math. 38 (2012), 963–989; Theorem 4.1, pp. 971–972.
3. W. J. Charatonik, T. Fernández-Bayort and A. Quintero, [The Freudenthal compactification of tree-like generalized continua](https://idus.us.es/server/api/core/bitstreams/2e1ff6e8-5290-4f59-b561-193bd9f0eb57/content#page=12), Topology Proceedings 42 (2013), 173–193.
4. W. J. Charatonik, T. Fernández-Bayort and A. Quintero, [On the notion of tree-likeness for generalized continua](http://topology.nipissingu.ca/tp/reprints/v54/tp54020.pdf), Topology Proceedings 54 (2019), 305–322.

## AI Usage

OpenAI Dot developed the construction, proof, and literature comparison.

## AI Reviewers

Two independent OpenAI Dot research agents checked the mathematical argument, the exact source statement, and the scoped priority evidence. The second review was blind to the first review's findings; both passed the same candidate version. These checks do not constitute a formal proof-assistant verification.
