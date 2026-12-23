#### Original question.

Write $w(P)$ for the width of a finite poset $P$ and $d_k(P)$ for the largest size of a union of $k$ antichains (a $k$-family), with $d_0(P)=0$. A chain partition $\mathcal D$ is $k$-saturated if $\sum_{D\in\mathcal D}\min(k,|D|)=d_k(P)$. We measure height $H$ by the number of elements in a longest chain. Call $P$ polyunsaturated if no chain partition is saturated at two nonconsecutive indices in $\{1,\ldots,H-1\}$. West measures height as $H-1$ (West 1986, 106). On p. 114 he asks whether, in a polyunsaturated poset, every maximum $k$-family partitions into antichains of sizes $\Delta_i=d_i(P)-d_{i-1}(P)$, $1\le i\le k$. His Theorem 1 establishes this for his particular recursive family. Since $\Delta_1=w(P)$, it is enough to find a maximum $k$-family of smaller width.



**Theorem 1**. *For every finite nonempty poset $P$ and maximum $k$-family $F$, $$w(F)\ \ge\ \frac{k}{2k-1}\,w(P).$$ For every fixed $H\ge4$ and $2\le k<H$, connected polyunsaturated posets of height $H$ have examples for which this ratio approaches $k/(2k-1)$ and $w(P)-w(F)$ is arbitrarily large.*



#### Lower bound.

Choose a largest antichain $A$ in $P$. Put $f=|F|$, $a=|F\cap A|$, and $u=w(F)$. Partition $F\setminus A$ into $k$ antichains, allowing empty classes. Replace a smallest class by $A$. The resulting $k$-family has size at least $w(P)+(k-1)(f-a)/k$, so maximality in cardinality gives $f+(k-1)a\ge k w(P)$. Since $f\le ku$ and $a\le u$, the bound follows.

#### An equality example.

Take base vertices $v_{i,j}$, with level $i\in\{1,\ldots,k\}$ and column $j\in\mathbb Z/k\mathbb Z$. Join adjacent levels upward within each column. Also join $v_{i,i+r}$ upward to $v_{i+1,i+1+r}$ for each $1\le r<k$ and $i<k$. For each $r$ insert $x_r$ between $v_{k-r,0}$ and $v_{k-r+1,1}$, keeping the old edge. Take the transitive closure, denoted $Q_k$. The levels, with $x_r$ at level $k-r+1/2$, certify acyclicity. The induced order on the base vertices $G$ is unchanged, since a path through an $x_r$ can be compressed along its old edge. Thus $G$ has height $k$ and width at most $k$, using its $k$ columns.

The base vertices of offset $j-i=0$ together with the $x_r$ form an antichain. In a base path, each step either decreases the offset by one or preserves it modulo $k$; preservation at offset zero is forbidden. Two zero-offset vertices cannot be joined, since such a path must decrease at least once but has at most $k-1$ steps. To reach the lower endpoint of $x_r$ from offset zero would take $k-r$ decreases in at most $k-r-1$ steps. From the upper endpoint of $x_r$ to offset zero would take $r$ decreases in at most $r-1$ steps. Finally $x_r$ can only precede $x_s$ if $r>s$, and then their upper and lower endpoints, respectively, require $r-s$ decreases in $r-s-1$ steps. Compress intermediate added vertices in each argument. Thus $w(G)=k$ and $w(Q_k)=2k-1$, the latter upper bound given by the columns and the $k-1$ singletons.

The $k-1$ nonzero-offset diagonals, each together with its $x_r$, are disjoint $(k+1)$-chains. Every $k$-family in $Q_k$ misses at least $k-1$ points. The base grid misses exactly those points, so is maximum and attains equality. Also $Q_k$ has height $k+1$, since a chain uses at most one added point.

#### A bridge that preserves polyunsaturation.

Fix $H\ge4$. Use $C=P_{H-2}$ in Chappell’s notation (Chappell 2002, Definition 2.1 and Lemmas 2.2–2.3). This is a connected ranked polyunsaturated poset of height $H$ with the strong Sperner property: the union of any $\ell$ largest ranks is a maximum $\ell$-family. Its singleton rank zero is $\{u\}$: its first chain has bottom $u$ at rank zero, and each later chain $Q_j$ starts at rank one, with its next-to-top $s_j$ at rank $j$ and $s_{j-1}\lessdot s_j$. Therefore for every $1\le\ell<H$ there is a maximum $\ell$-family of $C$ avoiding $u$, using the $\ell$ largest ranks and omitting rank zero in a tie.

Start with the disjoint sum of $C$ and $t$ copies of the equality example $Q_k$. Put $u<y$ for every maximal vertex $y$ in each attached copy, and call the resulting poset $P_t$. Since $u$ is minimal and each $y$ is maximal, these are the only new comparisons, and every chain crossing between components has exactly two vertices. The height stays $H$ and $P_t$ is connected. All $d_\ell$ retain their disjoint-sum values: for $\ell\ge2$ no forbidden new chain was created, and for $\ell=1$ a largest antichain of $C$ omitting $u$ combines with the largest antichains of the copies.

If a partition is $\ell$-saturated for $2\le\ell<H$, it cannot use a crossing chain. There is a maximum $\ell$-family of $P_t$ omitting $u$, by combining suitable largest families of the components. Each chain of a saturated partition must meet this family in $\min(\ell,\text{chain size})$ points: the per-chain upper bounds add to equality. A crossing chain would contribute at most one instead of two. A hypothetical partition saturated at two nonconsecutive indices thus stays within components, as one of its indices is at least two. Restricting it to $C$ yields saturation at both indices by additivity, a contradiction.

Take a maximum $k$-family $F_0$ of $C$ omitting $u$, and add the base grid in each copy. The resulting maximum $k$-family $F$ has no cross-comparisons, and $$w(F)=w(F_0)+tk,\qquad
  w(P_t)=w(C)+t(2k-1).$$ The ratio converges to the asserted constant and the deficit is at least $t(k-1)$. This refutes the specified size partition because its largest class would need width $w(P_t)$.

The bridge proof works with any finite attached posets of height at most $H$. Thus every such poset occurs as an induced subposet of a connected polyunsaturated poset of height $H$. For example, attaching the four-element height-two poset with both minima below both maxima gives cover cycles, so the adjacent tentative tree suggestion fails as well. This does not classify polyunsaturated posets.

#### The opposite partition need not be completely saturated.

West’s 1985 survey (West 1985, sec. 4.2) also asks whether chain-polyunsaturation forces a completely saturated antichain partition, and suggests the dual question. Both answers are negative, even for connected posets of each respective height or width at least four.

Let $B$ have three bottom vertices $a_1,a_2,a_3$ and three top vertices $b_1,b_2,b_3$, with just the relations $a_1<b_1$, $a_2<b_1$, and $a_3<b_j$ for $j=1,2,3$. It has height two and width four: $\{a_1,a_2,b_2,b_3\}$ is an antichain, and two disjoint comparable pairs plus singletons partition it into four chains. The only partition into two antichains, up to exchange, has sizes $3,3$, since its two levels form the unique bipartition of its connected comparability graph.

Attach $B$ to $C$ by the same bridge as above, with or without the width gadgets. The resulting connected poset still has all $d_r$ equal to the sum of those of the original components. If an antichain partition is completely saturated, the union of its $r$ largest parts must attain $d_r$ for every $r$: the $\ell$-norm of its parts is the sum of the first $\ell$ entries of their conjugate partition, and Greene’s conjugacy theorem (Greene 1976) identifies this for a completely saturated partition with the conjugate of $(d_r-d_{r-1})_r$. Thus each prefix of the sorted parts must restrict to a maximum $r$-family of $B$, by additivity. At $r=2$ it covers $B$ by two parts of sizes $3,3$, but at $r=1$ it would need to cover four vertices of $B$. This is impossible. The same proof applies to the disjoint sum without bridges, which also retains chain-polyunsaturation.

For the dual, take the conjugate of the disjoint sum $C\sqcup B$. Both summands have dimension at most two: use (Chappell 2002, Lemma 2.2(4)) for $C$, and for $B$ take the two linear extensions $$(a_3,b_2,b_3,a_1,a_2,b_1),\qquad (a_2,a_1,a_3,b_1,b_3,b_2).$$ Concatenate first extensions with $C$ before $B$, and second extensions with $B$ before $C$. Reversing the second total order and intersecting it with the first swaps comparability and incomparability on distinct pairs, so interchanges chains and antichains and all their saturation conditions. The conjugate is connected since all cross pairs are now comparable. Its width is $H$, it is antichain-polyunsaturated, and it has no completely saturated chain partition.

#### Related work.

Greene and Kleitman (Greene and Kleitman 1976) proved simultaneous saturation at any two consecutive indices. West gave the nonconsecutive obstructions and proved the proposed conclusion on his specific sequence. Chappell classified feasible profiles for polyunsaturated posets and supplied the base examples used here. The cyclic-offset width example and avoidable-minimum bridge are the additional constructions.

# AI Usage

OpenAI derived the width estimate by retaining the largest antichain classes, constructed the cyclic-offset equality examples, and found the bridge that preserves polyunsaturation at fixed height. It used the preserved profiles and Greene conjugacy to construct opposite-saturation counterexamples. An exact finite check verified the offset antichain and height for $2\le k\le30$; the proof does not depend on computation.

# AI Reviewers

A separate OpenAI reviewer checked the original question, the cyclic-offset incomparabilities, the connected amplification through saturated chain partitions, the six-vertex prefix obstruction, and conjugation by the two linear realizers.





Chappell, Glenn G. 2002. “Polyunsaturated Posets and Graphs and the Greene–Kleitman Theorem.” *Discrete Mathematics* 257: 329–40. <https://doi.org/10.1016/S0012-365X(02)00433-8>.





Greene, Curtis. 1976. “Some Partitions Associated with a Partially Ordered Set.” *Journal of Combinatorial Theory, Series A* 20: 69–79. <https://doi.org/10.1016/0097-3165(76)90078-9>.





Greene, Curtis, and Daniel J. Kleitman. 1976. “The Structure of Sperner $k$-Families.” *Journal of Combinatorial Theory, Series A* 20: 41–68.





West, Douglas B. 1985. “Parameters of Partial Orders and Graphs: Packing, Covering, and Representation.” In *Graphs and Order*, edited by Ivan Rival, 267–350. Reidel. <https://doi.org/10.1007/978-94-009-5315-4_8>.





———. 1986. “Poly-Unsaturated Posets: The Greene–Kleitman Theorem Is Best Possible.” *Journal of Combinatorial Theory, Series A* 41: 105–16. <https://doi.org/10.1016/0097-3165(86)90118-4>.




