# A direct level-weighted bijection from increasing trees to m-Dyck paths (2018)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## Abstract

Increasing $(m+1)$-ary trees on $n$ labeled vertices admit a direct weight-preserving bijection with individually labeled $m$-Dyck paths of length $(m+1)n$. The construction assembles trees in decreasing vertex-label order and records the rank of the child root at each occupied slot. A conservation law for crossings of the number of free roots preserves the independent vertex-level weights as well as the child-slot weights. This supplies the direct bijective proof requested by Pétréolle, Sokal and Zhu for their previously established extended multivariate Eulerian polynomial identity.

## Original question

In §12.2.3 of their [2018 preprint, p. 88](https://arxiv.org/pdf/1807.03271v1#page=88), Pétréolle, Sokal and Zhu request a direct bijection from increasing $(m+1)$-ary trees on $n$ vertices to suitably labeled $m$-Dyck paths, preserving the statistics in Theorem 12.11(a) or at least its specialization Theorem 12.1(a). Both the path and its labels may depend on the vertex labels. The question is repeated in their [2020 accepted manuscript, pp. 88–89](https://discovery.ucl.ac.uk/id/eprint/10101894/1/1807.03271v2.pdf#page=89). They had already proved the polynomial identity via labeled reversed $m$-Łukasiewicz paths and odd contraction.

Fix $m\ge1$ and put $p=m+1$. The vertices of an increasing $p$-ary tree have distinct labels $[n]$; every parent has smaller label than its children, and each vertex has $p$ ordered child slots indexed by $0,\ldots,m$. Each edge in slot $s$ receives weight $x_s$. The level of vertex $i$ is
$$
L_i=\#\{j>i:\operatorname{parent}(j)<i\},
$$
not its depth in the tree. With independent variables $c_0,c_1,\ldots$, the source's Eq. (12.26) defines
$$
P_n^{(m)}=c_0x_0 Q_{n-1}^{(m)}
=\sum_T x_0\prod_{e\in E(T)}x_{\operatorname{slot}(e)}
\prod_{i=1}^{n}c_{L_i}\quad(n\ge1),
$$
where $Q_{n-1}^{(m)}$ is the generating polynomial on $n$ vertices divided by the mandatory factor $c_0$ of the largest vertex. Also $P_0^{(m)}=1$.

An $m$-Dyck excursion starts at zero, remains nonnegative and returns to zero using rises of size $1$ and falls of size $m$. Let $S_n^{(m)}$ be its generating polynomial for length $pn$, with each fall from height $h$ weighted $\alpha_h$ and each rise weighted $1$. The known identity (Theorem 12.11(a)) is
$$
P_n^{(m)}=S_n^{(m)}(\boldsymbol\alpha),\qquad
\alpha_{m+s+pk}=(k+1)c_k x_s
\quad(0\le s\le m,\ k\ge0).
$$

## Theorem

Label each fall departing height $h=m+s+pk$ by an integer in $[k+1]$; assign that labeled fall weight $c_kx_s$. Rises are unlabeled and have weight one. For every $m\ge1$ and $n\ge0$, there is a direct bijection from increasing $p$-ary trees on $[n]$ to these labeled excursions of length $pn$ such that the path weight is
$$
x_0\prod_{e\in E(T)}x_{\operatorname{slot}(e)}
\prod_{i=1}^{n}c_{L_i}
\quad(n\ge1).
$$
The empty tree maps to the empty excursion with weight one.

### Construction and height invariant

Process the tree vertices in decreasing order $n,n-1,\ldots,1$. Maintain the list of free roots of disjoint assembled components, in increasing label order, initially empty.

For vertex $i$, scan its slots $s=0,\ldots,m$ before inserting $i$ in the list. An empty slot produces a rise. An occupied slot contains a child $j>i$ that is currently a free root: it has already been processed, its parent has not yet been inserted, and earlier slots of $i$ consume other children. Output a fall labeled by the rank of $j$ in the current list, remove $j$, and attach its component to $i$ in slot $s$. After all slots, insert the assembled vertex $i$ in the list.

Omit the first rise (the largest vertex has empty slot zero). Append a final fall with rank one, removing the sole remaining root $1$. This last fall is fictitious on the tree side.

Suppose the next retained step is slot $s$ of a vertex whose group began with $C$ free roots. If $r$ earlier slots of the same group were occupied, the current list size is $A=C-r$. The path height is
$$
h=pA+s-1.
\tag{1}
$$
Indeed, a completed group with $d$ occupied slots changes the height by $p(1-d)$ and the list size by $1-d$. Within the current group, $s$ scanned slots with $r$ falls change the height by $s-pr$. Omitting the initial rise subtracts one. At the first retained step ($s=1$, $A=0$), (1) gives height zero.

A true fall consumes a free root, so $A\ge1$ and
$$
h=m+s+p(A-1)\ge m.
$$
The fall is legal and its allowed ranks are precisely $[A]$. Every rise is legal. The height after a completed group with $C'$ free roots is $pC'-1$. After processing all vertices, the only root is $1$, so the appended rank-one fall starts at height $m$ and ends at zero. There are exactly $n$ falls (the $n-1$ tree edges and the final fall) and $mn$ rises. Each true fall has weight $c_{A-1}x_s$; the appended fall has weight $c_0x_0$.

### Inverse

Every nonempty $m$-Dyck excursion starts with at least $m$ rises and ends with a fall from height $m$; the last label must be one. Delete this last fall, restore the initial rise and split the resulting $pn$ steps into groups of $p$ slots in vertex order $n,\ldots,1$.

The first group consists exclusively of rises, creating vertex $n$. Inductively, read each group: a rise leaves a slot empty, while a fall takes the free root at its recorded rank, attaches it at that slot and removes it from the list. Insert the new vertex after its slots. Formula (1) applies to these operations as well. A legal fall has $h\ge m$, forcing $A\ge1$, and its permitted rank is in $[A]$. All free roots have larger labels than the vertex being assembled. Attaching disjoint components preserves acyclicity and the increasing condition. The height before the deleted last fall was $m$, so the final group leaves exactly one free root. The result is a tree rooted at $1$. Every operation uses the same slot and ordered list in both directions, proving bijectivity.

### Conservation of the level weights

The root count begins and ends at zero. It decreases by one on each true attachment, increases by one after each vertex is assembled, and decreases by one at the final fictitious removal.

At the insertion of vertex $i$, the free roots still present are exactly the vertices $j>i$ whose parent has label less than $i$: in the induced forest on labels greater than $i$ its roots have parents of label at most $i$, and the roots with parent $i$ have just been consumed. The insertion is therefore a crossing from $L_i$ to $L_i+1$.

Each downward crossing from $k+1$ to $k$ is a path fall carrying level factor $c_k$, including the terminal crossing. Every boundary $k\leftrightarrow k+1$ is crossed equally often in both directions because the count starts and ends at zero (telescope the indicator of the count being greater than $k$). Hence
$$
\prod_{\text{falls}}c_k=\prod_{i=1}^n c_{L_i}.
$$
The child-slot factors and the extra $x_0$ have already been checked. This proves the theorem, and summing over the labeled excursions gives the stated known identity directly.

### Example

For $m=2$, take the tree on four vertices with slot-labeled edges $1\xrightarrow{0}3$, $1\xrightarrow{1}2$, $2\xrightarrow{2}4$. Processing vertices $4,3,2,1$ yields respectively $UU$, $UUU$, $UUD_2$, $D_2D_1U$, then the appended $D_1$. Here subscripts denote ranks, not lengths. The falls depart from heights $7,5,3,2$, giving slot indices $2,0,1,0$ and level indices $1,1,0,0$. The tree levels of vertices $1,2,3,4$ are $0,1,1,0$. Both weights are $x_0^2x_1x_2c_0^2c_1^2$.

## Related work and scope

The polynomial identity, its degree-grouping framework and its proof by forward frontier ranks followed by odd contraction are due to Pétréolle, Sokal and Zhu (2018), Proposition 7.6, Lemmas 12.17–12.18 and Theorem 12.11. Their construction extends the classical Flajolet–Françon path-diagram method and credits Kuba and Varvak for a closely related general-arity forward placeholder construction. Dumont's 1986 Propositions 2 and 7 already give a direct S-fraction proof in the classical binary setting.

The underlying tree-to-slot occupancy encoding is also known. Tewari (2016/2019), Theorem 4.4 and §6, relates increasing trees to staircase rook placements. Deb (2021/2023), §4.2, gives the general-arity assignment of a rook to a parent-slot column and a child row. In this interpretation, our free-root labels rank still-unused eligible rows; the raw tree–rook map is not new. Deb's binary profiles in §4.1 use the stammering-tableau framework of Josuat-Vergès (2017), Lemma 3.2 and Proposition 3.8. Deb's [31 July 2020 talk, slide 121](https://manjilsaikia.in/seminar/Bishal_Deb.pdf#page=121) also announces generalized Stirling rational-Dyck profiles and their enumeration; the corresponding unpublished master's thesis was not available for comparison. Thus neither the unweighted general profile nor the basic occupancy correspondence is claimed as new. Wallner (2023) gives related boxed Dyck inversion-table bijections in the ordinary binary setting.

Pétréolle and Sokal (2021) use forward insertion for increasing forests; Bitonti, Deb and Sokal (2024/2026) give related labeled Motzkin and Schröder path constructions. Ding, Mu and Zhu (2026) establish continued fractions for two-color generalized Eulerian polynomials through differential equations and exponential Riordan arrays. Their accessible stated result is a specialization without the independent level variables considered here; the full journal text was not available for comparison. These antecedents distinguish the specific contribution of the present note: a direct individually ranked bijection for arbitrary finite $m$ whose root-count crossing conservation simultaneously preserves all the independent $c_k$ and $x_s$. No new polynomial identity, raw occupancy encoding, enumeration, classical special case, or other open question is claimed.

## References

- Pétréolle, Sokal and Zhu (2018/2023), [arXiv:1807.03271v1](https://arxiv.org/abs/1807.03271v1), [DOI](https://doi.org/10.1090/memo/1450).
- Flajolet (1980), *Combinatorial aspects of continued fractions*, Discrete Mathematics 32, 125–161.
- Dumont (1986), [*Pics de cycle et dérivées partielles*](https://www.mat.univie.ac.at/~slc/opapers/s13dumont.pdf), SLC B13a.
- Kuba and Varvak (2021), [*On path diagrams and Stirling permutations*](https://www.mat.univie.ac.at/~slc/wpapers/s82kuba.pdf), SLC B82c.
- Tewari (2016/2019), [*Gessel polynomials, rooks, and extended Linial arrangements*](https://doi.org/10.1016/j.jcta.2018.11.017), [arXiv:1604.06894](https://arxiv.org/abs/1604.06894).
- Josuat-Vergès (2017), [*Stammering tableaux*](https://doi.org/10.23638/DMTCS-19-3-3).
- Deb (2020), [*Combinatorics of Stammering Tableaux*](https://manjilsaikia.in/seminar/Bishal_Deb.pdf#page=121), talk slides.
- Deb (2021/2023), [*Bijection between Increasing Binary Trees and Rook Placements on Double Staircases*](https://doi.org/10.37236/10926), [arXiv:2112.04872](https://arxiv.org/abs/2112.04872).
- Wallner (2023), [*Dyck paths and inversion tables*](https://2023.permutationpatterns.com/booklet/bookletco.pdf#page=142), Permutation Patterns 2023, pp. 142–144.
- Pétréolle and Sokal (2021), [*Lattice paths and branched continued fractions II*](https://doi.org/10.1016/j.ejc.2020.103235), [arXiv:1907.02645](https://arxiv.org/abs/1907.02645).
- Bitonti, Deb and Sokal (2024/2026), [*Thron-type continued fractions for some classes of increasing trees*](https://doi.org/10.37236/13670), [arXiv:2412.10214](https://arxiv.org/abs/2412.10214).
- Ding, Mu and Zhu (2026), [*Stieltjes moment property of the generalized Eulerian polynomials*](https://doi.org/10.1016/j.aam.2026.103077).

## AI Usage

OpenAI Dot developed the direct rank construction, proof and exposition.

## AI Reviewers

Two separate OpenAI Dot research agents independently checked the original question, mathematical proof and related literature; the second review was blind to the first review's verdict.
