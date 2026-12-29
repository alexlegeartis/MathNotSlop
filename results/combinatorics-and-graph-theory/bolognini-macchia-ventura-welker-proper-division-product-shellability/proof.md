# Shellability of proper division products of pure posets (2015)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

We prove that the proper division product of any finite family of finite pure bounded shellable posets is shellable in the nonpure sense. This answers Question 1.6 of Bolognini, Macchia, Ventura and Welker (2015), restated as Question 5.1 in the 2017 journal article. The proof lifts a shelling of the proper division product of chains to the product of general factors, using the rank patterns of maximal chains and the shellings of the factors.

## The question

A finite bounded poset has a unique minimum and a unique maximum. We call it pure if every maximal chain has the same length. For a bounded poset $P$, let $\Delta(P)$ be the order complex of its proper part, namely the simplicial complex of chains of $P$ omitting the two endpoints.

If $P_i$ has minimum $0_i$ and maximum $1_i$, equip the Cartesian product of the $P_i$ with the order
$$
 x<_p y \quad\Longleftrightarrow\quad
 x\ne y\ \text{and, for every }i,\quad
 x_i=y_i=0_i\text{ or }x_i<_{P_i}y_i .
$$
The *proper division product* $P_1\times_p\cdots\times_p P_n$ consists of all tuples below or equal to the top tuple under the reflexive closure of this order. Its bottom is the tuple of minima. The only possible repeated coordinate along a strictly increasing product chain is the minimum in that coordinate.

Bolognini, Macchia, Ventura and Welker [2015, Question 1.6, p. 3](https://arxiv.org/pdf/1511.04558v1#page=3) ask whether $\Delta(P\times_p Q)$ is shellable when $P,Q$ are pure bounded shellable posets. The identical question appears in Macchia's 2016 presentation [Macchia 2016, p. 75](https://www.mat.uc.pt/~combdays/6thAbstracts/Macchia.pdf#page=75) and in the journal article [2017, Question 5.1, p. 2108](https://doi.org/10.1137/15M1049142). The shellability sought for the product is nonpure.


> Is $\Delta(P\times_p Q)$ shellable?

**Theorem.**
If $P_1,\ldots,P_n$ are finite pure bounded shellable posets, then $\Delta(P_1\times_p\cdots\times_p P_n)$ is shellable.


## Proof

Write $R=P_1\times_p\cdots\times_p P_n$. The rank of a point in a bounded pure poset is well defined: any two saturated chains from the bottom to that point can be extended with the same saturated chain to the top, and the resulting maximal chains have equal lengths. Denote the rank function of $P_i$ by $\rho_i$ and its top rank by $r_i$. Put
$$
 D=C_{r_1+1}\times_p\cdots\times_p C_{r_n+1},
$$
where $C_{r_i+1}$ is the chain of ranks $0,\ldots,r_i$. Theorem 1.1 of [Bolognini et al. 2017](https://doi.org/10.1137/15M1049142) proves that $\Delta(D)$ is shellable. We will use this known result.

The nonpure shelling criterion [Björner–Wachs 1996](https://doi.org/10.1090/S0002-9947-96-01534-6) is the following. For any facet $F$ preceding a different facet $G$, there must exist a facet $H$ preceding $G$ and a vertex $v\in G\setminus F$ such that
$$
 G\setminus H=\{v\},
 \qquad F\cap G\subseteq H\cap G.
 \tag{1}
$$
Indeed, every intersection of $G$ with an earlier facet must lie in a codimension-one face of $G$ already present. The criterion also covers single-vertex facets, whose codimension-one face is empty.

### Rank patterns of maximal chains

A full product chain includes both endpoints. In every coordinate its different entries form a chain in the corresponding factor, which can be extended to a full maximal chain of that factor. Choose such an extension in every coordinate. Their proper division product is an induced subposet of $R$, which we call a grid. The coordinatewise rank map identifies this grid with $D$.

A full product chain contained in a grid is maximal in $R$ if and only if its rank image is maximal in $D$. To see the forward implication, any rank tuple that could be inserted in the image lifts to an insertion in the grid, since every rank occurs exactly once in each chosen factor chain. Conversely, if a tuple in $R$ could be inserted between two consecutive members of the chain, its rank vector would lie strictly between their rank vectors in $D$: in each coordinate the order either increases strictly or repeats the unique bottom. This would give an insertion in $D$, a contradiction. Thus the equivalence holds.

Consequently any replacement of factor coordinates by points of the same rank which still gives a chain preserves maximality. Also every facet of $\Delta(D)$ lifts to a facet of $\Delta(R)$ in any chosen grid. If the proper part of $R$ is empty, the theorem is immediate; otherwise proceed as follows.

### An order on the facets

For each $i$, choose a shelling $C_{i,1},\ldots,C_{i,m_i}$ of the maximal chains in the proper part of $P_i$, and adjoin the endpoints to every chain. For a factor with empty proper part there is just one such full chain. Choose also a shelling of $\Delta(D)$.

For a facet $F$ of $\Delta(R)$, let $F_i$ be the set of its positive-rank coordinates in the $i$-th factor. These coordinates are strictly below the top: an interior tuple cannot have a coordinate equal to a non-bottom top. Thus $F_i$ is a chain in the proper part of $P_i$. Define
$$
 j_i(F)=\min\{j:F_i\subseteq C_{i,j}\},\qquad
 J(F)=(j_1(F),\ldots,j_n(F)).
$$
Let $T(F)$ be the index of the rank-pattern facet of $F$ in the chosen shelling of $\Delta(D)$. The tuple $J(F)$ specifies a grid containing $F$; inside that grid, $T(F)$ determines $F$ uniquely. Order the facets lexicographically by $(J(F),T(F))$.

Consider a facet $F$ earlier than $G$. There are two cases.

**Different grids.**
Suppose $J(F)<J(G)$, and let $i$ be the first coordinate in which they differ. Then $j_i(F)<j_i(G)$. In the $i$-th factor shelling, criterion (1) supplies an index $k<j_i(G)$ and a proper point $x$ not in $C_{i,j_i(F)}$ such that
$$
 C_{i,j_i(G)}\setminus C_{i,k}=\{x\}.
$$
As both full chains contain one point of every rank, they differ by replacing $x$ with another point $x'$ of the same rank.

The point $x$ belongs to $G_i$. Otherwise $G_i\subseteq C_{i,k}$, contrary to the minimality of $j_i(G)$. Since $x$ has positive rank, it occurs in exactly one vertex $v$ of the product facet $G$. Replace the $i$-th coordinate of $v$ by $x'$, retaining all other vertices and coordinates. The result is a chain $H$: its $i$-th projection now lies in $C_{i,k}$, and all other coordinates and their comparisons are unchanged. Its rank pattern is unchanged, so the rank-pattern argument makes it a facet. The new vertex is distinct from every retained vertex, whose rank patterns differ from its own.

For the other coordinates $j_\ell(H)=j_\ell(G)$ when $\ell\ne i$, while $j_i(H)\le k<j_i(G)$. Thus $H$ precedes $G$. Since $x\notin C_{i,j_i(F)}$, we have $v\notin F$. The replacement gives (1).

**The same grid.**
Suppose $J(F)=J(G)$. In this grid the rank-pattern facet of $F$ precedes that of $G$. Apply (1) in the fixed shelling of $\Delta(D)$ to obtain the earlier rank-pattern facet $D'$ with the required one-vertex exchange and intersection inclusion. Lift $D'$ to the same grid, obtaining a facet $H$ of $\Delta(R)$. By construction $j_i(H)\le j_i(G)$ for every $i$; if some inequality is strict then $H$ precedes $G$ lexicographically. If all are equal, its rank-pattern index is earlier. In both cases the lifted exchange gives (1).

The criterion is satisfied for every ordered pair of distinct facets. This proves shellability for the whole product. $\square$

## Related Work

The chain-factor theorem and the stronger fact of dual CL-shellability for chain factors belong to the original authors ([2015](https://arxiv.org/abs/1511.04558v1), [2017](https://doi.org/10.1137/15M1049142)). We use their shelling of a rank grid and the ordinary nonpure facet-exchange criterion; the additional argument lifts it to arbitrary pure shellable factors. Shellability of ordinary Cartesian products is classical [Björner–Wachs 1997](https://doi.org/10.1090/S0002-9947-97-01838-2), but the order considered here forbids repetition of positive coordinates and is not the Cartesian product order. It also does not constrain the coordinates to equal ranks, as a Segre product does.

The conclusion applies directly to any finite number of factors, without presupposing purity of intermediate products. We do not assert shellability for arbitrary nonpure factors, a CL-labeling of the general product, or an answer to the separate homology persistence question (Question 1.7 in the preprint and Question 5.2 in the journal). The accessible later sources checked did not yield the general theorem above; this is a scoped literature comparison, not an absolute claim of historical priority.

## AI Usage
OpenAI Dot developed the proof.

## AI Reviewers
A separate OpenAI Dot researcher independently verified the mathematical proof, the exact source questions, and scoped prior work, and identified the earlier 2015 preprint formulation. No human peer review or proof-assistant verification is claimed.
