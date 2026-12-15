# Hamiltonian Decompositions of Wreath Products of Digraphs

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

We prove the Alspach–Bermond–Sotteau wreath-product assertion whenever the second factor has at least four vertices and both factors admit nonempty directed Hamilton decompositions. This completes the cases with second factor of order at least four left open by Lacaze-Masmonteil (2026). The construction uses two matchings in a Latin square. Swapping two symbols along a selected alternating cycle produces precisely the factors that can absorb the arcs inside the copies of the second digraph. A second construction treats products with one directed cycle in each factor of even order.

## 1. The question and result

All digraphs are finite, without loops or parallel arcs; both orientations of an edge may be present. A directed Hamilton decomposition partitions the arcs into directed cycles that each visit every vertex. The wreath product $G\wr H$ has vertex set $V(G)\times V(H)$ and an arc $(g,u)\to(g',u')$ if either $g\to g'$ in $G$, or $g=g'$ and $u\to u'$ in $H$.

Alspach, Bermond and Sotteau [1] proposed that the wreath product of two Hamilton-decomposable digraphs is Hamilton-decomposable. The unrestricted statement has known exceptions when the second factor has two or three vertices [2,3]. For second factor of order at least four, Lacaze-Masmonteil [3,4] established all cases except (i) an even directed first cycle and an even second factor having an odd number of decomposition cycles in the interior range, and (ii) a first directed cycle of length two and a second directed cycle of even length at least six. More precisely, (i) is the gap in [4, Theorem 4.2], and (ii) is the gap in [3, Theorem 1.6].

**Theorem 1.** Suppose $G$ and $H$ each have a nonempty directed Hamilton decomposition and $|V(H)|\geq 4$. Then $G\wr H$ has a directed Hamilton decomposition.

The result here covers all second-factor orders at least four. It makes no new assertion for a second factor of order two or three.

## 2. A permutation criterion

Compose permutations from right to left. Let $X$ be a set of $m$ symbols and let $z\in X$. A set of $m$ permutations $(r_i)$ is *regular* if $(r_i(x))_i$ lists $X$ without repetition for each $x\in X$. Equivalently, the permutations are the rows of a Latin square. Inverting every row preserves regularity. For $r(z)\ne z$, put $\widehat r=(z,r(z))r$; this fixes $z$ and deletes $z$ from its cycle in $r$.

For an even directed cycle of length $n$, place a copy of $X$ at each of its vertices. A family of permutation rows $\sigma_{ij}$, where $j$ indexes consecutive layers, partitions the interlayer arcs into $m$ spanning cycle covers if it is regular for each $j$. Its $i$th cover is a Hamilton cycle whenever $\sigma_{i,n-1}\cdots\sigma_{i,0}$ is an $m$-cycle.

**Lemma 2.** Suppose there are two regular sets $(p_i)$ and $(q_i')$ on $X$. Suppose $m-c$ products $q_i'p_i$ are $m$-cycles, and each of the other $c$ products fixes $z$ and is an $(m-1)$-cycle on $X\setminus\{z\}$, with both factors moving $z$. Then $\vec C_n\wr H$ is Hamilton-decomposable for every even $n\geq 2$ if $H$ admits a decomposition into $c$ directed Hamilton cycles on $X$.

**Proof.** In interlayer order use the pairs $(p_i,q_i')$ followed by $(n-2)/2$ copies of $(p_i,p_i^{-1})$. All interfaces are regular. The first $m-c$ rows give Hamilton cycles. In each of the other rows,
$$
\widehat q_i'\widehat p_i
 = (z,q_i'(z))(q_i'(z),q_i'p_i(z))q_i'p_i
 = q_i'p_i.
$$
The truncations of $p_i$ and its inverse are themselves inverse, so the full truncated product is an $(m-1)$-cycle off $z$.

Independently relabel the copy of $H$ in each layer so the marked vertex $z$ has as out-neighbors precisely the heads of the $c$ incoming interlayer arcs leaving the preceding marker in the designated rows. These heads are distinct and are different from $z$. Choose each row's local Hamilton cycle to be the unique one containing the corresponding outgoing marked arc. Deleting that local marked arc gives a spanning path from its head to the marker. The paths, linked by the incoming interlayer arcs from the preceding markers, make a Hamilton cycle through all layers. The complementary arcs in that row and those local cycles form another directed Hamilton cycle: suppressing the marker in each layer leaves the interlayer permutations $\widehat\sigma_{ij}$ on $X\setminus\{z\}$, whose product is a single cycle. The two Hamilton cycles use every arc assigned to that row, exactly once. Different rows use disjoint arcs. This proves the lemma. This is the permutation criterion of Ng and Lacaze-Masmonteil [2,4], included here with the identity in the special case we use.

## 3. Constructing any interior number of designated rows

**Lemma 3.** The two regular sets in Lemma 2 exist whenever $2\leq c\leq m-2$.

**Proof.** Choose an $m$-cycle $P$, a marked vertex $z$, and put $v=P(z)$ and $T=(z,v)$. Take a Latin square with two prescribed symbols: in row $i$, place $z$ in column $i$ and $v$ in column $\pi(i)$, where $\pi$ has exactly two cycles, of lengths $c$ and $m-c$. Choose its designated $c$-cycle to exclude column $z$. The remaining entries can be filled: after removing the two matchings for $z$ and $v$ from the complete row–column bipartite graph, the remaining graph is $(m-2)$-regular; repeatedly applying Hall's theorem partitions its edges into perfect matchings for the remaining symbols.

Let $q_i$ be the resulting rows and $p_i=q_i^{-1}P$. Interchange the two symbols $z,v$ in the designated $c$ rows and call the result $q_i'$. The set of columns containing either of these symbols in the designated rows is exactly the designated cycle, with each of its columns seeing each symbol once; the interchange preserves the Latin property. Outside the designated rows the pair product is $P$. In the designated rows it is $TP$, which fixes $z$ and has one cycle on $X\setminus\{z\}$. Since column $z$ contains neither symbol in these rows, $q_i'(z)\ne z$, and $p_i(z)=q_i^{-1}(v)\ne z$. Lemma 2 applies.

## 4. A single designated row for even second-factor order

**Lemma 4.** The two regular sets in Lemma 2 exist for $c=1$ and every even $m\geq 6$.

**Proof.** On $X=\{0,\ldots,m-1\}$ put $z=0$, $B=(0)(1,2,\ldots,m-1)$, $T=(0,1)$ and $P=TB$, an $m$-cycle. We use a derangement $K$ such that $K(0)=1$, $K(1)\ne0$, and both $KB$ and $K^{-1}B$ are $m$-cycles. For $m=6,8$ the following lists are the images of $0,1,\ldots,m-1$:

| $m$ | $K$ | $KB$ | $K^{-1}B$ |
|-----|-----|------|-----------|
| $6$ | $1,3,4,5,0,2$ | $1,4,5,0,2,3$ | $4,5,1,2,3,0$ |
| $8$ | $1,3,4,0,6,7,2,5$ | $1,4,0,6,7,2,5,3$ | $3,6,1,2,7,4,5,0$ |

To increase $m$ by four, insert four new symbols $a,b,d,e$ consecutively between the last nonzero symbol and $1$ in $B$, and extend $K$ by $(a,d)(b,e)$. In each of $KB$ and $K^{-1}B$ the old arc from the last nonzero symbol is now a path through $d,b,a,e$ to its old head. Hence both products stay cyclic, and $K$ stays a derangement with the stated conditions at $0,1$. This covers both even residue classes modulo four.

Put $D=TKT$. For the first two rows of a Latin square take $q_1=\mathrm{id}$ and $q_2=D$. Let $s=D^{-1}(1)$. We have $D(1)=0$, $D(0)\notin\{0,1\}$ and $s\notin\{0,1\}$. Impose $q_3(s)=0$ and $q_3(0)=1$. Neither prescription duplicates an entry in its column. To complete row 3, remove the two prescribed column–symbol pairs from the matching problem. The remaining bipartite graph has two parts of size $m-2$, and each vertex has degree at least $m-4\geq (m-2)/2$. A balanced bipartite graph with minimum degree at least half the part size has a perfect matching by Hall: a nonempty set no larger than half the part size has at least that many neighbors; a set larger than half touches every vertex of the opposite part. This fills row 3. The other rows can be completed by the same regular bipartite matching argument as in Lemma 3.

In the first three rows the column positions of $(0,1)$ are $(0,1)$, $(1,s)$, and $(s,0)$. Before proceeding, permute the input columns uniformly so that marker column $0$ is not one of these three columns. This does not change the permutation $q_2q_1^{-1}=D$ as a map of symbols. Put $p_i=q_i^{-1}P$ after this relabeling, then swap symbols $0,1$ in the first three rows to obtain $q_i'$. The swap preserves the Latin property as in Lemma 3. Now exchange the first two members of the family $(q_i')$, without changing $(p_i)$. The first two paired products are
$$
Tq_2q_1^{-1}P=TDT B=KB,\qquad
Tq_1q_2^{-1}P=TD^{-1}T B=K^{-1}B.
$$
Both are full cycles. The third paired product is $TP=B$, and both its factors move $0$ since column $0$ contains neither special symbol in row 3. All other paired products are $P$. Thus exactly one row has the required truncated product.

## 5. Finishing the proof

For an even directed cycle as first factor, Lemmas 2 and 3 cover every decomposition into $2,\ldots,m-2$ cycles. In the single-cycle case, Lemma 4 covers all even $m\geq 6$; the cases $m=4$ and odd $m\geq5$ follow from [3, Theorem 1.6]. If there are $m-1$ cycles the second factor must be the complete symmetric digraph, and [3, Theorem 1.5] applies for $m\geq4$.

For a general even-order $G$, reserve one cycle of its decomposition and use the preceding argument on its wreath product with $H$. Each remaining directed cycle of $G$ gives only interlayer arcs. Those arcs decompose into Hamilton cycles: take any regular set $(p_i)$, let $q_i=Pp_i^{-1}$ for some full cycle $P$, and use the sequence from Lemma 2 with no designated rows. These decompositions partition the arcs of $G\wr H$. The odd-order first factor is covered by Ng's result [2], as restated in [3, Theorem 1.2]. This proves Theorem 1.

## AI Usage

OpenAI Dot was used to develop the Latin-square constructions, check the permutation calculations and draft the exposition.

## References

1. B. Alspach, J.-C. Bermond and D. Sotteau, [*Decomposition into cycles I: Hamilton decompositions*](https://www-sop.inria.fr/members/Jean-Claude.Bermond/PUBLIS/ABS90.pdf), in *Cycles and Rays* (Montréal 1987), NATO ASI Series C 301 (1990), 9–18.
2. L. L. Ng, [*Hamiltonian decomposition of lexicographic products of digraphs*](https://doi.org/10.1006/jctb.1998.1816), *Journal of Combinatorial Theory, Series B* 73 (1998), 119–129.
3. A. Lacaze-Masmonteil, [*Decompositions of the wreath product of certain directed graphs into directed hamiltonian cycles*](https://doi.org/10.26493/1855-3974.3471.51f), *Ars Mathematica Contemporanea* 26 (2026), P2.04, [preprint text](https://arxiv.org/html/2410.02109), Theorems 1.2, 1.5 and 1.6.
4. A. Lacaze-Masmonteil, [*Hamiltonian decompositions of the wreath product of hamiltonian decomposable digraphs*](https://doi.org/10.1016/j.disc.2026.115012), *Discrete Mathematics* 349 (2026), 115012, [preprint text](https://arxiv.org/html/2412.13392v1), Corollary 3.10 and Theorem 4.2. The theorem and Section 4 identify the remaining interior case as even second-factor order with an odd number of cycles.

