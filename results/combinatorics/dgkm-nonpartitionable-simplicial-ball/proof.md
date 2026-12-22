# Original question

Duval, Goeckner, Klivans and Martin ask in Question 4.1:

> “Is every simplicial ball partitionable?” *[Duval et al., Question 4.1, p. 10](https://arxiv.org/pdf/1504.04279v1#page=10) (Duval et al. 2015)*

They had disproved the more general conjecture for Cohen–Macaulay complexes, but their absolute counterexample is not a ball: three tetrahedra meet at each triangle in its common gluing disk. Here, partitionability means that all faces, including the empty face, are a disjoint union of intervals $[R,F]=\{U:R\subseteq U\subseteq F\}$ with a facet $F$ as upper endpoint.



**Theorem 1**. *There is a nonpartitionable PL $3$-ball with face vector $(30,134,183,78)$, listing the nonempty face counts from vertices through tetrahedra.*



# Construction

In one half of the example there are common vertices $5,c$, and three slots indexed by $i$ modulo three. In slot $i$ the vertices $1_i,4_i,7_i,8_i,9_i,a_i,b_i$ are distinct from all other vertices. We omit the subscript when speaking about one slot; concatenated symbols denote simplices.

Let $P$ be the triangulated hexagonal disk with cyclic boundary $1_0,a_0,1_1,a_1,1_2,a_2$, with each boundary edge coned to $c$. Attach a triangle $1a9$ along each side $1a$ to form a disk $P^+$. Begin with the ball $5*P^+$. In each slot attach the tetrahedron $149a$ along its base triangle $1a9$; the vertex $4$ is new. The resulting ball has boundary triangles $149$ and $159$ in each slot, and has no edge $45$.

Attach in each slot the five-tetrahedron ball from (Duval et al. 2016, Remark 3.6), with facets $$1589,\qquad 1489,\qquad 1458,\qquad 1457,\qquad 4578.$$ This is a ball: in the displayed order the successive tetrahedra attach along $189$, $158\cup148$, $145$, and $458\cup457$, respectively. Attach this ball to the current complex along the two boundary triangles $149$ and $159$, which form a disk. These triangles are exactly the intersection. The only possible common vertices are $1,4,9,5$; any extra common face would contain $45$, which the central ball does not have. An earlier slot shares only $5$ with this one. This produces a PL $3$-ball $G$. We use throughout the PL fact that two PL $3$-balls joined along a PL $2$-disk in their boundaries form a PL $3$-ball. It follows by standardizing each boundary disk to a hemisphere by PL Schoenflies on $S^2$, and extending over the balls.

In $\partial G$ take the disk $D$ formed by $P$ and the strips $14a,147,478$ in the three slots. Each strip attaches one triangle at a time along $1a,14,47$, respectively. All these triangles lie in the boundary. The disk $D$ need not be induced: for instance $148$ is not in it. We modify the boundary to remove the source of the extra incidences without changing the tetrahedra used in the obstruction below.

For each $i$, attach the cone with new apex $b_i$ over the closed star of $1_i$ in $D$, along that star. The star is a disk obtained by coning the path $$L_i=(a_{i-1},c,a_i,4_i,7_i)$$ from $1_i$. The three stars have no common triangles, so each remains an embedded boundary disk when it is used. Let $H$ be the resulting PL $3$-ball. In its boundary, replace each of the three stars in $D$ by $b_i*L_i$. This gives a disk $E$ combinatorially identical to $D$ with $1_i$ renamed $b_i$. The new fan triangles are boundary triangles because they are in the part of each new cone boundary outside its attaching disk.

The disk $E$ is induced in $H$. Its vertices are $c$ and $a_i,4_i,7_i,8_i,b_i$ in the three slots. Restriction to those vertices reduces $5*P^+$ to faces of the core $P$ without the $1_i$, each ear cap to the edge $4_i a_i$, each five-tetrahedron ball to $4_i7_i8_i$, and each new cone to $b_i*L_i$. All these faces are in $E$. Now join two copies of $H$ along $E$ by matching the labels of $E$, leaving all other labels distinct between copies. Inducedness guarantees that there are no extra common simplices. The result $B$ is a PL $3$-ball.

# Why no partition exists

Call the edge $48$ of each slot its shared edge. The two copies have three shared edges in total: the edge $48$ of each slot is identified only with the corresponding edge in the other copy. In contrast, the two vertices labelled $5$ are distinct.

The following incidences are unchanged from the individual five-tetrahedron ball: $489$ belongs only to $1489$; $148$ belongs only to $1489$ and $1458$; $45$ belongs only to $1458,1457,4578$; and $57$ belongs only to $1457,4578$. The initial central ball and ear caps contain none of those four faces. The added star cones contain no $5,8,9$. The other half contains no copy of this slot’s $1,5,9$, and each of the four specified faces contains at least one of these three labels. These facts give the claimed incidences in $B$.

Suppose there were a partition. We show that each slot has an interval with a facet of its own five-tetrahedron ball as upper endpoint that covers either $48$ or $5$. Suppose none covers $48$. Then $489$ must be covered under its sole facet $1489$. This interval cannot contain $148$, since it would contain their intersection $48$. Therefore $148$ is covered under $1458$. That interval cannot contain $458$, again because their intersection is $48$; hence it cannot contain its subface $45$. It follows that $45$ is covered under either $1457$ or $4578$. The same dichotomy holds for $57$. Both intervals must contain $457$, which lies between either edge and its upper endpoint, so they are the same interval. Their intersection vertex $5$ is therefore covered under that facet.

In each half, at most one of the three slots can cover the vertex $5$ in an interval with a facet of its own five-tetrahedron ball as upper endpoint. Thus each half must cover at least two of the shared edges using its own facets. But the two halves together share only three such edges. This contradicts disjointness of the intervals.

# A stronger obstruction: fractional partitions

Adiprasito asked in 2023 whether, for a triangulated ball with real weights on all faces (including the empty face), the conditions $$\sum_{U\in[G,F]}\omega(U)\geq 0
 \quad\text{for all facets }F\text{ and faces }G\subseteq F$$ imply nonnegative total weight (Adiprasito 2023). The same ball gives a negative answer.



**Theorem 2**. *The PL ball above has a signed face weighting of total weight $-1$ whose sum on every interval ending at a facet is nonnegative. It has no fractional partition.*





*Proof.* In each of the six slots assign weight $-1$ to $489,148,45,57$ and $+1$ to $1489,1458,457$. Also give weight $+1$ to each of the three shared edges $48$, once across both halves, and to each half’s vertex $5$, once per half. Give weight zero to every other face. The 24 negative and 23 positive faces are distinct after these identifications, so the total is $-1$.

Only the four local facets listed above contain negative faces. In an interval ending at $1489$, its positive top offsets either negative triangle; if the interval contains both $489$ and $148$, it contains their intersection $48$ as well. In an interval ending at $1458$, the positive top offsets either negative face; if it contains both $148$ and $45$, it contains $458$ above $45$ and hence their intersection $48$. Finally, in intervals ending at $1457$ or $4578$, either negative edge $45$ or $57$ forces the positive superface $457$; both force their intersection vertex $5$. Other intervals contain no negative face. Thus every interval sum is nonnegative. The included verifier independently enumerates all 1,248 intervals: 1,068 have sum zero and 180 have sum one.

If nonnegative coefficients of the facet intervals covered every face with total coefficient one (a fractional partition), weighting those intervals by their coefficients and summing would force the total face weight to be nonnegative, a contradiction. ◻



# Facet list

For each $i$, take the following 13 tetrahedra of $H$: $$\begin{gathered}
 5c1_i a_i,\quad 5c a_i1_{i+1},\quad
 51_i a_i9_i,\quad 1_i4_i9_i a_i,\\
 1_i58_i9_i,\quad 1_i4_i8_i9_i,\quad
 1_i4_i58_i,\quad 1_i4_i57_i,\quad 4_i57_i8_i,\\
 1_i b_iuv\qquad (uv\text{ one of the four edges of }L_i).
\end{gathered}$$ Take two copies of this list with labels common precisely at the vertices of $E$. The accompanying script lists the facets or checks the counts and inducedness. The proof does not depend on running it.

# Related Work

The five-tetrahedron ball and the local interval obstruction come from Duval, Goeckner, Klivans and Martin (Duval et al. 2016), specifically Remark 3.6 and the argument of Theorem 3.3. We use three copies with a common vertex to force two distinct edges in each half, and glue the halves along one induced boundary disk. This avoids the nonmanifold gluing in their absolute counterexample. They also note that convexly realizable simplicial balls are partitionable; the construction does not contradict that result. Sanyal’s answer to Adiprasito’s question exhibited a non-ball Cohen–Macaulay complex with no fractional partition (Sanyal 2023); the signed certificate here uses a PL ball.

# AI Usage

An OpenAI topology research agent assembled the three-slot construction, found the induced-disk modification, and checked the facet counts and interval obstruction. A separate OpenAI research pass derived the signed-face witness for the stronger fractional question.

# AI Reviewers

An independent OpenAI geometry research agent checked the PL gluings, the boundary disk and its inducedness, the full face counts from the facet list, and the survival and use of the local interval obstruction in the final ball. The signed-face certificate was also independently checked by direct interval analysis and exact enumeration.





Adiprasito, Karim. 2023. “Signed Measures and Poset Inequalities.” <https://mathoverflow.net/questions/454551/signed-measures-and-poset-inequalities>.





Duval, Art M., Bennet Goeckner, Caroline J. Klivans, and Jeremy L. Martin. 2015. “A Non-Partitionable Cohen–Macaulay Simplicial Complex.” <https://arxiv.org/abs/1504.04279v1>.





———. 2016. “A Non-Partitionable Cohen–Macaulay Simplicial Complex.” *Advances in Mathematics* 299: 381–95. <https://doi.org/10.1016/j.aim.2016.05.011>.





Sanyal, Raman. 2023. “Answer to Signed Measures and Poset Inequalities.” <https://mathoverflow.net/a/454739>.




