# Antipodal-free orbit pivots for compact symmetry groups (2016)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

Every orbit-maximal compact subgroup of the orthogonal group not containing the negative identity admits a finite family of orbits, with no antipodal intersections, whose common linear symmetry group is precisely the given group. The proof combines two invariant polynomial differences and then uses finite descent of compact subgroups. This establishes the orbit conjecture in Remark A.3 of Didier, Meerschaert and Pipiras and removes the dimensional restriction from their spectral measure construction.

## Original question

Let $G$ be a compact subgroup of $O(m)$, where $m\ge1$. Write $Gx=\{gx:g\in G\}$. In the terminology of [1, (3.38)], $G$ is **maximal** if it contains every compact group with exactly the same orbits as $G$. This is not maximality among proper subgroups of $O(m)$.

For the construction of certain spectral measures, Didier, Meerschaert and Pipiras [1, Lemma A.5] require a suitable family of orbits. Assuming $-I\notin G$, the key step is (A.15): when an intermediate domain symmetry group $H$ properly contains $G$, find a nonzero $x$ with $-x\notin Gx\subsetneq Hx$. Their proof establishes this in dimension two. They write:

> “it is currently a conjecture that the claim (A.15) holds in general.”

[Didier, Meerschaert and Pipiras, Remark A.3, p. 73; (A.15), p. 72](https://www.stt.msu.edu/~mcubed/OFBFsymmetries.pdf#page=35), also [arXiv:1609.01007v1, pp. 33–34](https://arxiv.org/pdf/1609.01007v1#page=34). We establish the conjecture and the remaining case of Lemma A.5.

## Simultaneous orbit separation

**Theorem 1.** Suppose $G\subseteq O(m)$ is compact and maximal in the orbit-equivalence sense, with $-I\notin G$. For every subgroup $H$ of $GL(m,\mathbb R)$ properly containing $G$, there is a nonempty Zariski-open dense set of vectors $x$ satisfying
$$
-x\notin Gx,\qquad Gx\subsetneq Hx.
\tag{1}
$$
In fact, for any fixed $h\in H\setminus G$, we can require $hx\notin Gx$.

**Proof.** We recall the classical separation of compact-group orbits by invariant polynomials [2, §3.2(2)]. Given two distinct orbits, choose the continuous function equal to zero on the first compact orbit and one on the second. Approximate it by a polynomial within $1/3$ on their union by Stone–Weierstrass. Averaging this polynomial over $G$ using Haar probability gives an invariant polynomial that still separates the two orbits.

Consider the group
$$
G^\sharp=\{T\in GL(m,\mathbb R): Tx\in Gx\ \text{for all }x\in\mathbb R^m\}.
$$
Every such $T$ preserves the Euclidean norm, so $G^\sharp$ is contained in $O(m)$. It is a group: the product preserves orbits, and if $y=Tx$ then $x\in Gy$, which gives the inverse condition. The orbits are closed, so this group is closed in $O(m)$. It contains $G$ and has the same orbits, hence $G^\sharp=G$ by maximality.

Because $-I\notin G$, there is a vector $u$ with $-u\notin Gu$. Similarly, for the chosen $h\in H\setminus G$ there is $v$ with $hv\notin Gv$. Choose invariant polynomials $p,q$ separating these respective pairs. Then the polynomial differences
$$
P(z)=p(-z)-p(z),\qquad Q(z)=q(hz)-q(z)
$$
are nonzero polynomials. Since their product is nonzero, its nonvanishing locus is a nonempty Zariski-open dense subset of $\mathbb R^m$. At every such point both required orbit exclusions hold by invariance of $p,q$. Since $h\in H$, (1) follows. The orbit conditions are preserved by multiplication of $x$ by a nonzero scalar, so the vector can be normalized to unit length. $\square$

## A finite family of antipodal-free orbits

**Theorem 2.** Under the hypotheses on $G$ of Theorem 1 there is a finite positive measure $\Lambda$ on the unit sphere whose support spans $\mathbb R^m$, whose support and reflected support are disjoint, and whose full linear symmetry group is exactly $G$. Its support is a finite union of compact $G$-orbits.

**Proof.** If $m=1$, $G=\{1\}$, and $\Lambda=\delta_1$ suffices. For $m\ge2$, $G$ cannot act transitively on the unit sphere, since then it would be orbit-equivalent to $O(m)$ and maximality would force $G=O(m)$. Each orbit is compact with empty interior in the sphere. Indeed, a nonempty interior would, by the group action, make the orbit open; since the sphere is connected, it would equal the sphere. Consequently the cone over each orbit, including the origin, is closed and nowhere dense in $\mathbb R^m$.

The proof of Theorem 1 gives an open dense set of vectors with $-x\notin Gx$. We may therefore choose $m$ independent unit vectors $x_j$ in succession, avoiding the span of earlier choices and the finitely many cones over earlier positive and negative orbits. In particular all the sets $Gx_j$ and $-Gx_j$ are pairwise disjoint.

For any current list $D$ of the chosen unit vectors let
$$
H_D=\{L\in GL(m,\mathbb R):
 L(Gx)=Gx\ \text{for all }x\in D\}.
$$
This is a compact group containing $G$. To see compactness, the list contains a basis, and both $L$ and $L^{-1}$ send each of the basis vectors to the unit sphere. Their norms are therefore uniformly bounded. Every matrix limit of elements of $H_D$ remains invertible, and both the limit and its inverse preserve each orbit by closedness. Thus the group is closed and bounded in matrix space.

If $H_D\ne G$, choose $h\in H_D\setminus G$. By Theorem 1 there is a unit vector $x$ with $-x\notin Gx$ and $hx\notin Gx$, avoiding the closed nowhere-dense cones over all earlier positive and negative orbits. Appending $x$ strictly decreases $H_D$, since $h$ does not preserve the new orbit. Such a process must stop: these are compact Lie groups by the closed subgroup theorem, and a strict decrease either lowers dimension or, at equal dimension, fixes the identity component and lowers the finite number of connected components. At termination $H_D=G$.

Write the final orbits as $O_j=Gx_j$, $1\le j\le k$. Let $\lambda_j$ be the image of normalized Haar measure of $G$ under $g\mapsto gx_j$, and let $r_j$ be the number of connected components of $O_j$. The number $r_j$ is finite because a compact Lie group has finitely many components. The measure $\lambda_j$ has full support on $O_j$. The group acts transitively on these components, so each has $\lambda_j$-mass $1/r_j$. Following the component-mass construction in [1, (3.40)], define
$$
\Lambda=\sum_{j=1}^k j r_j\lambda_j.
$$
Every component belonging to $O_j$ has measure $j$. A linear symmetry of $\Lambda$ permutes the connected components of its support and preserves their masses. Since the component masses distinguish the orbits, it must preserve each $O_j$, hence it belongs to $H_D=G$. Conversely $G$ preserves $\Lambda$ by Haar invariance. The finite family of chosen orbits spans $\mathbb R^m$ and is disjoint from its reflected family, as required. $\square$

## Application to the spectral measure

Retain the matrix hypothesis (A.10) from [1, Lemma A.5] in the case $-I\notin G$. Thus $A=A_1+iA_2$ with real $n\times n$ matrices $A_1,A_2$, $A_1A_1^T$ positive definite, and $A_2A_1^T-A_1A_2^T\ne0$. Let
$$
M=AA^*=R+iJ,
$$
where $R=A_1A_1^T+A_2A_2^T$ is positive definite and $J=A_2A_1^T-A_1A_2^T$ is nonzero. Regard the scalar measure from Theorem 2 as a Borel measure on $\mathbb R^m$ supported on the sphere and define, for every Borel set $E$,
$$
\Xi(E)=M\Lambda(E)+\overline M\,\Lambda(-E).
$$
This is the matrix-valued measure in (A.11). It is Hermitian and positive semidefinite because $M$ and $\overline M$ are so, and $\Xi(-E)=\overline{\Xi(E)}$. The support of $\Xi$ is precisely the union of the positive and negative orbits: the trace is strictly positive on any open set meeting either support. This union has finitely many disjoint connected components, as in (A.12).

For an invertible linear map $L$, write $L_\#\mu$ for the image measure. Since $L$ commutes with the antipodal map, preservation of $\Xi$ entails preservation of both the scalar sum $\Lambda(E)+\Lambda(-E)$, from its real part, and the difference $\Lambda(E)-\Lambda(-E)$, from its imaginary part. Here the nonzero matrices $R$ and $J$ allow us to compare a nonzero entry in each part. Adding the two scalar identities gives $L_\#\Lambda=\Lambda$, so $L\in G$. Conversely every element of $G$ preserves $\Xi$. Thus $S^{\rm dom}(\Xi)=G$, establishing (A.13). This part of the argument itself does not require the disjointness of the positive and negative supports.

The result gives the case $-I\notin G$ in arbitrary dimension. The complementary case $-I\in G$ is already established in [1]. No classification of all pairs of domain and range symmetries is asserted.

## Related Work

Meerschaert and Veeh [3] characterize the maximal compact groups that arise as symmetries of full probability measures. Proposition 3.4 and Lemma A.2 of [1] already provide finite orbit selection and component-mass weighting without the antipodal constraint. The invariant-polynomial separation used above is classical [2]; the additional step is choosing a simultaneous witness for the two exclusions in (1). The finite descent uses this witness to avoid all previous positive and negative orbits and thereby provides the desired constrained construction. Later spectral models of vector-valued fields, such as the multivariate Matérn construction of Yarger, Stoev and Hsing (2024 preprint, 2026 publication) [4], discuss domain symmetries but do not give this higher-dimensional antipodal orbit argument.

## AI Usage

OpenAI Dot developed the simultaneous orbit-separation argument and the associated finite measure construction, and checked the relevant literature.

## AI Reviewers

A separate OpenAI Dot researcher independently checked the original question, the complete argument, and relevant prior work.

## References

1. G. Didier, M. M. Meerschaert and V. Pipiras. *Domain and range symmetries of operator fractional Brownian fields*. Stochastic Processes and their Applications 128 (2018), 39–78. [DOI](https://doi.org/10.1016/j.spa.2017.04.003), [arXiv:1609.01007v1](https://arxiv.org/abs/1609.01007v1).
2. P. W. Michor. [*Isometric Actions of Lie Groups and Invariants*](https://www.mat.univie.ac.at/~michor/tgbook.pdf). Lecture notes, draft of 21 March 2005.
3. M. M. Meerschaert and J. A. Veeh. *Symmetry groups in d-space*. Statistics & Probability Letters 22 (1995), 1–6. [DOI](https://doi.org/10.1016/0167-7152(94)00039-B).
4. D. Yarger, S. Stoev and T. Hsing. *Multivariate Matérn Models—A Spectral Approach*. Statistical Science 41 (2026), 69–98. [DOI](https://doi.org/10.1214/24-STS948), [arXiv:2309.02584v2](https://arxiv.org/abs/2309.02584v2).
