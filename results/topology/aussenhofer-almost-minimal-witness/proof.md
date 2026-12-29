# A smaller GTG neighborhood need not witness almost minimality (2010)

Alexey Kravatskiy

## The question

For a symmetric subset $U$ containing zero of an abelian topological group, put
$$(1/n)U=\{x:kx\in U\text{ for }1\le k\le n\},\qquad U_\infty=\bigcap_{n\ge1}(1/n)U.$$
A group-topology-generating (GTG) set is such a $U$ for which the sets $(1/n)U$ form a neighborhood base of a possibly non-Hausdorff group topology; equivalently, $(1/m)U+(1/m)U\subseteq U$ for some $m$ (Außenhofer et al., [Part 1, Lemma 4.9](https://doi.org/10.1016/j.jmaa.2010.04.026)). A Hausdorff group is uniformly free from small subgroups (UFSS) if some symmetric zero neighborhood $W$ has the property that the sets $(1/n)W$ form a neighborhood base for its given topology.

A Hausdorff group $G$ is $U$-locally minimal if no strictly coarser Hausdorff group topology on $G$ keeps $U$ a zero neighborhood. In particular a minimal group is $U$-locally minimal for each zero neighborhood. A GTG zero neighborhood $U$ witnesses almost minimality if $G$ is $U$-locally minimal and $G/U_\infty$ with its quotient topology is UFSS ([Außenhofer et al., Part 2, Theorem 6.5(b), p. 14](https://arxiv.org/pdf/1006.5285v1#page=14)). They ask in [Question 7.1, p. 20](https://arxiv.org/pdf/1006.5285v1#page=20) whether every GTG zero neighborhood contained in such a $U$ also witnesses almost minimality. The answer is negative.

## Construction

Let $\mathbb T=\mathbb R/\mathbb Z$, $L=(\mathbb Z/4\mathbb Z)^{\mathbb N}$, $M=2L$, and $K=L\times\mathbb T$, all with the compact product topology. Let $e_i$ be the $i$th unit coordinate vector in $L$. Choose a transcendental real $\beta$ and put $\alpha_i=\beta^i$, for $i\ge1$. The numbers $1,\alpha_1,\alpha_2,\ldots$ are linearly independent over $\mathbb Q$. Consider the subgroup
$$G=\bigl(M\times(\mathbb Q/\mathbb Z)\bigr)+\langle(e_i,\alpha_i+\mathbb Z):i\ge1\rangle\subseteq K$$
with its inherited topology, where the generated subgroup consists of finite integer linear combinations.

The group $G$ is dense: finitely many $e_i$ coefficients can meet any prescribed finite set of $L$ coordinates, after which a rational circle correction can meet any open circle condition. Moreover,
$$G\cap(L\times\{0\})=M\times\{0\}. \tag{1}$$
Indeed, a zero circle coordinate gives a finite integral combination of the $\alpha_i$ that is rational. Independence forces all the integer coefficients to vanish, as well as the rational circle correction. Identify $M$ with $M\times\{0\}$ below.

The subgroup $G$ contains every element of prime order in $K$: such an element of order two has its $L$ coordinate in $M$, and an element of odd prime order has zero $L$ coordinate; in either case its circle coordinate is rational. Every nonzero closed subgroup $A\le K$ contains an element of prime order. If $A$ meets $L\times\{0\}$ nontrivially, that intersection has exponent dividing four, hence contains an element of order two. Otherwise the projection from $A$ onto $\mathbb T$ is injective and, by compactness, identifies $A$ with a nonzero closed subgroup of the circle. Such a subgroup is finite cyclic or the entire circle, and contains prime-order torsion. Consequently $G$ is an essential dense subgroup of $K$, and is minimal by the classical criterion recalled in [Part 2, Theorem 3.1](https://arxiv.org/pdf/1006.5285v1).

Here this criterion can also be seen directly. The identity map from $G$ to a coarser Hausdorff group topology extends to the Raikov completions. Its image is compact, contains the dense image of $G$, and therefore is the entire new completion. The kernel is a closed subgroup of $K$ disjoint from $G$ except at zero, so essentiality makes it trivial. The resulting continuous bijection between compact Hausdorff groups is a homeomorphism. Restricting to $G$ shows that the two topologies coincide.

## The neighborhoods

Set $U=G$. It is a GTG zero neighborhood and $U_\infty=G$, so it witnesses almost minimality: $G$ is minimal and the trivial group is UFSS.

Let $P=[-1/4,1/4]+\mathbb Z\subseteq\mathbb T$ and let $V$ be its preimage in $G$ under the circle projection. It is closed, symmetric, contains a zero neighborhood and is proper because the circle projection contains $\mathbb Q/\mathbb Z$. For each $n\ge1$,
$$(1/n)P=[-1/(4n),1/(4n)]+\mathbb Z.$$
To verify the nontrivial inclusion, let $|t|\le1/4$ represent an element of $(1/n)P$. If $n|t|>1/4$, the first $j\le n$ with $j|t|>1/4$ satisfies $1/4<j|t|\le1/2$, contrary to $jt+\mathbb Z\in P$. As $(1/2)P+(1/2)P\subseteq P$, its preimage $V$ is GTG. By (1), $V_\infty=M$.

The quotient $G/M$ identifies topologically with the subgroup
$$H=(0\times\mathbb Q/\mathbb Z)+\langle(\bar e_i,\alpha_i+\mathbb Z):i\ge1\rangle\subseteq (L/M)\times\mathbb T,$$
where $\bar e_i$ is the $i$th binary unit vector and $L/M=(\mathbb Z/2\mathbb Z)^{\mathbb N}$. The topology is the inherited topology: the quotient map $q:K\to K/M$ is open, and $G$ contains $M$ and is therefore saturated. For each open $O\subseteq K$ we have $q(G\cap O)=q(G)\cap q(O)$, open in $q(G)$.

To prove $H$ is not UFSS, take any symmetric zero neighborhood $W$ in $H$. There is a finite set $S\subseteq\mathbb N$ and a number $0<\varepsilon<1/4$ such that $W$ contains all elements of $H$ vanishing on the coordinates in $S$ and having circle distance from zero less than $\varepsilon$. Fix $i\notin S$. For every $n\ge1$, choose $r_n\in\mathbb Q/\mathbb Z$ such that $\alpha_i+r_n$ has circle distance from zero less than $\varepsilon/n$. Then
$$h_n=(\bar e_i,\alpha_i+r_n)\in H.$$
For every $1\le k\le n$, $kh_n$ vanishes on $S$ and has circle distance less than $\varepsilon$, hence $h_n\in(1/n)W$. But $h_n$ does not lie in the open zero neighborhood $\{h\in H:h_i=0\}$. Thus no $(1/n)W$ is contained in that neighborhood, and $W$ cannot be a UFSS witness.

The group $G$ is still $V$-locally minimal, since it is minimal, but $G/V_\infty$ is not UFSS. Therefore $V$ fails to witness almost minimality.

## Proper witnessing neighborhoods with nontrivial quotient

If both neighborhoods are required to be proper, replace $G$ by $G^*=G\times C_2$, where $C_2$ is the discrete cyclic group of order two. It is still minimal: it is dense in $K\times C_2$, contains every prime-order element there, and every nonzero closed subgroup either meets $L\times\{0\}\times\{0\}$ nontrivially, yielding order-two torsion, or projects injectively onto a nonzero compact subgroup of $\mathbb T\times C_2$. The latter either meets $\mathbb T\times\{0\}$ nontrivially or has order two, so again contains prime-order torsion.

Take $U^*=G\times\{0\}$ and $V^*=V\times\{0\}$. Both are closed symmetric GTG zero neighborhoods, $V^*\subsetneq U^*\subsetneq G^*$, and $G^*/U^*_\infty\cong C_2$ is UFSS. But $G^*/V^*_\infty\cong H\times C_2$ is not UFSS: every subgroup of a UFSS group would be UFSS by restricting a distinguished zero neighborhood to it. This gives the claimed counterexample with a proper first neighborhood and nontrivial quotient.

The original article's Example 6.17 already uses a closely related construction with finite square-order factors, a circle pullback and a non-UFSS quotient. Its group, however, is not almost minimal. Here the group is minimal, which gives the first witnessing neighborhood required by Question 7.1. The distinction between almost minimality of the group and the property of a specified neighborhood is also discussed in [Dikranjan and Megrelishvili (2013), §7.4](https://u.cs.biu.ac.il/~megereli/DMsurveyFinal.pdf#page=41). No assertion about Questions 7.2–7.6 is made.

## AI Usage

The research and preparation of this note were led by OpenAI Dot.

## AI Reviewers

An independent OpenAI Dot agent checked the construction, minimality, quotient topology, UFSS obstruction and the distinction from the earlier example.
