# A Homological Criterion for Splitting Free Abelian Topological Groups (2019)

Alexey Kravatskiy

Research led by OpenAI Dot.

## Original question

Alexander Dranishnikov, [Splitting of Collapsing Maps for Free Abelian Topological Groups](http://topology.nipissingu.ca/tp/reprints/v54/tp54013.pdf#page=4), *Topology Proceedings* 54 (2019), 199–203, p. 201, asks when the short exact sequence of Graev free abelian topological groups associated with collapsing a connected subcomplex of a finite CW complex splits.

> When does the short exact sequence of free topological abelian groups … split?

The display is omitted from the quotation; its quotient is printed $X/A$, evidently $X/Y$ as in the surrounding text. His Theorem 2.2 gives a sufficient cohomological vanishing condition. The question is about the specified exact sequence in the category of topological groups, not an abstract isomorphism or a homotopy equivalence. The same source p. 199 states the pointed universal property.

## Theorem

Let $Y\subset X$ be a nonempty connected subcomplex of a finite CW complex with basepoint in $Y$. Write $i:Y\to X$ for inclusion, $q:X\to X/Y$ for collapse and $A(Z)$ for the pointed free abelian topological group, with generator map $j_Z:Z\to A(Z)$. The following are equivalent:

1. The sequence $0\to A(Y)\xrightarrow{A(i)}A(X)\xrightarrow{A(q)}A(X/Y)\to0$ splits topologically.
2. There is a continuous group homomorphism $R:A(X)\to A(Y)$ with $RA(i)=\mathrm{id}$.
3. For every $k>0$, the map $i_*:H_k(Y;\mathbb Z)\to H_k(X;\mathbb Z)$ has a group homomorphic left inverse.
4. For every $1\le k\le\dim Y$, the restriction $H^k(X;H_k(Y;\mathbb Z))\to H^k(Y;H_k(Y;\mathbb Z))$ is surjective.

No condition of simple connectivity or torsion-freeness is imposed.

## Proof

**(1) and (2).** The earlier [collapsing-map theorem of Dranishnikov (2012)](https://doi.org/10.1016/j.topol.2011.03.019) identifies $A(Y)$ topologically with the kernel of $A(q)$. Given a continuous homomorphic section $S$ of $A(q)$, the formula $A(i)R(a)=a-S(A(q)a)$ defines a continuous group homomorphic left inverse, as in the original 2019 argument.

Conversely, suppose $RA(i)=\mathrm{id}$. The map $x\mapsto j_X(x)-A(i)R(j_X(x))$ vanishes on $Y$. By quotient topology it factors through a continuous pointed map $X/Y\to A(X)$. Extend it by the universal property to $S:A(X/Y)\to A(X)$. Checking on the generators gives


$$
A(q)S=\mathrm{id},\quad RS=0,\quad A(i)R+SA(q)=\mathrm{id}.
$$


Thus the section and the mutually inverse continuous group homomorphisms $a\mapsto(A(q)a,R(a))$, $(b,c)\mapsto S(b)+A(i)c$ split the actual sequence.

**(2) implies (3).** Apply positive homotopy groups to $RA(i)=\mathrm{id}$. The natural Dold–Thom identification $\pi_k(A(Z))\cong H_k(Z;\mathbb Z)$, $k>0$, identifies the map $\pi_k(A(i))$ with the integral homology inclusion $i_*$, so the identity supplies a left inverse.

**(3) implies (4).** The universal coefficient exact sequence for cohomology with any abelian coefficient group $G$,


$$
0\to\operatorname{Ext}^1_{\mathbb Z}(H_{k-1}(Z;\mathbb Z),G)
 \to H^k(Z;G)\to\operatorname{Hom}_{\mathbb Z}(H_k(Z;\mathbb Z),G)\to0,
$$


is natural in $Z$. Place the sequences for $X$ and $Y$ in a commuting diagram. Since the homology inclusions split, both outer vertical restriction maps are surjective by functoriality. The degree-zero inclusion also splits, since $Y$ lies in one connected component. Lift the image of a prescribed cohomology class first in the right term and then correct the difference by lifting it in the left term. Thus restriction in the middle is surjective for all $G$. Taking $G=H_k(Y;\mathbb Z)$ gives (4).

**(4) implies (2).** Write $d=\dim Y$, $G_k=H_k(Y;\mathbb Z)$. By the [Dold–Thom theorem and Moore's product theorem](https://doi.org/10.2307/1970005), there is a homotopy equivalence


$$
h:A(Y)\to P=\prod_{k=1}^d K(G_k,k)
$$


with a homotopy inverse $g:P\to A(Y)$. This product is finite; $A(Y)$ is path connected. Here $K(G,k)$ is an Eilenberg–Mac Lane space representing ordinary cohomology with coefficients $G$ in degree $k$. The free group formulation of this result is explicit in [Blagojević–Grujić–Živaljević, arXiv:math/0408417v1](https://arxiv.org/abs/math/0408417v1), Theorems 2.6–2.7.

For the projection $p_k:P\to K(G_k,k)$, let $c_k\in H^k(Y;G_k)$ be the class represented by $p_khj_Y$. Condition (4) lifts it to $X$, hence gives $f_k:X\to K(G_k,k)$ whose restriction to $Y$ is homotopic to $p_khj_Y$. Take the finite product $f=(f_1,\ldots,f_d)$. Then $f|_Y\simeq hj_Y$, and $(gf)|_Y\simeq ghj_Y\simeq j_Y$. By the homotopy extension property of the CW pair, homotope $gf$ to $r:X\to A(Y)$ with $r|_Y=j_Y$ exactly. This is now a pointed map, so its unique continuous group homomorphic extension $R:A(X)\to A(Y)$ satisfies $RA(i)=\mathrm{id}$, as is seen on the generators. This proves (2). Trivial factors and the zero-dimensional case cause no exception. If $X$ has other components, the component containing $Y$ is a retract by sending the others to the basepoint, so both conditions (2) and (3) reduce to that component.

## Computation

Use integral cellular boundary matrices and the inclusion to compute presentations $H_k(Y)=\mathbb Z^a/\operatorname{im}B$, $H_k(X)=\mathbb Z^b/\operatorname{im}C$, with a matrix $M$ representing $i_*$. A left inverse exists exactly if integer matrices $N,T,U$ solve


$$
NC=BT,\qquad NM-I_a=BU.
$$


The first equation makes $N$ descend to the quotient and the second makes its composite with $M$ the identity there. Linear Diophantine equations can be decided by Smith normal form. It is enough to test the finitely many degrees $1\le k\le\dim Y$.

## Examples

Take the mapping cylinder of a degree $m\ge2$ map of the circle with $Y$ its domain end. The inclusion $H_1(Y)\to H_1(X)$ is multiplication by $m$ on $\mathbb Z$, injective but not split injective. The sequence cannot split.

On the other hand, $X=\mathbb{CP}^2\vee S^3$ and $Y=\mathbb{CP}^1\subset\mathbb{CP}^2$ give split integral homology inclusions. The sequence splits even though $X/Y=S^4\vee S^3$ and $H^3(X/Y;H_2(Y;\mathbb Z))=\mathbb Z$, so the original sufficient condition fails. There is no ordinary retraction of $X$ onto $Y$: on restricting to $\mathbb{CP}^2$, the degree-two generator with square zero on $\mathbb{CP}^1$ would pull back to a generator with nonzero square on $\mathbb{CP}^2$.

## Related work

The universal property, Dold–Thom's product theorem (including Moore's vanishing of the $k$-invariants, Theorem 7.1) and the homotopy extension property are classical. Dold–Thom Theorem 7.2 also realizes arbitrary families of positive-degree homotopy homomorphisms from infinite symmetric products; it provides an alternate route to the homotopy-level retraction, but does not state the strict topological splitting criterion. The continuous group constructions in the original paper, [Okunev 1990](https://doi.org/10.1016/0166-8641(90)90006-N), [Pyrch 2010](https://doi.org/10.30970/ms.33.1.29-38) (Corollary 2 and Lemma 3), and [Pyrch 2024](https://doi.org/10.15407/apmm2024.22.13-30) (Definition 2 and Proposition 1) supply the generalized retraction framework. The contribution here is the exact homological criterion for the requested sequence, including torsion, and the finite decision test. The original source and classical and generalized retraction results cited above were checked; access to some older publisher full texts remains limited. The [2025 Dranishnikov article](https://doi.org/10.1016/j.topol.2024.109097) treats the generalized Milnor conjecture on cohomology of classifying spaces. No absolute novelty claim.

## AI Usage and Reviewers

OpenAI Dot developed and wrote the criterion and its proof. A separate OpenAI Dot researcher independently audited the exact source, the topology of the strict splitting, homology and cohomology steps, and the relevant prior work. No formal proof-assistant verification is claimed.

## AI Reviewers

The note was independently reviewed.
