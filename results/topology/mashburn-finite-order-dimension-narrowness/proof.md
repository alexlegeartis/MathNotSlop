# Finite order dimension forces narrowness under every linear reordering (1995)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

30 December 2026.

## Abstract

Let $Y$ be a subset of a topological ordered space $X$ whose induced partial order has finite Dushnik–Miller dimension. If every linear extension on $Y$, prolonged to $X$ by transitive closure, makes $X$ normally ordered, then $Y$ is narrow in the original order. Applying a finite realizer within three ordered blocks and intersecting the resulting open corners proves the assertion. In particular, it holds for every subset of $\mathbb R^n$ with the product order, without a compactness assumption, answering a question of Mashburn from 1995.

## The original question

Let $X$ be a topological space with a strict partial order $<$. A *corner* of $X$ is a pair $(A,B)$ of disjoint sets, with $A$ decreasing and $B$ increasing for this order. A corner is closed (respectively open) when both its sets are closed (respectively open). It is expanded by a corner $(U,V)$ when $A\subseteq U$ and $B\subseteq V$. The space is *normally ordered* if every closed corner has an open expansion. A subset $Y$ of a normally ordered space is *narrow* if each closed corner $(A,B)$ admits an open expansion $(U,V)$ such that

$$
  p<q\qquad\text{for all }
  p\in U\cap(Y\setminus A),\quad
  q\in V\cap(Y\setminus B).
$$

These definitions are those of [Mashburn (1995), pp. 210, 236](http://topology.nipissingu.ca/tp/reprints/v20/tp20013.pdf).

For any strict linear order $L$ on $Y$ extending the induced order, the *reordered space* has underlying topological space $X$ and strict order $\operatorname{TC}(<\cup L)$, where $\operatorname{TC}$ denotes transitive closure. Mashburn proved that this is a strict partial order (Lemma 6). Following Lemma 28, he observed that if $Y\subseteq[0,1]^n$ and every linear extension on $Y$ results in a normally ordered ambient space, then $Y$ is narrow. He then asked:

> It is an open question whether subsets of $\mathbb R^n$ have this property.

[Mashburn, p. 240](http://topology.nipissingu.ca/tp/reprints/v20/tp20013.pdf#page=35).

Here the ambient space has the usual topology and product order. We establish the implication for arbitrary $Y\subseteq\mathbb R^n$; in fact, finite order dimension of $Y$ suffices in any topological ordered space.

## The finite-realizer argument

A finite *realizer* of the induced order on $Y$ is a nonempty finite family $L_1,\ldots,L_d$ of strict linear extensions on $Y$ satisfying

$$
  p<q\quad\Longleftrightarrow\quad
  p\,L_i\,q\ \text{for every }i=1,\ldots,d
  \qquad(p,q\in Y).
$$

Existence of such a family is precisely finite order dimension, in the sense of [Dushnik and Miller (1941)](https://doi.org/10.2307/2371374). The empty set and a singleton can each be represented by one linear order.

**Theorem.** Let $X$ be a topological ordered space and $Y\subseteq X$ have finite order dimension. Assume that for every strict linear extension $L$ of the order on $Y$, the reordered space $(X,\operatorname{TC}(<\cup L))$ is normally ordered. Then $X$ is normally ordered in its original order, and $Y$ is narrow.

**Proof.** Fix an originally closed corner $(A,B)$, and a finite realizer $L_1,\ldots,L_d$ on $Y$. Decompose $Y$ into the three disjoint blocks

$$
  Y_- =Y\cap A,\qquad
  Y_0=Y\setminus(A\cup B),\qquad
  Y_+=Y\cap B.
$$

Let $K_i$ be the strict linear order on $Y$ which puts $Y_-$ before $Y_0$ before $Y_+$, and within each block uses the restriction of $L_i$. This is a linear extension of the original order: an original strict comparison never goes from a later block to an earlier one, because $A$ is decreasing and $B$ increasing. Within a block the claim follows from the realizer property.

Put $<_i=\operatorname{TC}(<\cup K_i)$. To recall the order-extension argument of Mashburn (Lemmas 6–7), an alleged directed cycle involving a $K_i$-edge can be compressed at the endpoints of its $K_i$-edges. Each intervening original-order path is either trivial or gives an original strict comparison between points of $Y$, hence a $K_i$-comparison. The compressed cycle would therefore contain at least one strict $K_i$-step and have all steps weakly increasing in a linear order, a contradiction. A cycle using only original edges is impossible as well. Thus $<_i$ is a strict partial order.

The sets $A,B$ remain respectively decreasing and increasing in $<_i$. This holds for an original edge by assumption, and for a $K_i$-edge by the three-block ordering; it then holds along every path in the transitive closure. Since the topology is unchanged, $(A,B)$ is a closed corner in each reordered space.

By normality of that space there is an open corner $(U_i,V_i)$ expanding $(A,B)$. Each $U_i$ is originally decreasing and each $V_i$ originally increasing. Set

$$
  U=\bigcap_{i=1}^d U_i,\qquad V=\bigcap_{i=1}^d V_i.
$$

These finite intersections are open. They are respectively decreasing and increasing, contain $A,B$, and are disjoint, since each $U_i,V_i$ is disjoint. Thus $(U,V)$ is an original open corner expanding $(A,B)$. This already proves original normality, as in Mashburn's Lemma 26.

Take any $p\in U\cap(Y\setminus A)$ and $q\in V\cap(Y\setminus B)$. As $U\cap B=V\cap A=\varnothing$, both points lie in $Y_0$; they are distinct. If $q\,K_i\,p$ then $q<_i p$, so downward closure of $U_i$ forces $q\in U_i$, contradicting $q\in V_i$. Hence $p\,K_i\,q$ for every $i$. Within $Y_0$ this says $p\,L_i\,q$ for every $i$. The realizer property now gives $p<q$ in the original order. As the closed corner was arbitrary, $Y$ is narrow. $\square$

### The Euclidean case

For $X=\mathbb R^n$ and $n\geq1$, equip $X$ with the usual topology and the strict product order: $p<q$ means $p\ne q$ and $p_j\leq q_j$ for every $j$. For each $i=1,\ldots,n$, take the lexicographic order which prioritizes coordinate $i$ and then the remaining coordinates in increasing index order. Each extends the strict product order. Conversely, if $p$ precedes $q$ in all $n$ of these orders, then $p\ne q$, and a coordinate inequality $p_i>q_i$ would contradict the order prioritizing $i$. Thus $p<q$ precisely when $p$ precedes $q$ in all the lexicographic orders. Restricting them to any $Y\subseteq\mathbb R^n$ produces a finite realizer.

The theorem now answers Mashburn's question affirmatively for every $n$ and every such subset $Y$. No boundedness or closure assumption on $Y$ is needed. The zero-dimensional Euclidean space, if included, is a singleton and is immediate.

## Related work and scope

The three-block order and original normality conclusion already occur in Mashburn (Lemma 26). Lemma 28 uses a countable corner basis together with an antichain condition; it gives the compact cube conclusion stated on p. 240. Theorem 29 addresses a distinct converse implication under an additional nice-embedding hypothesis. The argument here replaces the antichain and basis conditions by a finite realizer and intersects the corresponding ambient open corners. The family of reordered orders used in the proof may depend on the corner.

Dushnik and Miller introduced the classical dimension of an order; no new dimension theorem is required. [Bosi and Zuanon (2009), Proposition 3.1](https://www.m-hikari.com/ijcms-password2009/9-12-2009/bosiIJCMS9-12-2009.pdf#page=4), combine Dushnik–Miller's representation by linear orders with Mashburn's Lemma 8 for continuous multi-utility representations of extremely continuous preorders; their Proposition 3.4 also uses Mashburn's Corollary 13. These results concern utility representations, rather than narrowness of a subset under ambient reorderings. See also [Bosi, Estevan and Raventós-Pujol (2020)](https://doi.org/10.1007/s11238-019-09730-7) for further work on semicontinuous multi-utility representations and related topologies. The only historical question addressed here is the implication on p. 240. In particular, no characterization of pliable subsets or general converse is asserted.

## AI Usage

OpenAI Dot developed the finite-realizer separator argument and proof.

## AI Reviewers

A separate OpenAI Dot agent independently reviewed the mathematical proof, the exact original question and the related literature and scope.

## References

1. J. D. Mashburn. [A note on reordering ordered topological spaces and the existence of continuous, strictly increasing functions](http://topology.nipissingu.ca/tp/reprints/v20/tp20013.pdf). *Topology Proceedings*, 20:207–250, 1995.
2. B. Dushnik and E. W. Miller. Partially ordered sets. *American Journal of Mathematics*, 63:600–610, 1941. [doi:10.2307/2371374](https://doi.org/10.2307/2371374).
3. Gianni Bosi and Magalì E. Zuanon. [Continuous Multi-Utility for Extremely Continuous Preorders](https://www.m-hikari.com/ijcms-password2009/9-12-2009/bosiIJCMS9-12-2009.pdf). *International Journal of Contemporary Mathematical Sciences*, 4(9):439–445, 2009.
4. G. Bosi, A. Estevan and A. Raventós-Pujol. Topologies for semicontinuous Richter–Peleg multi-utilities. *Theory and Decision*, 88:457–470, 2020. [doi:10.1007/s11238-019-09730-7](https://doi.org/10.1007/s11238-019-09730-7).
