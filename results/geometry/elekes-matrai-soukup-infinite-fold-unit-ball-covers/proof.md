# Indecomposable infinite-fold covers by unit balls (2009)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

For every $n\ge4$, we construct a countable family of distinct closed unit balls covering every point of $\mathbb R^n$ infinitely often that admits no partition into two covers. The construction realizes a rooted-tree obstruction by balls tangent to one line and meeting a second, skew line in prescribed intervals. Countably many additional balls cover the complement of the witness set without changing its incidences. This gives a negative answer to Problem 8.6(2) of Elekes, Mátrai and Soukup.

## The question

An $\omega$-fold cover is a family of sets covering every point infinitely often. A decomposition into two covers means a partition of the family into two subfamilies that are each ordinary covers, not necessarily infinitely many fold.

In Problem 8.6(2) of [Elekes, Mátrai and Soukup (2009), pp. 36–37](https://arxiv.org/pdf/0911.2774v1#page=37), the authors ask:

> Is it true that every $\omega$-fold cover of $\mathbb R^n$ by translates of the unit ball can be decomposed into two disjoint subcovers?

The same question occurs in their [draft dated 27 December 2007](https://www.renyi.hu/~emarci/fold.pdf#page=24) and in [the journal version (2011), p. 126](https://www.impan.pl/shop/publication/transaction/download/product/88508#page=32). The journal article specifies on p. 96 that its investigations are not concerned with open covers. We use closed Euclidean balls. A counterexample in dimension four suffices to refute the universal assertion, and our construction works in every higher dimension.

**Theorem.** For every $n\ge4$ there is a countable family of distinct closed unit balls forming an $\omega$-fold cover of $\mathbb R^n$ that cannot be partitioned into two covers.

## A two-line realization

Work in the first four coordinates of $\mathbb R^n$, setting remaining coordinates to zero. Write $e_4$ for the fourth unit vector and put

$$
p_t=(0,0,t,0),\qquad q_x=(x,1,0,0),\qquad
L_0=\{p_t:t\in\mathbb R\},\quad L_1=\{q_x:x\in\mathbb R\}.
$$

The two lines are at distance one and lie in the hyperplane $H=\{x_4=0\}$.

**Lemma.** For $|t|,|u|,r\le1/8$ with $r>0$, there is a closed unit ball whose intersection with $L_0$ is $\{p_t\}$ and whose intersection with $L_1$ is $\{q_x:|x-u|\le r\}$.

*Proof.* Set

$$
v=\frac{1+r^2-u^2+t^2}{2},\qquad h=\sqrt{1-u^2-v^2},\qquad c=(u,v,t,h).
$$

Since $63/128\le v\le33/64$, the square root is real and positive. The squared distances satisfy

$$
\|c-p_s\|^2=1+(t-s)^2,\qquad
\|c-q_x\|^2=1-r^2+(x-u)^2.
$$

Taking the closed unit ball about $c$ gives the claimed traces. $\square$

## The witness set

Let $T=\{0,1,\ldots\}^{<\omega}$ be the rooted tree of finite sequences. Its root is the empty sequence, and the children of $s$ are the sequences $si$, $i\ge0$. Choose a bijection $j:T\to\{1,2,\ldots\}$ and put $P_s=p_{1/(100(j(s)+1))}$.

Associate to the root $I_\varnothing=[-1/16,1/16]$. For each interval $I_s=[a_s,a_s+\ell_s]$, recursively define

$$
I_{si}=\left[a_s+2^{-i-2}\ell_s,\
a_s+3\cdot2^{-i-3}\ell_s\right]\quad(i\ge0).
$$

The closed child intervals are pairwise disjoint, separated by positive gaps, strictly inside the parent, and have lengths at most $\ell_s/8$. They accumulate only at $a_s$.

For every nonroot node $si$, the lemma provides a closed unit ball $B_{si}$ with lower trace $\{P_s\}$ and upper trace $\{q_x:x\in I_{si}\}$. The parameter bounds hold because $I_{si}\subset I_\varnothing$. Distinct nodes give distinct balls: their lower trace points differ if their parents differ, and their upper intervals differ otherwise.

For every infinite branch $b\in\{0,1,\ldots\}^{\mathbb N}$, let $x_b$ be the unique point of $\bigcap_{k\ge1}I_{b|k}$. Existence and uniqueness follow from nested compactness and geometric decay of lengths. Define

$$
A_0=\{P_s:s\in T\},\qquad
A_1=\{q_{x_b}:b\in\{0,1,\ldots\}^{\mathbb N}\},\qquad
A=A_0\cup A_1.
$$

Each $P_s$ lies in exactly the balls $B_{si}$, $i\ge0$. Each $q_{x_b}$ lies in exactly the balls $B_{b|k}$, $k\ge1$, by the disjointness of sibling intervals. Thus every point of $A$ lies in infinitely many of the balls.

The family cannot be partitioned into two covers of $A$. Indeed, color its balls red or blue. If every $P_s$ is covered by both colors, every node has a child whose ball is red. Starting at the root and recursively choosing such a child produces an infinite branch $b$ for which all balls containing $q_{x_b}$ are red. The blue family therefore does not cover $A$.

## Extending to the whole space

We first observe that $\overline A\setminus A$ is countable. The lower points have only the additional limit point $p_0$. On the upper line, the union of the children of any $I_s$, together with $a_s$, is closed, since the children accumulate only at $a_s$. Any upper limit of branch points must therefore be the root's left endpoint or belong to one of the child intervals. In the latter case the positive distance of that interval from all other children and the endpoint implies that it is a limit of branch points through that child. Iterating either produces an endpoint $a_s$ or an infinite branch $b$ whose nested intervals force the limit to equal $x_b$. Thus the additional upper limits are among the countably many $q_{a_s}$. The positive distance between the two lines separates their closures.

We now add only closed unit balls that avoid $A$.

**Points outside $\overline A$.** Let $x\notin\overline A$, put $D=\operatorname{dist}(x,A)>0$, and choose $\delta\in(0,1)$ with $D^2+(1-\delta)^2>1$. Set

$$
c=x+\sigma(1-\delta)e_4,
$$

where $\sigma\in\{-1,1\}$ is chosen with $\sigma x_4\ge0$. Because $A\subset H$, every $a\in A$ satisfies

$$
\begin{aligned}
\|c-a\|^2
&=\|x-a\|^2+(1-\delta)^2+2\sigma(1-\delta)x_4\\
&\ge D^2+(1-\delta)^2>1.
\end{aligned}
$$

Also $\|c-x\|=1-\delta<1$. The strict margins give neighborhoods $U$ of $x$ and $V$ of $c$ such that every unit ball centered in $V$ avoids $A$ and contains $U$ in its interior.

Fix a countable basis of open balls in $\mathbb R^n$. For each basis member $U$ for which a nonempty open set $V$ of such centers exists, choose countably many distinct centers in $V$. All choices may be made distinct, by enumerating the countably many required choices and avoiding earlier centers. Every $x\notin\overline A$ belongs to one of these basis members, hence to infinitely many added balls.

**Points of $\overline A\setminus A$.** There are only countably many such points, all lying on $L_0$ or $L_1$. For each one, say $x$, take a unit vector $z$ perpendicular to the direction of its line. The closed unit ball about $x+z$ meets that line only at $x$. At $z=e_4$, the distance of its center to the other line is at least $\sqrt2$; this distance remains greater than one for all $z$ in a sufficiently small relative neighborhood of $e_4$ in the unit sphere perpendicular to the line direction. Hence all these choices produce balls avoiding $A$ and containing $x$. This sphere has dimension $n-2\ge2$, so there are uncountably many available centers for each $x$. We may choose infinitely many distinct centers for every extra limit point, avoiding all previously chosen centers, by countability.

All added balls avoid $A$, whereas each tree ball meets $A$, so these families are disjoint. Their union is a countable family of distinct closed unit balls, covering all points of $\mathbb R^n$ infinitely often. Any partition into two covers of $\mathbb R^n$ would restrict to a partition of the tree balls into two covers of $A$, which was shown impossible. This proves the theorem. $\square$

## Related Work

The combinatorial obstruction is classical in this literature. [Pach, Tardos and Tóth (2009), p. 455](https://doi.org/10.4153/CMB-2009-048-x) use finite rooted-tree noncolorability. For infinite multiplicity, [Elekes, Mátrai and Soukup (2011), Theorem 7.2 and Lemma 7.3](https://doi.org/10.4064/fm212-2-1) use the sibling and branch incidences to construct an indecomposable cover by closed rectangles. [Vizer (2013), Claim 4.1.3 and Lemma 4.2.1, pp. 62–63](https://www.etd.ceu.edu/2013/vizer_mate.pdf#page=69), building on that method, realizes the incidences on two lines by slightly rotated closed unit squares and uses a global extension. The tree and extension strategy here follow these antecedents. The new ingredient is the fixed-radius spherical realization on two skew lines and its extension by distinct unit balls in the whole space.

[Pach and Pálvölgyi (2016), Theorem 8, arXiv pp. 18–19](https://arxiv.org/pdf/1310.6900v4#page=18) construct an $\omega$-fold covering of $\mathbb R^4$ by translates of a set $C=C'\times[0,\infty)$ that has no two disjoint subcovers. That unbounded translating set, with $C'$ neither open nor closed, is not a closed unit ball. Their finite-fold disk results, and the finite-multiplicity covering literature surveyed in [Pach, Pálvölgyi and Tóth (2014)](https://doi.org/10.1007/978-3-642-41498-5_9), do not give an infinite-multiplicity closed-ball counterexample. In the other direction, [Kovács and Tóth (2015)](https://doi.org/10.37236/4227) prove a positive infinite-fold decomposition theorem for translates of closed centrally symmetric convex polygons in the plane.

We answer only the universal closed-unit-ball assertion of Problem 8.6(2). We do not settle the planar or three-dimensional closed-ball cases, determine a minimal dimension, or answer the neighboring problems about cubes and arbitrary planar compact convex sets.

## AI Usage

OpenAI Dot developed the two-line realization and the resulting counterexample proof.

## AI Reviewers

A separate OpenAI Dot agent independently checked the exact original question, the complete geometric and combinatorial proof, and related literature.
