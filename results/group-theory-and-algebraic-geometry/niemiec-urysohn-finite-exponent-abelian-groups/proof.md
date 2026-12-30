# Finite-Exponent Abelian Group Structures on Urysohn Spaces (2011)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

A nontrivial Abelian group of finite exponent with an invariant metric and the finite metric extension property has exponent two. The argument applies to bounded and unbounded Urysohn spaces and also to their rational counterparts. It constructs a sequence of small metric extensions whose sum contradicts the finite-exponent identity whenever an element has nonzero double. Combined with the known uniqueness of the Boolean Urysohn group, this proves Niemiec's conjecture and supplies the missing bounded-exponent case of the classification of countable Abelian groups admitting rational Urysohn metrics.

## Original question

A valued Abelian group is an additive Abelian group $G$ equipped with a function $p:G\to[0,\infty)$ satisfying $p(x)=0$ exactly when $x=0$, $p(-x)=p(x)$, and $p(x+y)\leq p(x)+p(y)$. Its invariant metric is $d(x,y)=p(x-y)$. The group has finite exponent if there exists a positive integer $N$ such that $Nx=0$ for all $x\in G$; the least such $N$ is its exponent.

For $r\in(0,\infty]$, the Urysohn space of diameter $r$ is the separable complete metric space universal for separable metric spaces of diameter at most $r$ and homogeneous for finite partial isometries. In particular, if $S$ is a finite subset, any function $f:S\to[0,r]$ satisfying
$$
 |f(u)-f(v)|\leq d(u,v)\leq f(u)+f(v)\qquad(u,v\in S)
 \tag{1}
$$
is realized as the distances from some point of the space. This follows by embedding the one-point extension given by $f$ and using finite homogeneity to fix $S$; if $f(u)=0$ for some $u\in S$, the inequalities already give $f(v)=d(u,v)$. A function satisfying (1) is called a Katětov function. The rational Urysohn space has the corresponding property for rational distances and rational-valued functions.

[Niemiec (2011/2013)](https://arxiv.org/abs/1103.1623v2) states the following conjecture in Section 10 of the March 2011 preprint.

> For $r\in\{1,\infty\}$, $G_r(2)$ is a unique (up to isometric group isomorphism) valued Abelian group of finite exponent and of diameter $r$ which is Urysohn as a metric space.

Source: [Niemiec, arXiv:1103.1623v2 (2011), Section 10, p. 60](https://arxiv.org/pdf/1103.1623v2#page=60); [Adv. Math. 235 (2013), 398–449](https://doi.org/10.1016/j.aim.2012.12.005).

Here $G_r(2)$ is the canonical Urysohn group of exponent two. Existence and uniqueness in that exponent were established in [Niemiec's 2009 paper](https://doi.org/10.4064/fm204-1-1), Theorems 4–5 and Corollary 9. In the 2011 preprint, Proposition 2.18 excludes exponent three for an arbitrary Abelian group; the discussion immediately following it (p. 17) explicitly leaves open whether the method based on condition (2-9) can be extended to larger exponents. The conjecture concerns arbitrary invariant metrics, not only the particular universal-valued groups $G_r(N)$. Doucha later reposes it in Question 3.1 of [Doucha (2015)](https://doi.org/10.4064/fm228-3-3), p. 261, and states its rational counterpart in Remark 2.5 of [Doucha (2016/2019)](https://arxiv.org/abs/1605.06323v3).

## Finite-exponent obstruction

**Theorem.**

Let $(G,+,p)$ be a nontrivial valued Abelian group of finite exponent, of diameter $r\in(0,\infty]$. Suppose that every Katětov function on a finite subset of $G$, with values in $[0,r]$ (or finite nonnegative values if $r=\infty$), is realized by a point of $G$. Then $2x=0$ for every $x\in G$. The same conclusion holds for rational-valued metrics with the finite extension property restricted to rational-valued functions.

**Proof.**

Fix an integer $N\geq2$ annihilating $G$. Suppose that $2h\neq0$ for some $h\in G$. We first choose $a$ with $2a\neq0$ and $0<p(a)<r$. In the unbounded case take $a=h$. In the bounded case, write $L=p(h)$ and use the extension property to embed the equally spaced points of the interval $[0,L]$ with endpoints fixed at $0,h$. For an integer $m\geq2$, the $m$ successive differences have value $L/m$ and sum to $h$. At least one of them has nonzero double, since otherwise $2h=0$. Take it for $a$. All distances in this subdivision are at most $r$.

Put $A=p(a)$ and $D=p(2a)>0$. Choose $\epsilon>0$ such that
$$
 \epsilon<A/2,\qquad (2N-3)\epsilon<D,\qquad
 A+(N-1)\epsilon<r .
 \tag{2}
$$
The last condition is automatic when $r=\infty$. In the rational case choose $\epsilon$ rational.

Starting at $x_0=a$, we construct $\delta_i,x_i\in G$ for $1\leq i\leq N-1$ satisfying
$$
 p(\delta_i)=\epsilon,\quad p(a+\delta_i)=A,\quad
 x_i=x_{i-1}-\delta_i,\quad p(x_i)=A+i\epsilon .
 \tag{3}
$$
Suppose this has been done through step $i-1$. Prescribe the distances from $\delta_i$ to the three anchors $0,-a,x_{i-1}$ by
$$
 f(0)=\epsilon,\qquad f(-a)=A,\qquad
 f(x_{i-1})=A+i\epsilon .
$$
The anchors are distinct: $p(x_{i-1})>0$, $A>0$, and
$$
 p(x_{i-1}+a)=p\left(2a-\sum_{j<i}\delta_j\right)
 \geq D-(i-1)\epsilon>0 .
$$
The prescribed distances to $0,-a$ satisfy the triangle inequalities because $p(a)=A$. For $0,x_{i-1}$ their difference is precisely $p(x_{i-1})=A+(i-1)\epsilon$. For $-a,x_{i-1}$, the required inequalities follow from
$$
 \begin{aligned}
 i\epsilon
 &< D-(i-1)\epsilon\\
 &\leq p(x_{i-1}+a)\\
 &\leq 2A+(i-1)\epsilon
 \leq 2A+i\epsilon .
 \end{aligned}
$$
Indeed, the first inequality follows from (2) and $i\leq N-1$, while the endpoints $i\epsilon$ and $2A+i\epsilon$ are the difference and the sum of the two assigned distances. All assigned values are within the diameter by (2). Thus $f$ is a Katětov function, and its realization gives $\delta_i$. With $x_i=x_{i-1}-\delta_i$, all four identities in (3) follow.

Define $b_i=a+\delta_i$ for $1\leq i\leq N-1$. By construction,
$$
 p(b_i)=A,\qquad
 p(b_i-b_j)=p(\delta_i-\delta_j)\leq2\epsilon .
$$
Consequently the finite subset $\{0,b_1,\ldots,b_{N-1}\}$ admits the Katětov function
$$
 g(0)=A-\epsilon,\qquad g(b_i)=\epsilon .
$$
Repeated anchors, if any, have identical assignments. None of the $b_i$ equals $0$. Between $0$ and $b_i$, the sum of the assigned distances is $A$ and their difference is at most $A$; between two $b_i$ it suffices that their distance is at most $2\epsilon$. The assigned distances are positive and within the diameter. Let $y$ realize $g$.

Since $Na=0$, the identities (3) give
$$
 p\left(\sum_{i=1}^{N-1}b_i\right)
 =p\left(-a+\sum_{i=1}^{N-1}\delta_i\right)
 =p(x_{N-1})=A+(N-1)\epsilon .
 \tag{4}
$$
On the other hand, commutativity and $Ny=0$ give
$$
 \sum_{i=1}^{N-1}b_i=-y+\sum_{i=1}^{N-1}(b_i-y).
$$
Using the distances specified by $g$,
$$
 p\left(\sum_{i=1}^{N-1}b_i\right)
 \leq p(y)+\sum_{i=1}^{N-1}p(b_i-y)
 =A+(N-2)\epsilon .
 \tag{5}
$$
This contradicts (4). Every element of $G$ therefore has double zero. Since $G$ is nontrivial, its exponent is exactly two.

All prescribed distances are rational if the original metric is rational: the initial subdivision uses $L/m$ and the remaining extensions use only $A$ and the rational number $\epsilon$ and their sums or differences. The same proof applies.
$\square$

## Consequences

The theorem applies to each of the two Urysohn spaces in the conjecture. Thus any finite-exponent Abelian group bearing one of these metrics is Boolean, that is, every element has order at most two. Niemiec's Theorem 5 and Corollary 9 in [Niemiec (2009)](https://doi.org/10.4064/fm204-1-1) give the unique isometric Boolean group structure for the prescribed diameter, while Theorem 5.1 of [Niemiec (2011/2013)](https://arxiv.org/abs/1103.1623v2) identifies the canonical group $G_r(2)$ as Urysohn. This proves the conjecture for both $r=1$ and $r=\infty$.

For clarity, the uniqueness mechanism may also be seen by extending isometric isomorphisms between finite Boolean subgroups. If $F\subset G$ is a finite subgroup, $\phi:F\to F'$ is such an isomorphism and $x\notin F$, realize the distances $p(x-h)$, $h\in F$, in the second group on the anchors $\phi(h)$. Their realizer $y$ is outside $F'$, and the extension mapping $x+h$ to $y+\phi(h)$ is an isometric group isomorphism: the cross distances were prescribed and the internal differences of the added cosets lie in the old subgroups. Back-and-forth over countable dense subsets and completion yields the isometric isomorphism. This is the known exponent-two uniqueness argument, not a new exclusion of other exponents.

For the unbounded rational Urysohn space, the bounded-exponent obstruction also gives a classification at the level of abstract countable Abelian groups.

**Corollary.**

A countably infinite Abelian group admits an invariant metric making it isometric to the unbounded rational Urysohn space if and only if either it has unbounded exponent or it is isomorphic to $\bigoplus_{\mathbb N}\mathbb Z/2\mathbb Z$.

**Proof.**

If the exponent is bounded, the theorem shows that the group is Boolean. Every countably infinite Boolean group is a vector space of countably infinite dimension over $\mathbb F_2$, hence is the indicated direct sum. This group admits the desired metric by [Niemiec (2009)](https://doi.org/10.4064/fm204-1-1), Theorem 4. For any countable Abelian group of unbounded exponent, the required existence is precisely Doucha's Theorem 0.1 in [Doucha (2016/2019)](https://arxiv.org/abs/1605.06323v3), which also includes groups with elements of infinite order.
$\square$

The proof of the theorem uses commutativity in (5). It does not settle the broader question about potentially non-Abelian groups with only a one-sided invariant metric in [Niemiec (2009)](https://doi.org/10.4064/fm204-1-1), p. 6, Question 2, or Doucha's broader Problem 3.2 in [Doucha (2015)](https://doi.org/10.4064/fm228-3-3).

## Related work

Niemiec's Proposition 2.15 in [Niemiec (2011/2013)](https://arxiv.org/abs/1103.1623v2), equation (2-8), states a necessary algebraic inequality for realization of Katětov functions in valued Abelian groups; Remark 2.16 gives the finite-exponent condition (2-9). The estimate (5) is a direct proof of the relevant special case, obtained by applying the condition to $0,b_1,\ldots,b_{N-1}$. The distinct step here is (3): the ordinary metric extension property itself constructs the points whose sum violates that inequality. In particular, no embedded auxiliary valued group or universal property in a category of groups is assumed. The argument addresses the explicit difficulty after Proposition 2.18 concerning exponents larger than three. The source's Example 5.4 and Theorem 5.5 exclude the canonical groups $G_r(N)$ for $N>2$ but do not exclude every metric on every finite-exponent Abelian group.

The construction in [Doucha (2017)](https://doi.org/10.1090/tran/7059) provides another metrically universal Abelian group with a dense subgroup isomorphic to a countable direct sum of infinite cyclic groups. Theorem 0.1 of [Doucha (2016/2019)](https://arxiv.org/abs/1605.06323v3) handles the unbounded-exponent class. The present result supplies exactly the missing bounded-exponent necessity in his Remark 2.5.

Recent work of Codenotti and Lupini on Niemiec's groups [Codenotti–Lupini (9 September 2026)](https://doi.org/10.5281/zenodo.22676399) and [Codenotti–Lupini (21 September 2026)](https://arxiv.org/abs/2609.25151v1) establishes concentration, amenability, generic metric and monothetic properties of the canonical universal-valued groups. Their longer September manuscript [Codenotti–Lupini (9 September 2026)](https://doi.org/10.5281/zenodo.22676399) also studies categorical injectivity. The September 21 preprint [Codenotti–Lupini (21 September 2026)](https://arxiv.org/abs/2609.25151v1), Theorem 3.2, concerns generic invariant metrics on a specified group; Theorem 5.3 and Corollary 5.4 answer the separate monothetic question. Neither genericity nor the characterization of the canonical $G_r(N)$ as Urysohn or not Urysohn provides the arbitrary-metric obstruction proved here. Their October manuscript [Codenotti–Lupini (October 2026)](https://doi.org/10.5281/zenodo.23114137), including Lemma 5.1 and the subsequent extension theorem, treats injectivity in the category of Polish Abelian groups and compatible extension constructions for the canonical bounded group $G_1(0)$. Categorical injectivity is distinct from realization of finite metric extensions in an arbitrary valued group.

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared this note.

## AI Reviewers

An independent OpenAI Dot reviewer checked the original formulation, the finite extension argument, the deductions for both real and rational Urysohn spaces, and the relevant prior work.
