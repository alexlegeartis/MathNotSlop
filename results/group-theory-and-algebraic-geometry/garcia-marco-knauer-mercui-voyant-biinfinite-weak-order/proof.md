# Group rigidity of bi-infinite weak-order Cayley posets

Alexey Kravatskiy. Research led by OpenAI Dot.

## Abstract

A weak order with levels indexed by the integers is a monoid poset precisely when all levels have the same cardinality. This proves a conjecture of García-Marco, Knauer and Mercui-Voyant. In fact, any ambient monoid in such a representation is a group, and its level map is a surjective homomorphism onto the integers with a split kernel extension.

## 1. The question and theorem

A bi-infinite weak order is a poset partitioned into nonempty antichains $(A_i)_{i\in\mathbb Z}$: if $i<j$, every element of $A_i$ is below every element of $A_j$. Given a monoid $N$ and a submonoid $M$ sharing its identity $e$, the relation
$$
a\preceq b \quad\Longleftrightarrow\quad b=am\quad\text{for some }m\in M
$$
is a monoid poset $\mathcal P(N,M)$ when it is a partial order. García-Marco, Knauer and Mercui-Voyant [1, Conjecture 5.5] asked whether a bi-infinite weak order is a monoid poset exactly when all of its levels have the same size. See [arXiv:1908.09308v1, p. 15](https://arxiv.org/pdf/1908.09308v1#page=15). They proved the sufficient direction in Proposition 5.1 and obtained partial necessary conditions in Lemmas 5.2–5.3 and Proposition 5.4.

**Theorem.** A bi-infinite weak order is a monoid poset if and only if all of its levels have the same cardinality. In any realization $\mathcal P(N,M)$, the ambient monoid $N$ is a group. Numbering the levels so that $e\in A_0$, the level map $h:N\to\mathbb Z$ is a surjective group homomorphism, and
$$
M=\{e\}\cup h^{-1}(\mathbb Z_{>0}).
$$
In particular, $N$ is a semidirect product $\ker(h)\rtimes\mathbb Z$.

## 2. Necessity and group rigidity

Identify the poset with $N$. Put $h(a)=i$ if $a\in A_i$. Left multiplication preserves the order: if $b=am$ for $m\in M$, then $cb=(ca)m$.

**Lemma.** Every element strictly below the identity is invertible in $N$.

*Proof.* Let $x<e$. Then $xy=e$ for some $y\in M$, the right-inverse setup already used in [1, Lemma 5.2]. Suppose $yx\ne e$. For $j\geq0$ define $z_j=yx^j$. We have
$$
z_{j+1}y=yx^{j+1}y=yx^j=z_j,
$$
so $z_{j+1}\preceq z_j$. Equality of two consecutive elements, after multiplying on the right by $y^{j+1}$ and using $xy=e$, gives $y=y^2$. Multiplying this on the left by $x$ gives $e=y$ and thus $x=e$, a contradiction. Hence the chain is strictly descending.

No $z_j$ lies in a negative level. Otherwise $z_j<e$ and there is $m\in M$ with $z_jm=e$, so $y(x^jm)=e$. This right inverse of $y$ equals its left inverse:
$$
x=x\bigl(y(x^jm)\bigr)=(xy)x^jm=x^jm.
$$
It follows that $yx=e$, a contradiction. The strictly descending chain would therefore consist of nonnegative integer levels, which is impossible. Thus $yx=e$ and $x$ is invertible. $\square$

The classical bicyclic monoid gives a related descending-chain phenomenon for a pair of elements with a one-sided inverse [2, Theorem 2.53; 3, Example 7.4]. The new use here is the relative order and the nonnegative-level obstruction.

Choose $x\in A_{-1}$. It is a unit by the lemma. Left multiplication by $x$ is an order automorphism because its inverse, left multiplication by $x^{-1}$, also preserves the order. The levels are intrinsic: two vertices in a weak order belong to the same level exactly when they are equal or incomparable. Thus an order automorphism induces a strictly increasing bijection $\mathbb Z\to\mathbb Z$. It must be a translation, since consecutive integers must map to consecutive integers. As $e$ maps to $x$, this translation is $i\mapsto i-1$. In particular multiplication by $x$ maps each $A_i$ bijectively to $A_{i-1}$, proving equality of cardinalities.

More is true. Given any $a\in N$, choose a positive integer $k>h(a)$. Then $x^ka<e$ and the lemma says it is invertible. Hence $a=x^{-k}(x^ka)$ is invertible too, and $N$ is a group. For every $g$, its left multiplication induces translation of levels by $h(g)$, giving
$$
h(ga)=h(g)+h(a).
$$
Thus $h$ is a homomorphism and is surjective since all levels are present. Since $e\preceq m$ precisely when $m\in M$, we obtain $M=\{e\}\cup h^{-1}(\mathbb Z_{>0})$.

Let $K=\ker h$ and choose $t$ with $h(t)=1$. Each element has a unique representation $kt^i$, $k\in K$, $i\in\mathbb Z$. Multiplication in these coordinates is
$$
(k,i)(l,j)=(k\,t^ilt^{-i},i+j),
$$
giving the semidirect product. The levels are cosets of $K$. No step uses finiteness of any individual level.

## 3. Sufficiency

Following [1, Proposition 5.1], suppose all levels have common cardinality $\kappa\geq1$. Choose a group $K$ of cardinality $\kappa$ (a cyclic group for finite $\kappa$; for infinite $\kappa$, the direct sum of $\kappa$ copies of the cyclic group of order two). Put
$$
N=\mathbb Z\times K,\qquad
M=\{(0,1_K)\}\cup\{(j,k):j>0,\ k\in K\}.
$$
This is a submonoid with common identity. The unique right factor carrying $(i,g)$ to $(j,k)$ is $(j-i,g^{-1}k)$: it belongs to $M$ exactly when $i<j$ or the two elements coincide. This proves the claimed representation. $\square$

## 4. Scope and references

The necessity and the group rigidity of an arbitrary representation are the conclusions; the equal-level sufficient direction is due to the authors of the conjecture. The separate graph question [1, Question 6.6] was addressed by [4], and is not the order-theoretic conjecture solved here.

1. Ignacio García-Marco, Kolja Knauer and Guillaume Mercui-Voyant. "Cayley posets." *Mediterranean Journal of Mathematics* 17(6), article 186 (2020). [DOI:10.1007/s00009-020-01634-z](https://doi.org/10.1007/s00009-020-01634-z); [arXiv:1908.09308](https://arxiv.org/abs/1908.09308) (2019), Conjecture 5.5.
2. Alfred H. Clifford and G. B. Preston. *The Algebraic Theory of Semigroups, Volume I* ([DOI:10.1090/surv/007.1](https://doi.org/10.1090/surv/007.1)), Mathematical Surveys 7, AMS (1961), Theorem 2.53.
3. Matthew Brookes and Craig Miller. "Heights of posets associated with Green's relations on semigroups." *Journal of Algebra* 659 (2024), 109–131. [DOI:10.1016/j.jalgebra.2024.06.028](https://doi.org/10.1016/j.jalgebra.2024.06.028), [Example 7.4](https://eprints.whiterose.ac.uk/id/eprint/215461/8/1-s2.0-S0021869324003673-main.pdf#page=23).
4. Ignacio García-Marco and Kolja Knauer. "Beyond symmetry in generalized Petersen graphs." *Journal of Algebraic Combinatorics* 59 (2024), 331–357. [DOI:10.1007/s10801-023-01282-y](https://doi.org/10.1007/s10801-023-01282-y).

## AI Usage

OpenAI Dot developed the proof and prepared the exposition.

## AI Reviewers

A separate AI reviewer independently checked the argument, the exact original question and the relevant prior work; no mathematical defect was found in that review. This is not a claim of human peer review or formal verification.
