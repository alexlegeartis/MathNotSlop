# Interlacing epigroup varieties under variants (2019)

Alexey Kravatskiy

Research led by OpenAI Dot

29 December 2026

## Abstract

For every positive integer $n$, the join of the epigroup variety $\mathcal V_n$ with the variety of epigroups of index at most $n+1$ whose square has index at most $n$ gives an intermediate variety $\mathcal W_n$. It lies strictly between $\mathcal V_n$ and $\mathcal E_{n+1}$, agrees with the square-completely-regular variety for $n=1$, and every variant of a member of $\mathcal W_n$ lies in $\mathcal V_n$. This answers Borralho and Kinyon's Problem 2.

## Original question

An *epigroup* is a semigroup in which some positive power of each element belongs to a subgroup. The index of an element $x$ is the least such exponent. Write $e$ for the identity of the maximal subgroup containing a group-bound power of $x$. The pseudoinverse $x'$ is the group inverse of $xe$ in that subgroup, and $x''=xe=ex$. A unary semigroup is a semigroup equipped with a unary operation; epigroups here are equipped with this pseudoinverse.

Borralho and Kinyon [1] define $\mathcal E_n$ as the unary variety of epigroups of index at most $n$. In addition to associativity, the identities defining $\mathcal E_n$ are (Lemma 1 of the revised preprint)
$$
 x'xx'=x',\qquad xx'=x'x,\qquad
 x^{n-1}x''=x^n.
$$
Throughout, a factor with exponent zero is omitted; no identity element is assumed. The variety $\mathcal V_n$ replaces the last identity by
$$\tag{1}
 xy^{n-1}y''=xy^n,\qquad
 x''x^{n-1}y=x^ny .
$$
The source also defines $\mathcal W$ by requiring $S^2=\{st:s,t\in S\}$ to be completely regular, meaning a union of groups. It establishes the chain
$$
 \mathcal E_1\subset\mathcal V_1\subset\mathcal W
 \subset\mathcal E_2\subset\mathcal V_2
 \subset\mathcal E_3\subset\cdots.
$$
Problem 2, first posed in 2019, asks:

> Is there a natural family of varieties $\mathcal W_n$ interlacing the varieties in the chain above and such that $\mathcal W_1=\mathcal W$?
>
> Borralho and Kinyon, Problem 2, [2019 preprint, p. 6](https://arxiv.org/pdf/1911.05157v1#page=6); [1].

The problem also asks whether the analogue of Theorem 10(2) holds: for each $c\in S$, the unary variant of $S\in\mathcal W_n$ with multiplication $a\cdot_c b=acb$ should belong to $\mathcal V_n$.

## Result and proof

**Theorem.** For $n\ge1$, set
$$
 \mathcal C_n=\{S\in\mathcal E_{n+1}:S^2\in\mathcal E_n\},
 \qquad
 \mathcal W_n=\mathcal V_n\vee\mathcal C_n .
$$
Here the square has its inherited unary structure, and $\vee$ is the join in the lattice of unary semigroup varieties, i.e. the smallest variety containing both inputs. Then
$$
 \mathcal E_n\subsetneq\mathcal V_n
 \subsetneq\mathcal W_n\subsetneq\mathcal E_{n+1},
 \qquad \mathcal W_1=\mathcal W .
$$
Every unary variant of every member of $\mathcal W_n$ belongs to $\mathcal V_n$.

*Proof.*

### Varieties and the first member

The square $S^2$ is a subsemigroup. Every element of a subgroup of $S$ lies in $S^2$, being the product of itself and the subgroup identity. In an epigroup, therefore, the entire subgroup containing a group-bound power of any element of $S^2$ remains in $S^2$. Its pseudoinverse belongs there and is unchanged. Within $\mathcal E_{n+1}$, the condition $S^2\in\mathcal E_n$ is equivalent to the single additional identity
$$
 (uv)^{n-1}(uv)''=(uv)^n.
$$
Consequently $\mathcal C_n$ is a variety of unary semigroups. Its join with $\mathcal V_n$ is a variety contained in $\mathcal E_{n+1}$, since both inputs are.

If $S^2$ is completely regular, every $x^2$ belongs to a subgroup, hence $S\in\mathcal E_2$. Thus $\mathcal C_1=\mathcal W$. By Lemma 15 of [1], $\mathcal V_1\subseteq\mathcal W$, which gives $\mathcal W_1=\mathcal V_1\vee\mathcal W=\mathcal W$.

### Variants and joins

Fix $c\in S$. By Theorem 6 of [1], the variant of an epigroup is again an epigroup. Its pseudoinverse is the term $a^*=(ac)'a(ca)'$. Write $a^{**}=(a^*)^*$ and $a^{(k)}$ for a power in the variant. Lemma 14, equation (3.1), of the revised preprint gives $ca^{**}=(ca)''$. Applying it to the opposite semigroup gives $a^{**}c=(ac)''$.

If $S\in\mathcal C_n$, then both $cy$ and $xc$ lie in $S^2\in\mathcal E_n$. Hence the defining equations of $\mathcal E_n$ give
$$
\begin{aligned}
 x\cdot_c y^{(n-1)}\cdot_c y^{**}
 &=x(cy)^{n-1}cy^{**}\\
 &=x(cy)^{n-1}(cy)''\\
 &=x(cy)^n=x\cdot_c y^{(n)},\\
 x^{**}\cdot_c x^{(n-1)}\cdot_c y
 &=x^{**}c(xc)^{n-1}y\\
 &=(xc)''(xc)^{n-1}y\\
 &=(xc)^ny=x^{(n)}\cdot_c y .
\end{aligned}
$$
For $n=1$ the same formulas mean $x\cdot_c y^{**}=x\cdot_c y$ and $x^{**}\cdot_c y=x\cdot_c y$. Thus the variant satisfies both identities (1), and the other epigroup axioms hold by Theorem 6. The variant lies in $\mathcal V_n$.

Theorem 6 also guarantees the same conclusion for $S\in\mathcal V_n$. To show that it survives joining the two varieties, translate each identity defining $\mathcal V_n$ recursively: replace its multiplication by $a\cdot_c b=acb$ and its unary operation by $a^*=(ac)'a(ca)'$, with the same fresh variable $c$ everywhere in the identity. These are ordinary identities in the original unary semigroup signature, universally quantified also in $c$. They hold in both $\mathcal C_n$ and $\mathcal V_n$, so they hold in their join. Since the join consists of epigroups, Theorem 6 identifies the interpreted unary term with the actual pseudoinverse in every variant. Therefore every variant of any epigroup in $\mathcal W_n$ lies in $\mathcal V_n$. In particular, $\mathcal W_n$ is itself closed under variants.

### Strictness

For every $n\ge1$, let
$$
 T_n=\{t,t^2,\ldots,t^{n+1}\},
 \qquad t^it^j=t^{\min(i+j,n+1)}.
$$
The absorbing idempotent $e=t^{n+1}$ is the pseudoinverse of each element. Earlier powers are not group elements: their successive powers eventually stay at a different element, whereas a group element in a finite semigroup recurs among its powers. The index of $t$ is $n+1$.

Each identity in (1) holds in $T_n$, since multiplying an $n$-th power on either side by another element gives $e$, and the terms involving the pseudoinverse also give $e$. Thus $T_n\in\mathcal V_n\setminus\mathcal E_n$.

For the next inclusion, adjoin the disjoint set $Y=\{y_0,\ldots,y_{n+1}\}$, with left-zero multiplication $y_i y_j=y_i$. Let
$$
 f(y_j)=y_{\min(j+1,n+1)}.
$$
The map $t^i\mapsto f^i$ respects multiplication because $f^{n+1}=f^{n+2}$. Extend the multiplication on $S_n=T_n\sqcup Y$ by
$$
 t^iy=f^i(y),\qquad yt^i=y\qquad(y\in Y).
$$
This is associative. In a product of three factors, if the first is in $Y$, both bracketings give that element. For an order $T_n,Y,T_n$ or $T_n,Y,Y$, both yield the image of the middle element under the first factor's map. In order $T_n,T_n,Y$, associativity is exactly the homomorphism equation for $f^i$. The pure orders are associative as well.

The elements of $Y$ are idempotents and the powers of elements of $T_n$ are unchanged. Hence their indices are unchanged by this enlargement, so $S_n\in\mathcal E_{n+1}$. On the other hand, $S_n^2=T_n^2\cup Y$. Each $t^i\in T_n^2$ has $i\ge2$ and index at most $\lceil(n+1)/i\rceil\le n$, also when $n=1$. Thus $S_n\in\mathcal C_n$. But $t''=e$ and
$$
 t''t^{n-1}y_0=y_{n+1}\ne y_n=t^ny_0.
$$
This contradicts (1), so $S_n\in\mathcal W_n\setminus\mathcal V_n$.

Finally let $T_n^1$ be obtained by adjoining a new identity $1$ to $T_n$. This finite epigroup belongs to $\mathcal E_{n+1}$, but violates (1) because
$$
 1t^{n-1}t''=e\ne t^n=1t^n.
$$
Its unary variant at $c=1$ is itself: multiplication is unchanged and $(a1)'a(1a)'=a'aa'=a'$. If it belonged to $\mathcal W_n$, the variant conclusion already proved would put it in $\mathcal V_n$, a contradiction. This proves the final strict inclusion.

$\square$

### Why the join is needed

The join in the theorem need not reduce to $\mathcal C_n$. For $n\ge2$, take the free semigroup on $a,b$ and form its Rees quotient by the ideal of words containing a contiguous factor $u^nv$ or $vu^n$, where $u,v$ are nonempty words. Every $n$-th power annihilates on both sides, and every $(n+1)$-st power is zero. With pseudoinverse zero for every element, this nil semigroup of bounded index belongs to $\mathcal V_n$. The alternating word $(ab)^n$ survives: a forbidden factor with $|u|\ge2$ would have length at least $2n+1$, while a repeated letter of length $n\ge2$ cannot occur in an alternating word. Since $(ab)^{n+1}=0$, the element $ab$ of the square has index $n+1$. The square is not in $\mathcal E_n$. Thus $\mathcal V_n$ is not contained in $\mathcal C_n$ in general.

## Related Work

Araújo, Kinyon, Konieczny and Malheiro [2], Proposition 4.14 and Theorem 4.17, studied the square-completely-regular variety and conjugacy in its members. Borralho and Kinyon [1], Theorems 6 and 10 and Lemma 15, proved the variant pseudoinverse formula, stability of $\mathcal V_n$, and the variant theorem and strict inclusion at $\mathcal W_1$. These are inputs to the present result. The additional step is the join with the bounded-index square variety, the identity substitution proving stability under variants, and finite witnesses for all strict inclusions.

Brandão and Borralho [3], Section 3 and Proposition 5.1, study the characterization of $\mathcal V_n$ through the akin congruence, answering the distinct Problem 1. That construction does not address the interlacing family of Problem 2. No separate result about Problem 1 is claimed here.

Related recent work concerns different aspects of epigroups and semigroup varieties. Liu and Wang [4] study primary conjugacy in regular $\omega$-semigroups. Their later article [5] concerns several other conjugacy relations, as described in its published abstract and bibliographic review; the full article was not available for comparison. Araújo et al. [6], in particular Corollary 3.17 of the first preprint version, study partial inner automorphisms and natural conjugacy. Shaprynskiǐ [7] studies the lattice of subvarieties of the square-completely-regular class, including modularity and a distributivity criterion, according to the published abstract and reference list; the full text was not available for comparison. This concerns $\mathcal W_1$ itself rather than the bounded-index interpolation above. The theorem supplies one explicit family, not a classification of all choices of $\mathcal W_n$ or a finite basis for the join.

## AI Usage

OpenAI Dot developed the join construction, the translated identities, and the explicit finite semigroup witnesses, checked the source formulations, and drafted the mathematical argument. No Lean formalization is claimed.

## AI Reviewers

A separate OpenAI Dot review independently checked the original question in both preprint versions, the proof including the endpoint $n=1$, the strictness witnesses, and the scope and relevant prior work. This was an AI review, not human peer review.

## References

1. Maria Borralho and Michael Kinyon, *Variants of epigroups and primary conjugacy*, Communications in Algebra, 48(12), 5465–5473 (2020). [doi:10.1080/00927872.2020.1791145](https://doi.org/10.1080/00927872.2020.1791145); [arXiv:1911.05157v1](https://arxiv.org/abs/1911.05157v1), [v2](https://arxiv.org/abs/1911.05157v2).
2. João Araújo, Michael Kinyon, Janusz Konieczny, and António Malheiro, *Four notions of conjugacy for abstract semigroups*, Proceedings of the Royal Society of Edinburgh Section A: Mathematics, 147(6), 1169–1214 (2017). [doi:10.1017/S0308210517000099](https://doi.org/10.1017/S0308210517000099); [arXiv:1503.00915](https://arxiv.org/abs/1503.00915).
3. João Brandão and Maria Borralho, *On the varieties $V_n$*, Discussiones Mathematicae General Algebra and Applications, 45, 5–15 (2025). [doi:10.7151/dmgaa.1464](https://doi.org/10.7151/dmgaa.1464).
4. Xin Liu and Shoufeng Wang, *The transitivity of primary conjugacy in regular $\omega$-semigroups*, Open Mathematics, 20, 1479–1508 (2022). [doi:10.1515/math-2022-0523](https://doi.org/10.1515/math-2022-0523).
5. Xin Liu and Shoufeng Wang, *On some problems of conjugacy in semigroups*, Communications in Algebra, 53(1), 375–389 (2025). [doi:10.1080/00927872.2024.2377804](https://doi.org/10.1080/00927872.2024.2377804).
6. João Araújo, Wolfram Bentz, Michael Kinyon, Janusz Konieczny, António Malheiro, and Valentin Mercier, *The inverse monoid of partial inner automorphisms of a semigroup*, Journal of Algebra, 708, 232–269 (2026). [doi:10.1016/j.jalgebra.2026.04.059](https://doi.org/10.1016/j.jalgebra.2026.04.059); [arXiv:2605.00041v1](https://arxiv.org/abs/2605.00041v1).
7. Vyacheslav Yu. Shaprynskiǐ, *The lattice of varieties of epigroups with completely regular square*, Semigroup Forum (2026). [doi:10.1007/s00233-026-10681-z](https://doi.org/10.1007/s00233-026-10681-z).
