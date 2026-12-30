# Extremal families with weakly even multi-intersections (1999)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

Let $k\ge3$ and $s\ge1$. Suppose that every $k-1$ distinct members of a family of subsets of $[n]$ have odd common intersection with at most $s$ additional members. We classify every family of maximum size for sufficiently large $n$. For even $n$, extremal families consist of all unions of disjoint pairs. For odd $n$, one also adjoins the unused point to exactly $k+s-1$ distinct pair unions. The proof gives a stability bound by extracting a large self-orthogonal subspace and extending a multilinear parity identity despite the permitted exceptions.

## Original question

Write $[n]=\{1,\ldots,n\}$ and let $\mathcal F\subseteq 2^{[n]}$ be a family of distinct sets. Fix integers $k\ge2$ and $s\ge0$. Say that $\mathcal F$ has property (W) if for every $k-1$ distinct members $A_1,\ldots,A_{k-1}$, at most $s$ further members $B$ satisfy

$$
 |A_1\cap\cdots\cap A_{k-1}\cap B|\equiv1\pmod2 .
$$

Here *further* excludes the chosen $k-1$ members. Vu proved that for sufficiently large $n$ in terms of $k,s$, the maximum size is $2^{\lfloor n/2\rfloor}$ if $n$ is even and $2^{\lfloor n/2\rfloor}+k+s-1$ if $n$ is odd.

> It would be interesting to characterize the optimal systems in Theorem 3.2.1 and 3.2.3.
>
> Vu, Question 4, Section 5.2, [p. 13 of the 2001 author revision](https://www.researchgate.net/profile/Van-Vu-2/publication/220442027_Extremal_Set_Systems_with_Weakly_Restricted_Intersections/links/55cdc56608ae502646a4b707/Extremal-Set-Systems-with-Weakly-Restricted-Intersections.pdf#page=13) of the [1999 article](https://doi.org/10.1007/s004939970008).

Theorem 3.2.1 concerns $s=0$; its equality classification is already known for $k\ge3$ by Sudakov and Vieira ([Theorem 2](https://people.math.ethz.ch/~sudakovb/two-remarks-odd-even-town.pdf#page=3)). The remaining question here is the weak condition of Theorem 3.2.3 for $k\ge3,s\ge1$. The conditions and examples are on [pp. 7–8 of the author revision](https://www.researchgate.net/profile/Van-Vu-2/publication/220442027_Extremal_Set_Systems_with_Weakly_Restricted_Intersections/links/55cdc56608ae502646a4b707/Extremal-Set-Systems-with-Weakly-Restricted-Intersections.pdf#page=7). The pairwise case $k=2$, related to Vu's [earlier classification](https://doi.org/10.1007/BF03352996), is included for completeness.

**Theorem 1 (stability).** Put $d=\lfloor n/2\rfloor$. Suppose that $\mathcal F$ has property (W) and

$$
 |\mathcal F|>2^{d-1}+(k+s-1)n+s+k. \tag{1}
$$

If $k\ge3$, there are disjoint pairs $P_1,\ldots,P_d$ such that every member of $\mathcal F$ contains both points or neither point of each $P_i$. If $n$ is odd, at most $k+s-1$ members contain the single uncovered point.

If $k=2$, identify subsets with their incidence vectors in $\mathbb F_2^n$. There is a $d$-dimensional self-orthogonal subspace $U$ with $\mathcal F\subseteq U^\perp$. If $n$ is even, $U^\perp=U$; if $n$ is odd, $|\mathcal F\setminus U|\le s+1$.

**Theorem 2 (classification).** Suppose

$$
 2^{d-1}>(k+s-1)n+s+k. \tag{2}
$$

For $k\ge3$, the maximum size is as given by Vu, and the complete list of extremal families is as follows.

- For $n=2d$, take all $2^d$ unions of the pairs of a partition into $d$ pairs.
- For $n=2d+1$, take all $2^d$ unions of $d$ disjoint pairs together with the sets obtained by adjoining the uncovered point to exactly $k+s-1$ distinct pair unions.

For $k=2$, the extremal families for even $n$ are exactly the $d$-dimensional self-orthogonal subspaces $U$ of $\mathbb F_2^n$. For odd $n$ they are $U$ together with any $s+1$ distinct elements of $U^\perp\setminus U$.

For example, condition (2) holds whenever $n\ge16\lceil\log_2(2(k+s))\rceil$. Putting $L=\lceil\log_2(2(k+s))\rceil\ge2$, at $n=16L$ and $16L+1$ the left side is $2^{8L-1}$ while the right side is at most $2^{L-1}(16L+2)$. The inequality persists as $n$ increases by two, since the left side doubles and the right side increases by less than a factor of two. This yields a sufficient logarithmic threshold of the same order as in Vu's formulation; we do not assert an optimal threshold.

## 1. A large self-orthogonal subspace

Identify each set with its incidence vector over $\mathbb F_2$, the field of two elements. The scalar product is $x\cdot y=\sum_{j=1}^n x_jy_j$ in this field. The symmetric multilinear form encoding intersections is

$$
 T_k(x_1,\ldots,x_k)=\sum_{j=1}^n (x_1)_j\cdots(x_k)_j.
$$

For incidence vectors, this is the parity of the common intersection.

Suppose first that $k\ge3$. Starting with $\mathcal F$, if $t$ distinct sets have odd common intersection for some $1\le t\le k-1$, choose $t$ maximal in this range and choose such sets $A_1,\ldots,A_t$. Let $r$ be the incidence vector of their intersection. Then $r\cdot A_i=1$ for each chosen set. If $t<k-1$, maximality of $t$ implies that no further member of the current family has scalar product one with $r$. If $t=k-1$, property (W) permits at most $s$ such further members.

Remove the chosen members and all further members having scalar product one with $r$. This deletes at most $k+s-1$ members, and the dimension of the span strictly decreases: the remaining span lies in $\ker(r\cdot -)$, whereas the old span contained a chosen vector outside that kernel. This is the rank-removal mechanism of [Vu, Lemma 3.2.4](https://www.researchgate.net/profile/Van-Vu-2/publication/220442027_Extremal_Set_Systems_with_Weakly_Restricted_Intersections/links/55cdc56608ae502646a4b707/Extremal-Set-Systems-with-Weakly-Restricted-Intersections.pdf#page=8) and the nonweak removal argument of [Sudakov and Vieira, Lemma 15](https://people.math.ethz.ch/~sudakovb/two-remarks-odd-even-town.pdf#page=9), applied here to the general weak family.

After at most $n$ steps, no odd intersection of fewer than $k$ distinct members remains. The remaining family $\mathcal H$ satisfies

$$
 |\mathcal H|\ge|\mathcal F|-(k+s-1)n>2^{d-1}+s+k. \tag{3}
$$

All its vectors have even weight and all its pairs have even intersection. Thus $U=\operatorname{span}(\mathcal H)$ is self-orthogonal: $U\subseteq U^\perp$. Nondegeneracy of the scalar product gives $\dim U\le d$. Inequality (3) gives $\dim U\ge d$, so equality holds.

## 2. Extending the parity identity

Fix $k-1$ distinct vectors of $\mathcal H$ and consider $T_k$ as a linear functional of the remaining argument on $U$. If the functional is nonzero, its kernel has size $2^{d-1}$. By (3), more than $s+k$ vectors of $\mathcal H$ have value one. At most $k-1$ of these are among the already fixed vectors, so more than $s$ distinct completions give odd intersection, contrary to (W). Hence the functional vanishes throughout $U$.

We may now replace the fixed arguments by arbitrary elements of $U$ one at a time. Formally, suppose vanishing is known when $r$ core arguments are pairwise distinct and the other $k-r$ arguments are arbitrary in $U$. Fix $r-1$ distinct core arguments and the final $k-r$ arguments. The functional of the remaining argument vanishes on $\mathcal H$ with the $r-1$ already chosen members removed, by the induction hypothesis. This set still has more than $2^{d-1}$ elements, so it spans $U$. Thus the functional is zero on $U$, and induction gives

$$
 T_k(u_1,\ldots,u_k)=0 \qquad(u_1,\ldots,u_k\in U).
$$

The same reasoning applies with one fixed $a\in\mathcal F$. First fix $k-2$ distinct core vectors different from $a$ and permit the last argument to vary. There are again at most $k-1$ excluded family members, so the first linear-functional argument is valid. In each subsequent induction step, also omit $a$ if it belongs to $\mathcal H$; at most $k-1$ members have been omitted, and the candidates still span $U$. We obtain

$$
 T_k(a,u_2,\ldots,u_k)=0
 \qquad(a\in\mathcal F,\ u_2,\ldots,u_k\in U). \tag{4}
$$

In both arguments (W) is used only for genuinely distinct members. The repeated arguments allowed in the conclusions come from linear extension, not from an extra hypothesis.

## 3. From a subspace to disjoint pairs

For $x,y\in U$, write $x*y$ for the coordinatewise product. Repeating arguments in the multilinear identity on $U^k$ is now legitimate. Since the coordinates are binary,

$$
 (x*y)\cdot z=T_k(x,y,z,\ldots,z)=0
 \qquad(z\in U).
$$

Thus $x*y\in U^\perp$, and $(x*y)\cdot(x*y)=x\cdot y=0$. If $n$ is even, $U^\perp=U$. If $n$ is odd, $U^\perp/U$ has dimension one and its induced bilinear form is nondegenerate, since the radical of the form restricted to $U^\perp$ is $U$. The unique nonzero element of that one-dimensional quotient has scalar product one with itself. In either parity the even-weight vectors of $U^\perp$ are exactly $U$. Therefore $x*y\in U$.

Consider the coordinate evaluations on $U$. Ignore coordinates whose evaluations are identically zero, and partition the others into classes having equal, nonzero evaluations. All vectors in $U$ are constant on each of these classes. The indicator of each class belongs to $U$: for a chosen class and each other class, their distinct nonzero evaluations are linearly independent over $\mathbb F_2$, so an element of $U$ is one on the chosen class and zero on that other class. Multiplying these separating vectors gives the indicator of the chosen class. If there is only one nonzero class, an element on which its evaluation is one is the required indicator.

These class indicators form a basis, since their supports are disjoint and every vector of $U$ is a union of classes. There are therefore exactly $d$ classes. Each class has positive even size, by self-orthogonality. Since $n\le2d+1$, every class must have size two. This proves that $U$ is the family of unions of $d$ disjoint pairs.

Finally, fix any one of these pairs and take its indicator in all the $U$ slots of (4). It follows that every member of $\mathcal F$ has even intersection with that pair, hence contains both points or neither. When $n$ is even, this places $\mathcal F$ in $U$ itself. When $n$ is odd, let $q$ be the number of members containing the uncovered point. If $q\ge k-1$, fix $k-1$ such members. Each of the other $q-k+1$ members containing that point has odd common intersection with them (each pair contributes an even number). Hence $q-k+1\le s$. If $q<k-1$, the bound $q\le k+s-1$ holds automatically. This proves the first part of Theorem 1.

## 4. The pairwise case and equality

For $k=2$, put the incidence vectors of $\mathcal F$ in the columns of a matrix $M$ over $\mathbb F_2$. The symmetric Gram matrix $G=M^{\mathsf T}M$ has rank at most $n$. Each row has at most $s$ nonzero off-diagonal entries and at most one nonzero diagonal entry. Choose a basis of at most $n$ rows. A column which is zero in every basis row is zero in all rows. Consequently $G$ has at most $n(s+1)$ nonzero columns, and the same number of nonzero rows by symmetry. The zero rows give a subfamily $\mathcal H$ orthogonal to all of $\mathcal F$, with $|\mathcal H|\ge|\mathcal F|-n(s+1)>2^{d-1}$. Its span $U$ is $d$-dimensional and self-orthogonal. Since $\mathcal F\subseteq U^\perp$, the even case follows. In odd dimension the nontrivial coset $v+U$ of $U$ in $U^\perp$ consists of vectors having scalar product one with one another, because $v\cdot v=1$ and $v\cdot U=0$. Thus there are at most $s+1$ such members in $\mathcal F$. This completes Theorem 1.

Under (2), any family of size at least $2^d$ meets (1). For $k\ge3$ the containment proved above yields the bound $2^d$ in even dimension and $2^d+k+s-1$ in odd dimension. Equality forces all pair unions, and in the odd case exactly the specified number of singleton extensions. Conversely these families have property (W): only tuples all containing the unused point can have odd intersection. For any chosen $k-1$ such sets there are exactly $s$ further ones. For $k=2$, the scalar-product calculation proves the corresponding bound and all equality cases. Condition (2) ensures there are enough distinct possible extensions. Such subspaces exist, for example from the pair partitions. This proves Theorem 2.

## Related Work

Vu ([1997](https://doi.org/10.1007/BF03352996), [1999](https://doi.org/10.1007/s004939970008), [2001 revision](https://www.researchgate.net/profile/Van-Vu-2/publication/220442027_Extremal_Set_Systems_with_Weakly_Restricted_Intersections/links/55cdc56608ae502646a4b707/Extremal-Set-Systems-with-Weakly-Restricted-Intersections.pdf)) proved the sharp cardinality bounds and supplied the pair-union constructions; his Lemma 3.2.4 is the antecedent of the dimension-decrease argument. Theorem 2 of [Sudakov and Vieira (2018)](https://doi.org/10.1137/16M1100666) already gives the full nonweak classification and a stability estimate; they use rank removal (Lemma 15) and an even-atom description (Lemma 12). Their result is also in [Vieira's thesis](https://doi.org/10.3929/ethz-b-000176516), Theorem 3.1.9. Thus neither the $s=0$ classification nor the elementary pairwise classification is a new historical result here. The key additional argument is multilinear extension in the presence of the $s$ allowed completions, which forces *every* original member to respect the pairs, rather than only the even core.

[Gishboliner, Sudakov and Tomon (2022)](https://doi.org/10.19086/da.38586), Theorem 1, establish atomic structure and stability for families whose intersections of $k$ distinct members are all divisible by a prescribed modulus, for a suitable $k$. [Szabó and Vu (2005)](https://doi.org/10.1007/s00373-005-0609-0) study ordinary higher-order intersection bounds. Neither hypothesis allows the local exceptions in (W). The recent work of [Dong, Ouyang and Wei (2026)](https://arxiv.org/abs/2606.11139v2), Theorem 3, concerns prescribed parities of all intersections of each order. The supersaturation and stability results of [Han, Zhang and Zhao (2026)](https://arxiv.org/abs/2608.16321v1) and the constructions of [Niu, Hang and Cao (2026)](https://arxiv.org/abs/2607.20812v1) concern the total number of odd *pairs*. The weak multi-intersection condition studied here is local and of arbitrary fixed order. The new claim is restricted to that residual of Question 4, in its stated asymptotic range.

## AI Usage

OpenAI Dot developed the dense-core multilinear argument, checked the original question and the related literature, and drafted the proof.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original question, the rank-removal and multilinear arguments, both parity cases, the pairwise case, the sufficient threshold, and the related literature.

## References

1. Van H. Vu. Extremal set systems with weakly restricted intersections. *Combinatorica* 19(4), 567–587 (1999). [DOI:10.1007/s004939970008](https://doi.org/10.1007/s004939970008).
2. Van H. Vu. [Extremal set systems with weakly restricted intersections](https://www.researchgate.net/profile/Van-Vu-2/publication/220442027_Extremal_Set_Systems_with_Weakly_Restricted_Intersections/links/55cdc56608ae502646a4b707/Extremal-Set-Systems-with-Weakly-Restricted-Intersections.pdf). Author revision, September 2001.
3. Van H. Vu. Extremal systems with upper-bounded odd intersections. *Graphs and Combinatorics* 13(2), 197–208 (1997). [DOI:10.1007/BF03352996](https://doi.org/10.1007/BF03352996).
4. Benny Sudakov and Pedro Vieira. Two remarks on eventown and oddtown problems. *SIAM Journal on Discrete Mathematics* 32(1), 280–295 (2018). [DOI:10.1137/16M1100666](https://doi.org/10.1137/16M1100666); [arXiv:1610.07907v1](https://arxiv.org/abs/1610.07907v1).
5. Pedro Vieira. *Problems on Random Graphs and Set Systems*. ETH Zurich, doctoral thesis (2017). [DOI:10.3929/ethz-b-000176516](https://doi.org/10.3929/ethz-b-000176516).
6. Tibor Szabó and Van H. Vu. Exact $k$-wise intersection theorems. *Graphs and Combinatorics* 21(2), 247–261 (2005). [DOI:10.1007/s00373-005-0609-0](https://doi.org/10.1007/s00373-005-0609-0).
7. Lior Gishboliner, Benny Sudakov and István Tomon. Small doubling, atomic structure and $\ell$-divisible set families. *Discrete Analysis* 2022:11 (2022). [DOI:10.19086/da.38586](https://doi.org/10.19086/da.38586); [arXiv:2103.16479v3](https://arxiv.org/abs/2103.16479v3).
8. Zichao Dong, Minghui Ouyang and Lan Wei. Sharp bounds on $k$-wise generalizations of oddtowns and eventowns (2026). [arXiv:2606.11139v2](https://arxiv.org/abs/2606.11139v2).
9. Zicheng Han, Xiande Zhang and Yuhao Zhao. Supersaturation for eventown via generator switching (2026). [arXiv:2608.16321v1](https://arxiv.org/abs/2608.16321v1).
10. Xiaolei Niu, Yinghui Hang and Haitao Cao. Constructions for supersaturation of eventown problems (2026). [arXiv:2607.20812v1](https://arxiv.org/abs/2607.20812v1).
