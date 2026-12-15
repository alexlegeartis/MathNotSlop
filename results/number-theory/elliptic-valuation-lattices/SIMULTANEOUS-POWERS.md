# Simultaneous power tests on elliptic orbits over number fields

**Alexey Kravatskiy · Version 1.0 · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

We extend the rational-function part of the valuation-lattice theorem to number fields. On each member of a finite computable partition, one homomorphism to a finitely generated abelian group tests all multiplicative relations and all power conditions, simultaneously in the product exponents and in the power. A separate criterion characterizes products integral outside a prescribed finite set of primes. Over the rationals we show why mixing functions with positive denominators can destroy periodicity even for squares. The proof uses the good-prime lemma of the companion note and classical Weil reciprocity.

## 1. One partition for all exponents

Let $K$ be a number field. For $1\le i\le t$ fix elliptic curves $E_i/K$, rational functions $f_i\in K(E_i)^\times$ and points $Q_i,P_{ij}\in E_i(K)$. For each $i$ the supplied $P_{ij}$ are independent modulo torsion. Write
$$
 a_i=f_i\!\left(Q_i+\sum_{j=1}^{r_i} n_{ij}P_{ij}\right),\qquad
 \mathbf a^\lambda=\prod_{i=1}^t a_i^{\lambda_i},
 \qquad \lambda\in\mathbb Z^t .
$$
The valid tuples $\mathbf n\in\prod_i\mathbb Z^{r_i}$ omit zeros and poles. Fix a finite set $S_0$ of finite places of $K$, possibly empty.

**Theorem 1.** There is a computable finite partition of the valid tuples into Boolean combinations of lattice cosets. On each part we can compute a finitely generated abelian group $M$ and a homomorphism $\Psi:\mathbb Z^t\to M$ such that, for every $\lambda$ and every $m\ge2$,
$$
 \mathbf a^\lambda=1\iff\Psi(\lambda)=0,\qquad
 \mathbf a^\lambda\in(K^\times)^m\iff\Psi(\lambda)\in mM .
$$
On that same part, for each $\lambda$ either $\mathbf a^\lambda$ is never integral outside $S_0$ or it is a single computable $S_0$-integer throughout. These alternatives are decidable. In particular, a fixed product has only finitely many nonzero $S_0$-integral values.

Silverman [5] and Goel [6] study the elliptic gcd estimates underlying the good-prime argument; Goel [7] also studies integral points and Campana points. Our use of these ideas concerns products with variable signed exponents. For fixed $\lambda,m$ the cover $z^m=\mathbf a^\lambda$ already gives a specialization test by [3, Theorem 1]. Here neither exponent is fixed when constructing the partition. Valuations alone do not suffice: a unit need not be a power. We retain the unit and torsion information by using one representative per residue class.

## 2. The good-prime lattice over the ground field

Use [1, Lemma 2 and Section 3] with the height estimates there, which are stated over number fields and use [2, Theorem A]. We recall exactly how the reduction works over $K$. On each resulting part some entries are constant. The remaining indices come in blocks $B$, each with an elliptic curve $G_B/K$, an injective homomorphism $R_B:\mathbb Z^{b_B}\to G_B(K)$ of positive rank, and a common point $X_B=R_B(\mathbf k_B)$. Each entry in $B$ has the form $g_i(X_B)$ for a rational function $g_i$ over $K$ obtained by composing $f_i$ with a translated isogeny. For each geometric point $U$ in the combined support on $G_B$ form the row
$$
 d_{B,U}=(\operatorname{ord}_U g_i)_{i\in B},
 \qquad W=\sum_{B,U}\mathbb Z d_{B,U}\subseteq\mathbb Z^t,
$$
padding the row by zeros outside $B$.

Choose a finite extension $F/K$ splitting these supports. Enlarge $S_0$ to $S$ including the ramified primes of $F/K$, the primes appearing in constant entries and all bad primes of the models, maps and divisors as in [1, Section 3]. For $\mathfrak q\notin S$ choose any one $\mathfrak p\mid\mathfrak q$ in $F$. Since $e(\mathfrak p/\mathfrak q)=1$, the normalized integral valuations agree on $K^\times$, giving
$$
 v_{\mathfrak q}(\mathbf a)=\sum_{B,U} c_{\mathfrak p}(X_B,U)d_{B,U},
$$
where $c_{\mathfrak p}$ is the local intersection multiplicity with the section $U$. There is no sum over $\mathfrak p\mid\mathfrak q$ or factor of the residue degree. The height estimates select primes over $F$ using weights $\log\mathrm N\mathfrak p/[F:\mathbb Q]$.

Order the free blocks by decreasing parameter norm. Outside the exceptional conditions of [1, Lemma 2], each $B,U$ has a prime $\mathfrak p$ of contact order one avoiding all remaining blocks and the other supports in $B$. Indeed the simple-contact weight is bounded below by a positive constant times $\|\mathbf k_B\|^2$ for large norms, while the sum of the simultaneous-contact bounds against the smaller blocks has arbitrarily small leading coefficient. Subtracting previously recovered rows from the row at $\mathfrak q$ therefore recovers $d_{B,U}$ integrally. Thus
$$
 \sum_{\mathfrak q\notin S}\mathbb Z v_{\mathfrak q}(\mathbf a)=W . \tag{1}
$$

The exceptions fix a small block parameter or constrain two points to a translate of an elliptic subgroup. Their inverse images under the given generators are computable cosets by the relation calculation in [1, Section 3] over a field of definition. For a valid positive-rank merge the elliptic subgroup contains infinitely many $K$-rational differences and is therefore defined over $K$; the shift is given by the chosen parameter representative, also over $K$. The number of free blocks decreases. Recompute the supports and $S$ after each restriction. This gives (1) on every final part, including the constant case $W=0$.

## 3. Recovering powers of elements

**Lemma 2.** Let $G(K)$ be infinite for an elliptic curve $G/K$. Suppose $g\in K(G)^\times$ and $\operatorname{div}g=s\Delta$ for an integral divisor $\Delta$ and $s\ge1$. If $X,X'$ avoid its support and $X-X'=sT$ with $X,X',T\in G(K)$, then $g(X)/g(X')\in(K^\times)^s$.

*Proof.* Choose $Y,Z\in G(K)$ outside the same support with $Y-Z=T$. Only finitely many choices of $Z$ are forbidden. The divisor $A=[X]-[X']-s([Y]-[Z])$ has degree and group-law sum zero, hence is principal. A nonzero element $h$ of the one-dimensional space $\mathcal L(-A)$ can be chosen over $K$ and has divisor $A$ [4, III.3.5 and II.5.8]. Weil reciprocity on the disjoint supports gives
$$
 \frac{g(X)}{g(X')}=
 \left(h(\Delta)\frac{g(Y)}{g(Z)}\right)^s .
$$
Here $h(\Delta)$ is the product of evaluations with geometric multiplicities [4, II, Exercises 2.10 and 2.11]. It lies in $K^\times$ by Galois invariance. We never require $\Delta$ itself to be principal. $\square$

*Proof of Theorem 1.* Choose a unimodular integer matrix $C$ such that $WC$ has basis $s_j e_j$ for $1\le j\le r$, with positive Smith factors. Put
$$
 b_j=\prod_i a_i^{C_{ij}},\qquad
 \mu=C^{-1}\lambda,\qquad \mathbf b^\mu=\mathbf a^\lambda.
$$
For each free block the factor of $b_j$ on that block has all geometric orders divisible by $s_j$ when $j\le r$, and is constant for $j>r$. Refine each part by the residues of its parameters modulo $L=\operatorname{lcm}_{j\le r}s_j$, taking $L=1$ for the empty list. Choose one representative $\mathbf a'$ for each nonempty part, using integer linear arithmetic on the coset conditions. Within each block the difference of points is an $L$-multiple in $G_B(K)$. By Lemma 2,
$$
 b_j/b_j'\in(K^\times)^{s_j}\ (j\le r),\qquad b_j=b_j'\ (j>r).
$$
Let $\Sigma$ contain the finite primes of the representative entries and write $U_\Sigma=\mathcal O_{K,\Sigma}^\times$. Take
$$
 M=\mathbb Z^r\oplus U_\Sigma,\qquad
 \Psi(\lambda)=\big((s_j\mu_j)_{j\le r},(\mathbf a')^\lambda\big),
$$
writing the second factor multiplicatively. A presentation of this unit group, including torsion, is effective. Indeed the $S$-unit theorem gives its logarithmic rank. Enumerate units and certify nonzero logarithmic minors until that rank is attained. A bounded fundamental parallelepiped for the resulting sublattice gives an effective height bound on coset representatives. Enumerate all units up to this bound and adjoin the representative entries. Enumerating exact relations until the complementary rank is attained, saturating to find the combinations with torsion image, then testing residues modulo the number of roots of unity gives the full relation lattice.

By (1), being an $m$-th power forces $m\mid s_j\mu_j$ for every $j\le r$. Under these divisibilities the ratio to the representative product is an $m$-th power, even for negative exponents. An $m$-th root in $K$ of a $\Sigma$-unit is a $\Sigma$-unit. This gives both directions of the power test. Equality to one forces $\mu_j=0$ for $j\le r$, leaving only the constant factors, as claimed.

Finally suppose $\mathbf a^\lambda$ is integral outside $S_0$. At the isolated primes for the first block, integrality gives $d_{B,U}\cdot\lambda\ge0$ for every $U$. The sum of these pairings is zero because each function has divisor of degree zero. Every pairing therefore vanishes. Induct through the same order of blocks: contributions of earlier rows vanish, so the same reasoning applies. Thus $W\lambda=0$, which means the product is constant on every block. Conversely if $W\lambda=0$ the value at the representative decides integrality. A power in $K$ of an $S_0$-integer is of course integral outside $S_0$, and every root in $K$ of such an integer is integral there too. $\square$

## 4. Why mixed signs matter over the rationals

In [1] the sign statement excludes mixtures of rational functions and positive square-root denominators. This distinction is necessary. Let $E:y^2=x^3-25x$, $R=(-4,6)$. Since $x(2R)=1681/144$, the Nagell–Lutz theorem shows that $R$ has infinite order. For $n\ne0,\pm2$ put
$$
 A(n)=d((n-2)R)d((n+2)R)\big(x(nR)-x(2R)\big),
$$
where $d(T)>0$ is the square root of the denominator of $x(T)$ in lowest terms. Away from finitely many primes the local orders of this product are given by the divisor
$$
 [2R]+[-2R]+\operatorname{div}(x-x(2R))=2[2R]+2[-2R]-2[O].
$$
Hence each such order is even. At the remaining primes the valuations are locally constant near $4R$, where no factor vanishes or has a pole. Open subgroups form a neighborhood basis in the compact local groups, so a common even $L>6$ satisfies $v_p A(4+Lj)=v_p A(4)$ at these primes for all $j\in\mathbb Z$. Consequently $A(4+Lj)/A(4)$ is a rational square up to sign.

Every infinite arithmetic progression in $j$ gives points dense in the circle $E(\mathbb R)^0$, since any nonzero multiple of $LR$ there has infinite order. On this component $x$ takes all finite values in $[5,\infty)$ and $x(2R)>5$. Both signs occur on every progression. Thus the square predicate is not eventually periodic. It is the restriction of a mixed product to an affine line of indices, with the constant $1/A(4)$ absorbed into the function. Any finite Boolean partition by lattice cosets would restrict to an eventually periodic one.

## AI Usage

OpenAI Dot developed and checked the argument and drafted this note for OpenSmallProblems. Alexey Kravatskiy directs the project and curates its results.

## References

1. A. Kravatskiy, [Valuation lattices on products of elliptic orbits](https://opensmallproblems.github.io/notes/elliptic-valuation-lattices/), OpenSmallProblems, 15 December 2026, [Lemma 2, exact source](https://github.com/alexlegeartis/OpenSmallProblems/blob/c5f17815dd937ce6f2244aad7e1b1ac7997f1b26/results/number-theory/elliptic-valuation-lattices/solution.md?plain=1#L98-L106).
2. OpenAI, [Effective truncated Vojta inequality, Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L212-L271), 11 December 2026.
3. A. Kravatskiy, [Galois groups of specializations on semiabelian varieties](https://opensmallproblems.github.io/notes/semiabelian-specialization-galois-groups/), OpenSmallProblems, 15 December 2026, Theorem 1.
4. J. H. Silverman, [The Arithmetic of Elliptic Curves](https://doi.org/10.1007/978-0-387-09494-6), second edition, Graduate Texts in Mathematics **106**, Springer, 2009.
5. J. H. Silverman, [Generalized greatest common divisors, divisibility sequences, and Vojta's conjecture for blowups](https://arxiv.org/abs/math/0407415), Monatsh. Math. **145** (2005), 333–350.
6. D. Goel, [The elliptic Bugeaud–Corvaja–Zannier bound holds effectively](https://hexagonmath.org/pdf/2612.01095v1), Hexagon 2612.01095v1, 2026.
7. D. Goel, [Effective Campana and Faltings–Siegel bounds on abelian varieties](https://hexagonmath.org/pdf/2612.01144v1), Hexagon 2612.01144v1, 2026.
