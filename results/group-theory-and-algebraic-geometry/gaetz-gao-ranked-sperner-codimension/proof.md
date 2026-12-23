# Original question

For a complex reflection group $W$ acting on $V$, write $c(w)=\operatorname{codim}_V\operatorname{Fix}(w)$ and let $\ell(w)$ be the shortest length of a factorization into reflections. The codimension order $C(W)$ is defined by $u\le v$ if $c(u)+c(u^{-1}v)=c(v)$; the prefix order $P(W)$ uses $\ell$ instead. Gaetz and Gao ask:

> Is there a complex reflection group $W$ such that $C(W)\ne P(W)$, but $C(W)$ is ranked and Sperner? *Question 4.2, (Gaetz and Gao 2020, 798); 2019 preprint.*

Here a rank function increases by one along every cover. In particular, ranked does not require that all maximal elements have the same rank, as the authors note in their discussion of graded posets. The question permits direct products.



**Theorem 1**. *The group $G(4,2,2)\times A_1$ answers Question 4.2 affirmatively. Its codimension rank sizes are $(1,9,15,7)$ and its width is 15. More generally, for $1<p<m$, $p\mid m$, and $d=m/p$, the group $G(m,p,2)\times A_1$ is an example of width $2md-1$. There is no example of order less than 32, and any example of order 32 is equivalent to $G(4,2,2)\times A_1$ after removing its fixed subspace.*



# The direct product construction

Let $X$ be ranked of height two with a unique rank-zero element and some three-element chain. Write $C_2$ for the two-element chain, ranked 0 and 1. Partition $X$ into one three-element chain and the remaining singletons. In $X\times C_2$ the first part gives a $3\times2$ grid of width two with exactly two elements of total rank 2. Each singleton part gives a chain meeting total rank 2 once, since the only rank-zero element was used in the three-element chain. The sum of these separate width bounds is $|X|-1$, exactly the size of total rank 2. Hence the product is Sperner.

Take $X=C(G(4,2,2))$. Its ranks have sizes $(1,8,7)$ and its orders differ by (Gaetz and Gao 2020, Propositions 2.1 and 4.1). A three-element chain is $I<\operatorname{diag}(-1,1)<-I$, as is seen by adding codimensions. Proposition 2.2 of (Gaetz and Gao 2020) identifies the codimension and prefix orders of a direct product with the respective product orders. The order of $A_1$ is $C_2$ in either case. The difference persists on the slice with second coordinate $I$, and the product construction gives width 15.

# The monomial family

An element of $G(m,p,2)$ is a diagonal or off-diagonal monomial matrix with entries powers of $\zeta=e^{2\pi i/m}$; the sum of its two exponents is $0\bmod p$. There are $2md$ elements. Reflections are the $2(d-1)$ single-coordinate nonidentity diagonals and the $m$ swaps of total exponent $0\bmod m$. Put $R=m+2(d-1)$. A codimension-two element either has a reflection below it, precisely when it is a product of two reflections, or is a maximal atom just above $I$. Thus $C(G(m,p,2))$ is ranked in either case.

All $m(d-1)$ codimension-two swaps are products of a diagonal reflection and a swap reflection. A codimension-two diagonal can arise from two diagonal reflections (both exponents nonzero multiples of $p$) or two swap reflections (both exponents nonzero and having sum zero modulo $m$). The latter alternatives overlap in $d-1$ elements, giving the number $q$ of rank-two elements and the number $a$ of exceptional atoms: $$q=m(d-1)+(d-1)^2+(m-1)-(d-1)
   =md-1+(d-1)(d-2),\qquad a=(d-1)(m-d).$$ Here $a$ follows by subtracting $1+R+q$ from $2md$. The rank sizes are $(1,R+a,q)$. The exceptional atoms together with rank two form an antichain of size $a+q$, larger than every rank because $a>0$ and $q-R=(d-1)(m+d-4)-1>0$. Thus the monomial factors alone are not Sperner. Every exceptional atom lies above a reflection in the prefix order, by using the first factor of a reduced factorization, so the two orders differ. Finally, $I<\operatorname{diag}(\zeta^p,1)<\operatorname{diag}(\zeta^p,\zeta^p)$ is a full chain, and the product argument applies.

# Minimum order

The essential representation is the restriction to a complementary space to the global fixed space. Removing the fixed space preserves all elementwise fixed-space codimensions and all reflections, so it preserves both orders. We may therefore apply the essential Shephard–Todd classification (Shephard and Todd 1954, Table VII, p. 301). Foster–Greenwood’s classification of equality of reflection length and codimension (Foster-Greenwood 2014, Theorem 6.1), together with (Gaetz and Gao 2020, Proposition 2.1), excludes Coxeter groups and $G(m,1,n)$ as unequal-order factors. For $n\ge3$ and $m\ge3$, $|G(m,p,n)|=m^n n!/p\ge54$; $m\le2$ and the rank-two case $p=m$ are covered by the equality cases. Among the remaining rank-two monomial groups, $2md\le32$ leaves only $G(4,2,2)$, $G(6,3,2)$, and $G(8,4,2)$, all excluded by the preceding antichain. Table VII, rows 4–37, lists just $G_4$ of order at most 32: row 4 has order 24, and every other exceptional order is at least 48.

To check $G_4$, write it as the binary tetrahedral group $Q_8\rtimes\langle r\rangle$, with $r^3=1$ and conjugation by $r$ cycling $i,j,k$ in the quaternion group. Its reflection representation is the natural two-dimensional quaternionic representation twisted by a nontrivial order-three scalar character (Cecotti and Del Zotto 2015, sec. 4.2.1). The reflections are exactly the eight order-three elements. In the untwisted representation their eigenvalues are the two primitive cube roots, so the twist makes exactly one equal to $1$; it does not produce a fixed vector for nonidentity elements of $Q_8$ or for the order-six elements.

Explicitly the reflection coefficients are $1,-i,-j,-k$ in the $r$ coset and $1,i,j,k$ in the $r^2$ coset. The products $r(-ir)=-jr^2$ and $(-ir)(-kr)=-r^2$, together with their cyclic variants and inverses, give all eight order-six elements. The product $r(ir^2)=j$, with cyclic variants and inverses, gives all six noncentral quaternion units. The sole remaining nonidentity nonreflection $-1$ is not a two-reflection product, since $-s^{-1}$ has order six for each order-three element $s$. Consequently $C(G_4)$ has rank sizes $(1,9,14)$, and rank two plus the atom $-1$ is a 15-element antichain, ruling out Sperner.

Finally, an unequal-order product must have an unequal-order irreducible factor, by the product formula. The least possible order of that factor is 16. Thus a reducible example has order at least $16\cdot 2=32$, and equality forces $G(4,2,2)$ and the order-two rank-one factor. This proves the claimed minimum and uniqueness.

# Related Work

The original paper provides the $G(4,2,2)$ rank profile and direct product formula; Foster–Greenwood gives the order-equality classification and identifies nonreflection atoms in monomial groups. The new step is the chain partition that aligns every product block at rank 2. Neither a statement for irreducible witnesses in higher rank nor the separate conjecture about type $D$ absolute orders is claimed.

# AI Usage

OpenAI Dot found the rank-aligned product partition, derived the monomial antichain counts and the low-order classification check, and prepared and source-checked the proof.

# AI Reviewers

An independent OpenAI review checked the exact original wording, product decomposition and rank calculation, monomial cases, and independently enumerated products in $Q_8\rtimes C_3$ to verify the exceptional atom in $G_4$.





Cecotti, Sergio, and Michele Del Zotto. 2015. “Higher S-Dualities and Shephard–Todd Groups.” *Journal of High Energy Physics* 2015 (9): 035. <https://doi.org/10.1007/JHEP09(2015)035>.





Foster-Greenwood, Briana. 2014. “Comparing Codimension and Absolute Length in Complex Reflection Groups.” *Communications in Algebra* 42 (10): 4350–65. <https://doi.org/10.1080/00927872.2013.810748>.





Gaetz, Christian, and Yibo Gao. 2020. “On the Sperner Property for the Absolute Order on Complex Reflection Groups.” *Algebraic Combinatorics* 3 (3): 791–800. <https://doi.org/10.5802/alco.114>.





Shephard, G. C., and J. A. Todd. 1954. “Finite Unitary Reflection Groups.” *Canadian Journal of Mathematics* 6: 274–304. <https://doi.org/10.4153/CJM-1954-028-3>.




