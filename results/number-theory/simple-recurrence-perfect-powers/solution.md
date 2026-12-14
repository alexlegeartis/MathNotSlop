# Perfect Powers in Simple Linear Recurrences without a Dominant Root

**Alexey Kravatskiy**  
[OpenSmallProblems](https://opensmallproblems.github.io/) · 14 December 2026

## Abstract

We determine when a simple linear recurrence over a number field takes a $d$-th power value, for any fixed $d\ge2$. The indices form an effectively computable union of finitely many arithmetic progressions and a finite set. For a nondegenerate integer recurrence with irreducible minimal characteristic polynomial of degree at least two, we give an effective bound on the indices of *all* perfect powers, allowing the exponent to vary. Neither result requires a dominant root at any place. The proof reduces both questions to the effective truncated Vojta inequality of OpenAI, using Goel's height estimate on torus hyperplanes. On a ramified cover of a torus the height of a nonconstant logarithmic pluricanonical ratio would have to grow both linearly and sublinearly along the lifted orbit.

## 1. Statements and scope

Write $\mathbb{N}=\{0,1,\ldots\}$. For a simple linear recurrence, the distinct nonzero characteristic roots $\alpha_i$ give the expression

$$
u_n=\sum_{i=1}^s c_i\alpha_i^n
$$

outside an effective finite prefix. Here the $c_i$ are algebraic, and terms with zero coefficients have been omitted. The values are in the specified number field $K$; the displayed data may lie in a finite extension. We test the prefix directly, so a possible zero characteristic root causes no difficulty. We call the recurrence nondegenerate if no quotient of distinct nonzero roots is a root of unity. All heights below are absolute logarithmic Weil heights.

**Theorem 1.** Assume the effective truncated Vojta inequality [6, Theorem A]. Given a simple recurrence as above and an integer $d\ge2$, one can compute $\{n\in\mathbb{N}:u_n\in K^d\}$, including the zeros, as a finite union of arithmetic progressions and a finite set. Here $K^d=\{a^d:a\in K\}$.

**Theorem 2.** Under the same assumption, let $(u_n)$ be a nonzero integer recurrence whose minimal characteristic polynomial over $\mathbb{Q}$ is irreducible of degree at least two. Assume nondegeneracy. All indices at which $u_n=y^d$ for $y\in\mathbb{Z}$ and $d\ge2$ form an effectively computable finite set.

Bugeaud and Kaneko [1, Theorem 1.1] proved finiteness when the characteristic polynomial is irreducible and one root has strictly largest complex absolute value. Transitivity of the Galois action then implies nondegeneracy: a pair with torsion quotient could be moved to a pair containing the dominant root. Removing the dominance hypothesis without a replacement would give a false statement: $u_{2j}=u_{2j+1}=2^j$ has irreducible characteristic polynomial $X^2-2$ and infinitely many square terms. In Theorem 1 we treat the sparse, simple case. We neither require a power at every index nor claim that one root sequence works on all indices; compare [2, Remark 1.8]. Goel's effective sparse root theorem [4, Theorem 1.2] assumes strict dominance at some place. For the index set, Theorem 1 dispenses with that assumption. We give no elementary complexity bound. Repeated roots can invalidate the progression conclusion: the square indices of $u_n=n$ are not a finite union of arithmetic progressions and a finite set.

## 2. A height gap on a cyclic subgroup

Let $L$ be a number field; it may be enlarged finitely whenever the argument calls for a geometric component. Take multiplicatively independent $\gamma_1,\ldots,\gamma_r\in L^\times$, $r\ge1$, and put $T=\mathbb{G}_m^r$ and $P_k=(\gamma_1^k,\ldots,\gamma_r^k)$. Every constant in the argument below admits an effective bound in terms of the stated data.

We use [5, Proposition 6.2], a consequence of [6, Theorem A]. For a nondegenerate vanishing sum of $s\ge3$ nonzero elements of $L$, the height of the projective vector of its terms is at most $A N^{(1)}_S+B$, where the count is normalized by $[L:\mathbb{Q}]$ and each finite prime outside $S$ at which the projective point meets the coordinate boundary contributes its log norm once. Nondegeneracy means that no proper nonempty subsum vanishes. We may enlarge the finite set $S$ of excluded places by adjusting $B$. For two terms the vector has height zero.

**Lemma 3.** Let $G(X,W)=\sum_a c_a(W)X^a$ be a nonzero Laurent polynomial in $X$ with polynomial coefficients over $L$, with no common zero among the $c_a$. If $G(P_k,w)=0$ and $w\in L$, then $k\le b_0+b_1h(w)$ for computable constants $b_0,b_1$. In particular, the indices at which $P_k$ belongs to any given proper closed subset of $T$ are effectively finite.

*Proof.* Omit zero terms and select a minimal vanishing subsum. At least two terms remain. Put all primes at which any $\gamma_j$ fails to be a unit in $S$. For its nonzero coefficients $z_a=c_a(w)$ the truncated count is at most $2\sum_a h(z_a)$: outside $S$ a contact forces some $z_a$ to have nonzero valuation, and the weighted supports of its zeros and poles each cost at most $h(z_a)$. Each height is at most $\deg(c_a)h(w)+O(1)$, with the usual explicit coefficient bound. For two exponents $a\ne b$ in the block, the ratio of their terms gives

$$
k h(\gamma^{a-b})\le h([z_j P_k^j]_j)+h(z_a)+h(z_b).
$$

The first height is over the chosen block. Apply the hyperplane estimate. Every $h(\gamma^{a-b})$ is positive by multiplicative independence and has a computable positive lower bound; take a minimum over the finite list. For the last assertion take a nonzero Laurent equation independent of $W$ and test the bounded list. A monomial never vanishes on the torus. □

## 3. Lifting a cyclic orbit

**Lemma 4.** Let $X$ be a geometrically integral closed subvariety of $T\times\mathbb{A}^1$ whose projection to $T$ is dominant and generically finite. Take a projective resolution $U\to X$ that is an isomorphism over a dense open set. If $\bar{\kappa}(U)>0$, then for a prescribed finite $S$ the indices $k$ admitting a point $(P_k,z)\in X(L)$ with $z\in\mathcal{O}_{L,S}$ are effectively bounded.

*Proof.* Choose a smooth projective compactification $Y$ of $U$ with reduced simple normal crossing boundary $D$, resolving the graph so that the projection extends to $\pi:Y\to(\mathbb{P}^1)^r$. Put $A=\pi^*\mathcal{O}(1,\ldots,1)$, which is big since $\pi$ is generically finite, and $M=K_Y+D$. With the Segre presentation, $h_A(Q)=k\sum_i h(\gamma_i)$ at every lift $Q$ of $(P_k,z)$.

We may discard the image in $T$ of any effective proper closed subset of $Y$, taking the closure and intersecting with $T$. Its dimension is less than $r$; Lemma 3 handles these indices individually. The same applies to the complement in $X$ of the isomorphism locus. Elsewhere the point has an $L$-rational lift $Q$ to $U$. Enlarge $S$ to include the nonunit primes of the $\gamma_i$, and spread out the diagram over $\mathcal{O}_{L,S}$. We retain the projective morphism $U\to X$ and the open complement $U=Y\setminus D$ of the boundary after inverting finitely many more primes. Each point $(P_k,z)$ is integral on the affine model of $X$. By properness over $X$, the lift extends into $U$ over every valuation ring outside $S$. Thus $N^{(1)}_S(D,Q)=0$. It would not suffice merely to delete the singular points of $X$ and assume good reduction there.

Since $\bar{\kappa}(U)>0$, there exist two independent global sections $s_0,s_1$ of $mM$ for some positive $m$. On the complement of the zeros of $s_0$, $f=s_1/s_0$ is nonconstant and

$$
h(f(Q))\le m h_M(Q)+C_1.
\tag{1}
$$

Here is one explicit way to fix all height presentations. Choose a very ample $H$ so positive that $B=H-M$ is globally generated and the products of $m$ sections of $H$ span $H^0(Y,mH)$. Such a choice exists by taking a high power of an embedding bundle and using surjectivity of restriction of homogeneous forms in high degree. Use $h_M=h_H-h_B$, with generating bases. For each generator $b_j$ of $B$, express $s_i b_j^m$ as a form of degree $m$ in the chosen sections of $H$. The height of their joint evaluation is $h(f(Q))+m h_B(Q)$ and is bounded by $m h_H(Q)$ plus the explicit polynomial evaluation constant. This proves (1).

Since $L(Y)$ is finite over $L(T)$, there is a nonzero relation $G(\pi,f)=0$ as in Lemma 3: clear denominators and remove the common polynomial factor of the coefficients in $W$. This division is valid because $f$ is nonconstant. Consequently $k\le b_0+b_1 h(f(Q))$. On the other hand [6, Theorem A] at degree one gives, off a computable proper closed subset,

$$
h_M(Q)\le \varepsilon k\sum_i h(\gamma_i)+C_2.
$$

Here $C_2$ includes the fixed discriminant term. Choose a positive rational $\varepsilon$ with $b_1 m\varepsilon\sum_i h(\gamma_i)<1/2$. The two inequalities bound $k$ effectively. All exceptional sets, including the zero locus of $s_0$, were covered by the dimension argument above. □

**Lemma 5.** Suppose $F\in L[X_1^{\pm1},\ldots,X_r^{\pm1}]$ has a nonunit irreducible factor over $\overline L$ of multiplicity not divisible by $d$. For each geometric component of $z^d=F(X)$ and each resolution as above, $\bar{\kappa}(U)>0$.

*Proof.* Every component dominates $T$ and is finite over it: the equation is monic in $z$ and each component has dimension $r$. The pullback of $\bigwedge_i dX_i/X_i$ gives a nonzero section of $K_Y+D$ by generic separability and logarithmic regularity. Thus $\bar{\kappa}(U)\ge0$.

Assume $\bar{\kappa}(U)=0$ and work over $\mathbb{C}$. By Kawamata's theorem [3, Theorem 1.2], the quasi-Albanese map $U\to B$ is dominant with irreducible general fibers. Its composition with a translated homomorphism $B\to T$ is the given dominant projection. Thus $r=\dim T\le\dim B\le\dim U=r$. The quasi-Albanese map is generically finite; in characteristic zero its irreducible general fibers therefore have degree one. It is birational. The surjective homomorphism between equal-dimensional semiabelian varieties is an isogeny, in particular finite étale. Now $F$ pulls back to a $d$-th power in $\mathbb{C}(B)$, because $z$ belongs to the function field of $U$. But an étale surjection preserves the multiplicity of each prime divisor along every component above it, contradicting the assumption. This argument uses only the function field of $B$, not properness of the quasi-Albanese map. □

## 4. The fixed exponent

*Proof of Theorem 1.* Work in a finite normal extension $L$ of $K$ containing the spectral data. Compute the finitely generated multiplicative group of the active nonzero roots modulo torsion, for example by factoring their principal ideals and computing the remaining relations in the unit group. Choose a basis $\eta_1,\ldots,\eta_r$ of its free part and write $\alpha_i=\zeta_i\eta^{v_i}$ with $\zeta_i$ torsion. Let $M_0$ be a multiple of all torsion orders. After setting aside the prefix, on each residue class $n=M_0 k+a$, $0\le a<M_0$, set $\gamma_j=\eta_j^{M_0}$ and

$$
u_{M_0k+a}=F_a(P_k),\qquad
 F_a(X)=\sum_i c_i\alpha_i^a X^{v_i}.
$$

Combine equal exponents, deleting zero coefficients separately on each class. The resulting list may be empty, or constant; in either case test the constant in $K$, accepting zero. If the support generates a subgroup of smaller rank, one may replace it by a basis of that subgroup and replace $\gamma$ by the corresponding monomials. Independence persists. Equivalently the original independent tuple can be retained throughout.

Factor the nonzero $F=F_a$ in the Laurent ring over $L$. In characteristic zero passage to $\overline L$ preserves multiplicities of the geometric factors. If some nonunit factor has multiplicity not divisible by $d$, apply Lemmas 4 and 5 to all geometric components, passing to a common number field. Choose $S$ making the coefficients integral and the $\gamma_j$ units outside $S$. Every root of $z^d=F(P_k)$ in $K$ is $S$-integral by monicity. Only the resulting bounded list of $k$ needs testing in the *original* field $K$.

Otherwise $F=c X^v H^d$ with $c\in L^\times$ and $H$ Laurent over $L$. For $k=dj+b$, $0\le b<d$, the complete list of possible roots is

$$
z_j=\xi\,(\gamma^v)^jH(P_{dj+b}),\qquad
 \xi^d=c(\gamma^v)^b .
$$

Test each choice of $\xi$ in a common finite normal extension of $K$. An element lies in $K$ exactly when it is fixed by every automorphism over $K$. Each difference $\sigma(z_j)-z_j$ is a simple power sum. Its zero set is computable: clear torsion by splitting $j$ into residue classes as above, combine terms, and accept an identically zero class or use Lemma 3 for a nonzero Laurent polynomial. Intersect over automorphisms and take the union over $\xi$ and the classes, always restricting to indices beyond the prefix. This also accepts all zeros of $H(P_{dj+b})$. In particular, a power in the splitting field need not be a power in $K$.

There is no step deciding the logarithmic Kodaira dimension. The factorization decides which argument to use. In the ramified case, Lemma 5 guarantees that enumeration of $m$ and pairs of independent sections terminates. The smooth resolutions, normal crossing compactifications and morphisms can be obtained by resolution in characteristic zero or by enumerating projective presentations over number fields with the indicated open charts and verifying the diagrams, smoothness, crossings and birational inverses. Global sections and their identities can similarly be certified by finite charts and polynomial identities. Bad primes are removed by clearing the denominators in the presentations and the certificates for their defining equalities, open covers and inclusions. Alternatively one can run the search for sections and the search for a Laurent factorization $F=cX^v H^d$ in parallel; at least one terminates. No claim on running time is intended. □

## 5. Allowing the exponent to vary

**Lemma 6.** Let $u_n=\sum_{i=1}^s c_i\alpha_i^n$ be nondegenerate with $s\ge2$, and $u_n\in\mathbb{Z}$. Under the same assumption there are computable $N,d_0$ such that for $n>N$ every equality $u_n=y^d$ with $y\in\mathbb{Z}$, $d\ge2$, satisfies $d\le d_0$.

*Proof.* Every nonempty subsum, including the full sum, has only effectively finitely many zeros by the argument of Lemma 3: on clearing torsion no pair of its terms coalesces. Beyond these indices, $[c_1\alpha_1^n:\cdots:c_s\alpha_s^n:-y^d]$ is nondegenerate, since a vanishing proper block containing the last coordinate would have a nonempty vanishing complement. Take $S$ containing the nonunit primes of the $c_i$ and $\alpha_i$. A coordinate contact outside $S$ lies over a rational prime dividing $y$, and the normalized truncated count is at most $\log |y|$. The estimate of [5, Proposition 6.2] yields

$$
n h(\alpha_1/\alpha_2)-h(c_1/c_2)
  \le h([c_i\alpha_i^n:-y^d])\le A\log|y|+B .
$$

Since $h(\alpha_1/\alpha_2)>0$ and $d\log|y|=\log|u_n|\le Cn+C'$ by the triangle inequality, this gives the assertion after increasing $N$. It also excludes $y=\pm1$ for all sufficiently large $n$. □

*Proof of Theorem 2.* The minimal polynomial is separable and its roots are a single Galois orbit; all their coefficients are nonzero. The exponent vectors $v_i$ in the proof of Theorem 1 are distinct by nondegeneracy. The Galois action on the group generated by the roots modulo torsion induces a transitive action on these vectors by invertible integral linear transformations. Hence every $v_i$ is a vertex of their convex hull. The property holds on every residue class because the coefficients $c_i\alpha_i^a$ are nonzero.

A Laurent polynomial supported at two or more vertices and nowhere else cannot be $cX^vH^d$ for $d\ge2$. Indeed, choose a linear functional taking distinct values on the support of $H$ and write $w_1,w_2$ for the first two vectors in increasing order. The second lowest weight in $H^d$ is attained only by taking $w_1$ exactly $d-1$ times and $w_2$ once. Its coefficient is nonzero in characteristic zero, but $(d-1)w_1+w_2$ is not a vertex of $d\,\mathrm{conv}(\operatorname{Supp} H)$, the Newton polytope of $H^d$. A monomial translation does not change this obstruction.

Thus every fixed exponent falls under the effectively finite case of Theorem 1. Lemma 6 reduces the tail to finitely many exponents. Every rational $d$-th root of an integer is integral, so we take $K=\mathbb{Q}$. On the finite prefix, $0=0^2$, $1=1^2$ and $-1=(-1)^3$ all qualify. For $|u_n|>1$ let $e$ be the greatest common divisor of the prime exponents of $|u_n|$. For a positive term one needs $e\ge2$; for a negative term, $e$ must have an odd divisor greater than one. □

## 6. An example with no dominant place

Take $E=\mathbb{Q}(i,\sqrt{-2})$ and $\theta=(2+i)(1+\sqrt{-2})$. The integer sequence

$$
u_n=\operatorname{Tr}_{E/\mathbb{Q}}(\theta^n)
$$

starts with $4,8,-12,-40,196,-152$. Its four characteristic roots are

$$
(2\pm i)(1\pm\sqrt{-2})
$$

with independent signs. At every prime above $5$, exactly one of $2+i$ and $2-i$ is a unit: their product is $5$ and their sum is $4$. The other pair consists of units there. At primes above $3$, exactly one of $1+\sqrt{-2}$ and $1-\sqrt{-2}$ is a unit, by their product $3$ and sum $2$, while $2\pm i$ are units. Thus different choices of signs give distinct roots whose quotient is not a root of unity. They are Galois conjugates, so the minimal characteristic polynomial is irreducible:

$$
X^4-8X^3+38X^2-120X+225 .
$$

At an infinite place all four absolute values are equal. Above $3$ and $5$ two roots attain the maximum absolute value; at every other finite place all four are units. Theorem 2 thus applies even though no place has a unique dominant root. The example illustrates the scope of the theorem; we do not enumerate its perfect powers here.

## AI usage

OpenAI Dot developed the reduction, checked the example and drafted this note as part of OpenSmallProblems. The mathematical inputs are cited below. The argument has not been formalized in Lean.

## References

1. Y. Bugeaud and H. Kaneko, [On perfect powers in linear recurrence sequences of integers](https://www.math.tsukuba.ac.jp/~kanekoha/Kyushu_2019.pdf), Kyushu J. Math. 73 (2019), 221–227.

2. A. Ferretti and U. Zannier, [Equations in the Hadamard ring of rational functions](https://numdam.org/item/ASNSP_2007_5_6_3_457_0.pdf), Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) 6 (2007), 457–475.

3. O. Fujino, [On quasi-Albanese maps](https://www.math.kyoto-u.ac.jp/~fujino/quasi-albanese7.pdf).

4. D. Goel, [Effective growth, Pisot $d$-th root, and sparse Hadamard quotient theorems for linear recurrence sequences](https://github.com/david44hello/paper_linear-recurrences-growth-pisot-hadamard-effective/blob/v1.02/paper/linear_recurrences_growth_pisot_hadamard_v1.02.pdf), preprint, v1.02 (2026).

5. D. Goel, [The Skolem problem is decidable in every finitely generated commutative ring](https://github.com/david44hello/paper_skolem-problem-commutative-rings/blob/a0dbd83483b171417f1c4e4d04b7af6666142bed/paper/Goel_skolem_commutative_rings.pdf), preprint, v1.04 (2026).

6. OpenAI, [Vojta's conjecture and strong Bombieri–Lang](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf), preprint, December 11, 2026.
