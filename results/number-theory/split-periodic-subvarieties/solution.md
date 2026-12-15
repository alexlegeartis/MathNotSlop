# Uniform Periods on Products of Projective Lines

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026

[PDF](note.pdf) · [LaTeX](note.tex)

**Abstract.** We prove that a uniform bound on the periods of rational points of the projective line over number fields of bounded degree is equivalent to a uniform bound on the periods of geometrically irreducible subvarieties under coordinatewise maps on products of projective lines. The bound does not depend on the degree of the subvariety. For the nonspecial factors we find a periodic point of bounded field degree on a periodic curve of arbitrary degree. Invariance of the curve then follows from invariance of its local ideal modulo all powers of the maximal ideal. A separate appendix gives the implication from the truncated Vojta inequality, following earlier work on rational points.

## 1. Two uniformity assertions

The period of a subvariety $V$ under a self-map $\Phi$ is the least positive $r$ for which $\Phi^r(V)=V$, if such an $r$ exists. Superscripts on maps denote iteration. Let $n,D$ be positive integers and $d\ge2$. Consider the following assertions for all such parameters.

* **P (points).** Over every number field $K$ of degree at most $D$, the period of a $K$-rational periodic point of $f\in K(z)$ with $2\le\deg f\le d$ is bounded by a number $P(d,D)$.
* **S (subvarieties).** Over every such $K$, let $\Phi=(f_1,\ldots,f_n)$ act coordinatewise on $(\mathbb{P}^1)^n$ with $f_i\in K(z)$ and $1\le\deg f_i\le d$. Every geometrically irreducible, closed, periodic subvariety defined over $K$ has period at most $S(n,d,D)$.

**Theorem (Uniform periods).** P and S are equivalent. To deduce S for $n,d,D$, one needs P only for map degrees at most $d$ and field degrees at most

$$
D(d+1)\max(60,4d).
$$

Assertion P concerns only the maximum period in the uniform boundedness problem of Morton and Silverman [MS](https://academic.oup.com/imrn/article-abstract/1994/2/97/681172). It assumes no bound on the number of preperiodic points. A bound on $\deg V$ and the existence of a point of $V(K)$ play no role in S.

Bell, Ghioca and Tucker [BGT, Theorems 1.1–1.2](https://arxiv.org/pdf/1712.02897) studied the same period on $(\mathbb{P}^1)^n$ for arbitrary $n$. Their local theorems work over finite extensions of $\mathbb{Q}_p$, require good reduction of the coordinate maps and a suitable local point, and give bounds depending on the local data. Here the maps and $V$ are defined over a number field and we use only its degree, with no prime prescribed. Thus S is a global analogue, not a replacement for their local theorems.

For nonspecial complex maps with dominant coordinate projections, DeMarco and Mavraki [DM, Theorem 1.2](https://arxiv.org/pdf/2610.40147) obtain bounds for relations of bounded degree. Pakovich [P2, Theorems 1.1 and 4.2](https://arxiv.org/pdf/2611.29437) removes the degree restriction on the subvariety for a fixed tuple of nonspecial maps. Our theorem lets the maps vary over bounded-degree fields. It gives no uniformity over arbitrary complex coefficients, nor does it bound preperiod lengths.

A permutation of the coordinates may be included by iterating $n!$ times, with the degree parameter then replaced by $d^{n!}$. The bound for the iterate must be multiplied by $n!$. This covers dominant endomorphisms of products of projective lines [BGT, §1](https://arxiv.org/pdf/1712.02897), not arbitrary endomorphisms of projective space.

## 2. Recovering an operator from a power

For a positive integer $E$, write $W(E)=\operatorname{lcm}\{a\ge1:\varphi(a)\le E\}$, where $\varphi$ denotes Euler's totient. Every root of unity in a number field of degree at most $E$ has order dividing $W(E)$.

**Lemma 1.** Let $T$ be an invertible operator on a finite-dimensional complex vector space. If distinct eigenvalues of $T$ have distinct $r$-th powers, $T$ is a polynomial in $T^r$. In particular any $T^r$-stable subspace is $T$-stable.

**Proof.** At each eigenvalue $\lambda^r$ of $T^r$ the power map admits a local inverse sending $\lambda^r$ to $\lambda$. Interpolate these inverse Taylor expansions to the orders of the largest Jordan blocks by the Chinese remainder theorem. The resulting polynomial applied to $T^r$ equals $T$ on every block. $\square$

**Lemma 2.** Let $F$ be a finite self-map of a smooth variety $X$ over a number field $L$ of degree at most $E$. Suppose $F(q)=q$ for $q\in X(L)$ and the eigenvalues of $dF_q$ are nonzero and in $L$. If an irreducible closed subvariety $Z$ over $\mathbb{C}$ through $q$ satisfies $F^r(Z)=Z$, then $F^{W(E)}(Z)=Z$.

**Proof.** Over $\mathbb{C}$, act by $T=(F^{W(E)})^*$ on the local ring at $q$ modulo $\mathfrak m_q^j$ for each $j\ge1$. Its eigenvalues are $W(E)$-th powers of monomials in the eigenvalues of $dF_q$, by the associated graded ring. If two such eigenvalues have equal $r$-th powers, the ratio of the underlying monomials is a root of unity in $L$, so the two eigenvalues already coincide. The image of $I_{Z,q}$ is $T^r$-stable, hence $T$-stable by Lemma 1. Krull intersection on the quotient by $I_{Z,q}$ gives $(F^{W(E)})^*I_{Z,q}\subset I_{Z,q}$. Thus a nonempty open subset of $Z$ maps into $Z$, hence all of $Z$ does. Finiteness preserves dimension, so the inclusion is equality. Smoothness is needed only for the ambient variety. $\square$

## 3. Periodic points on curves of arbitrary degree

A degree-$b$ map is **special** if $b\ge2$ and it is a Lattès map or is Möbius conjugate to $z^{\pm b}$ or $\pm T_b$ (Chebyshev). A **nonspecial** map here has degree at least two and is not special. It can be a generalized Lattès map. We recall the orbifold facts we need from [P, §§2–3](https://pakovich.github.io/inv.pdf).

An orbifold on the projective line has weights $\nu(x)\ge1$ equal to $1$ off a finite set, and Euler characteristic $\chi=2-\sum_x(1-1/\nu(x))$. Its signature lists the nonunit weights. Divisibility means pointwise divisibility of weights. Write $e_x(g)$ for local degree. For a nonconstant rational map $X$, the target weight at $y$ is the least common multiple of $e_x(X)$ over $X(x)=y$. Dividing the target weight by the local degree gives the source weight at $x$. These are the orbifolds $\mathcal O_2^X$ and $\mathcal O_1^X$. The maximal orbifold $\mathcal O_0^f$ of a nonspecial $f$ is maximal under divisibility among those satisfying

$$
\nu(f(x))=\nu(x)\gcd(e_x(f),\nu(f(x))).
$$

**Lemma 3.** Let $f$ be nonspecial of degree $b\ge2$. If $f^r\circ X=X\circ B$ is a primitive semiconjugacy of nonconstant rational maps, so $\mathbb{C}(X,B)=\mathbb{C}(z)$, then

$$
\deg X\le H(b):=\max(60,4b).
$$

**Proof.** The degree-one case is immediate. By [P, Theorems 3.1 and 2.7](https://pakovich.github.io/inv.pdf) the target ramification orbifold $\mathcal O_2^X$ divides the maximal orbifold $\mathcal O_0^{f^r}=\mathcal O_0^f$. The latter has positive Euler characteristic since $f$ is nonspecial [P, pp. 270–271](https://pakovich.github.io/inv.pdf). By the covering property of $X$ for its source and target orbifolds,

$$
\deg X\,\chi(\mathcal O_0^f)\le\deg X\,\chi(\mathcal O_2^X)
=\chi(\mathcal O_1^X)\le2 .
$$

For the unramified sphere and the three sporadic positive signatures $(2,3,3),(2,3,4),(2,3,5)$, this bounds $\deg X$ by 60. The two series left by [P, (25)](https://pakovich.github.io/inv.pdf) are $(l,l)$ and $(2,2,l)$, with $2/\chi=l,2l$ respectively.

To bound $l$, apply the weight identity above. If $l>2b$, every preimage of a point of weight $l$ has weight $>2$. For $(l,l)$ the two marked points are therefore totally invariant as a set, forcing a conjugate of a power or inverse power. For $(2,2,l)$ put the point of weight $l$ at infinity and the other two at $\pm1$. Infinity is totally invariant, so $f$ is a polynomial. Both $1,-1$ map into $\{1,-1\}$ with odd local degree, and all other preimages of that pair have even local degree. Thus

$$
f(x)^2-1=(x^2-1)h(x)^2 .
$$

With $x=(z+z^{-1})/2$, the Laurent polynomials $f(x)\pm(z-z^{-1})h(x)/2$ are inverse units interchanged by $z\mapsto z^{-1}$. They equal $c z^{\pm b}$ up to interchange, with $c=\pm1$, so $f=\pm T_b$. Both outcomes contradict nonspecialness. Hence $l\le2b$, as required. $\square$

**Lemma 4.** Suppose $C\subset(\mathbb{P}^1)^s$ is a geometrically irreducible $K$-curve periodic under $\Phi=(f_1,\ldots,f_s)$, with all coordinate projections dominant and all maps nonspecial of degrees $2$ to $d$. There is a periodic point $q\in C$ defined over an extension of $K$ of degree at most $(d+1)H(d)$ such that no coordinate of $q$ encounters a critical point in its orbit.

**Proof.** Let $\Phi^r(C)=C$. Write $X_i$ for the morphisms from the normalization $\widetilde C$ to the coordinate lines and $B$ for the lift of the return map. They are all defined over $K$, and

$$
X_i\circ B=f_i^r\circ X_i .
$$

Thus $\deg B=(\deg f_i)^r>1$. By Riemann–Hurwitz the geometric genus is at most one. Genus one would make $f_1^r$ a Lattès map via this semiconjugacy from an elliptic curve, contrary to [P, §2.3](https://pakovich.github.io/inv.pdf). Thus over $\mathbb{C}$ we identify the normalization with $\mathbb{P}^1$; we do not assume a rational parametrization over $K$.

Put $X=X_1$ and $\mathcal F=\mathbb{C}(\widetilde C)$. The fields

$$
L_m=\mathbb{C}(X)\,(B^m)^*\mathcal F
$$

form a descending chain of intermediate fields of the finite extension $\mathcal F/\mathbb{C}(X)$, so choose $m$ with $L_m=L_{m+1}$. Because $B^*L_m\subseteq L_m$, the map $\rho:\widetilde C\to Y$ associated to the intermediate field $L_m$ yields maps $B'$ and $X'$ with $\rho B=B'\rho$, $X=X'\rho$, on a rational curve $Y$. The pair $X',B'$ generates $\mathbb{C}(Y)$: pulling back their fields to $\widetilde C$ gives $\mathbb{C}(X) B^*L_m=L_{m+1}=L_m$. Thus $f_1^r X'=X'B'$ is primitive, and $\deg X'\le H(d)$ by Lemma 3. In addition, $B^m$ factors through $\rho$ since $(B^m)^*\mathcal F\subset L_m$.

Choose a noncritical fixed point $p$ of $f_1$. One exists: in coordinates with infinity not fixed, if all fixed points were critical they would be simple and the sum of the finite residues of $1/(z-f_1(z))$ would be $\deg f_1+1$, whereas the expansion at infinity gives 1. Its degree over $K$ is at most $d+1$.

The nonempty fiber $X^{-1}(p)$ is finite and stable under $B$. The subset of its periodic points is nonempty, and $B^m$ permutes it. The image of the entire fiber by $B^m$ has at most $\deg X'$ points by the factorization above. Hence the periodic subset has at most $H(d)$ elements. It is Galois-stable over $K(p)$, so any of its points $u$ satisfies $[K(p,u):K(p)]\le H(d)$; no descent of the auxiliary curve $Y$ is required.

Choose $a\ge1$ with $B^a(u)=u$ and put $q_i=X_i(u)$. Comparing local degrees in $X_i\circ B^a=f_i^{ra}\circ X_i$ at $u$ and cancelling the positive local degree of $X_i$ gives

$$
e_u(B^a)=e_{q_i}(f_i^{ra}) .
$$

For $i=1$ the right side is one. Thus every factor in every coordinate's local-degree product along this return is one. Now $q=(q_1,\ldots,q_s)$ is as claimed. $\square$

**Corollary.** Under P the period of a curve $C$ as in Lemma 4 divides $J!\,W(E)$ with $E=D(d+1)H(d)$, $J=\max(1,\lceil P(d,E)\rceil)$.

**Proof.** The map $F=\Phi^{J!}$ fixes the point of Lemma 4 and has nonzero diagonal multipliers in its field of definition. Lemma 2 applies. $\square$

## 4. Special maps and automorphisms

**Lemma 5.** A product of at most $n$ special maps of degrees $2$ to $d$ over $K$ has a uniform period bound depending only on $n,d,D$ for geometrically irreducible periodic $K$-subvarieties with dominant coordinate projections. This step does not need P.

**Proof.** Each factor lifts to a group endomorphism on $\mathbb{G}_m$ or an elliptic curve. More precisely, on the base remove the totally invariant set of two points for a power or inverse power and the point at infinity for a Chebyshev map, in the appropriate conjugate coordinates. The covering from $\mathbb{G}_m$ is the identity or $z\mapsto z+z^{-1}$ up to changes of coordinates, respectively. A negative Chebyshev sign gives $z\mapsto-z^b$, conjugate to $z^b$ by a scaling. For a Lattès map Milnor [Mi, Theorem 3.1](https://arxiv.org/abs/math/0402147) gives an elliptic curve and a quotient to $\mathbb{P}^1$ of degree $2,3,4$ or $6$. Translate the source and modify the quotient accordingly to move a fixed point of the lifting affine map to the origin. A fixed point exists since the linear part minus the identity is a nonzero elliptic endomorphism. Thus there is a commutative diagram

$$
\pi\Psi=\Phi\pi,\qquad
\pi:A=\prod_i A_i\longrightarrow U,
$$

where $U$ is the product of the indicated open sets, $\pi$ is finite flat surjective of degree at most $6^n$, and $\Psi$ is the product of isogenies of degrees $2$ to $d$.

We justify uniform field degrees for this diagram. For a fixed finite-type morphism $Z\to S$ over $\mathbb{Q}$, every nonempty geometric fiber over an $L$-point, with $L$ a number field, has a point over an extension of $L$ of uniformly bounded degree. Indeed, on each irreducible component of the closure of the image take a closed point of the generic fiber and spread it to a finite flat surjective multisection over a nonempty open subset, then use Noetherian induction on the complement. Apply this to the parameter spaces of the above diagrams over the spaces of rational maps. For the toric cases the required Möbius transformations and scalars are finite-type parameters. For the elliptic case take smooth short Weierstrass cubics with marked origin, a self-map fixing the origin of degree $b\le d$, and a map to $\mathbb{P}^1$ of degree $c\le6$ satisfying the diagram. These form finite-type parameter spaces: the graphs have Hilbert polynomials $(3+3b)t$ and $(3+c)t$ for the respective product polarizations, the morphism loci are open in the corresponding Hilbert schemes, and equality of composites and the origin constraint are algebraic conditions. The classification supplies a complex point, hence a nonempty geometric fiber. All data may therefore be taken over one extension of degree bounded in terms of $d,n$ over $K$.

For $V$ as in the lemma, $V\cap U$ is dense and periodic, since $\Phi^{-1}(U)=U$. The inverse image under $\pi$ has at most $6^n$ irreducible components, all dominating $V\cap U$ by finite flatness. An iterate preserving $V\cap U$ maps the finite set of these components into itself, since $\Psi$ is finite. Take a periodic component $Z$. Its field of definition needs at most a further factor $6^n$ in degree by Galois action. Denote the resulting number field by $L$ and a uniform bound on its absolute degree by $E_0$.

If $\Psi^r(Z)=Z$, Pink and Roessler [PR, Theorem 3.4](https://www.math.univ-toulouse.fr/~rossler/mypage/pdf-files/pr2.pdf) give $Z=a+H$, where $H$ is a connected algebraic subgroup. Indeed, all eigenvalues on $\operatorname{Lie}(A)$ have modulus larger than 1: for elliptic isogenies the modulus is the square root of the degree, and for torus powers it is the degree. No positive-dimensional invariant subquotient can carry finite-order dynamics, precisely their strictly mixed condition in characteristic zero. Since $H$ is the stabilizer of $Z$, it is defined over $L$ and satisfies $\Psi^r(H)=H$.

Write $w=W(E_0)$. By Lemma 1, $(d\Psi)^w$ preserves $\operatorname{Lie}(H)$: its eigenvalues are $w$-th powers of elements of $L$, because the isogenies act on one-dimensional $L$-factors. The subspace is stable under the $r$-th power. As connected complex algebraic subgroups are determined by their Lie algebra, $\Psi^w(H)=H$. The quotient $A/H$ is therefore acted on by the induced isogeny $R$ of $\Psi^w$. The coset of $Z$ gives a point $z\in(A/H)(L)$ fixed by $R^r$. All eigenvalues of $dR$ still have modulus larger than 1, so $R^r-1$ is an isogeny and $z$ is torsion.

One needs only the classical elliptic torsion theorem of Merel [Me](https://perso.imj-prg.fr/wp-content/uploads/merel-pub/torsion.pdf), not uniform torsion for general abelian varieties. Filter $A/H$ by the successive images of $A_1\times\cdots\times A_j$. Every successive quotient is trivial, a split one-dimensional torus or an elliptic curve over $L$, being the image of a single factor. If $M$ bounds the number of rational torsion points on each such quotient (Merel and the bound on roots of unity), then at each step the rational torsion maps to the torsion of the corresponding quotient and the kernel is the rational torsion of the previous subgroup. Thus $\#(A/H)(L)_{\mathrm{tors}}\le M^n$. The $R$-orbit of $z$ has length at most $M^n$, so the $\Psi$-period of $Z$ is at most $wM^n$. Projecting and taking closures gives the desired bound for $V$. $\square$

**Lemma 6.** For a product of degree-one maps over $K$, all periodic subvarieties have period dividing $W(2^nD)$.

**Proof.** Lift the maps to invertible $2\times2$ matrices. Over an extension of degree at most $2^n$ over $K$ all their eigenvalues split. On each space of multihomogeneous forms the eigenvalues of pullback are monomials in these eigenvalues, even for nondiagonalizable matrices, by triangularization. Lemma 1 applied to the $W(2^nD)$-th power shows it preserves each homogeneous component of the ideal of any periodic subvariety. $\square$

## 5. Proof of the theorem

**Proof of the theorem.** S gives P by taking one factor and a point. For the converse, first remove the constant coordinates of $V$. Their values are $K$-rational by Galois invariance and periodic under the corresponding maps. Apply P to the maps of degree at least two and Lemma 6 to the degree-one maps. The remaining variety dominates every coordinate. Use the geometric decomposition in [BGT, proof of Theorem 1.2](https://arxiv.org/pdf/1712.02897), and the nonspecial curve decomposition in [P2, Lemma 4.1](https://arxiv.org/pdf/2611.29437). After reordering coordinates, the variety is a product of its projections to the degree-one block, the special block and the nonspecial block. The last is itself a product of periodic curves on disjoint coordinate sets, all with dominant projections. Each block and curve is a coordinate projection of $V$, hence defined over $K$. Apply Lemmas 5 and 6 and the corollary to Lemma 4, and take the least common multiple of the bounded periods. $\square$

## Appendix. The periodic-point input from truncated Vojta

The following argument specializes the proof of Goel [G, §§3–5, Theorem 1.3](https://hexagonmath.org/pdf/2612.01670v1) to a single cycle, using Baker’s determinant method [B](https://arxiv.org/abs/math/0507484). See also the working preprint [T](https://github.com/Teruhashisama/morton-silverman-p1) and Wu and Peng [WP](https://doi.org/10.5281/zenodo.25144799). These authors treat stronger assertions about points. We include the specialization to isolate precisely the arithmetic input to the theorem.

**Proposition.** Assume the following case of the truncated Vojta inequality for every $m,D\ge1$. Then P holds, and hence so does S.

For fixed $m,D$ there is a proper closed subset $Z\subset (\mathbb{P}^1)^m$ such that off $Z$, for $t=(t_1,\ldots,t_m)$ with $F=\mathbb{Q}(t)$ of degree at most $D$ and all $t_i\notin\{0,1,\infty\}$,

$$
\tfrac12\sum_j h(t_j)\le
\frac{\log|\operatorname{Disc} F|}{[F:\mathbb{Q}]}
+\frac1{[F:\mathbb{Q}]}\sum_{w:\ \exists j,\ \bar t_j\in\{0,1,\infty\}}\log\#\kappa(w)+O_{m,D}(1).
$$

Here $h$ is the absolute logarithmic Weil height, $w$ ranges over finite places of $F$, and $\kappa(w)$ is the residue field. This is the specialization of [OAI, Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L211-L252) to the standard integral model of $(\mathbb{P}^1)^m$ over $\mathbb{Q}$, with the reduced union of the coordinate divisors at $0,1,\infty$, the archimedean set of places, degree bound $D$, $\epsilon=1/2$ and the Segre line bundle. The log canonical divisor has multidegree $(1,\ldots,1)$, so its height is the sum of the $m$ heights up to a bounded term. The count charges a place only once, even at a crossing.

**Proof.** Fix a map degree $2\le b\le d$. Suppose that periods $N\to\infty$ occur for degree-$b$ maps over fields $K$ of degrees at most $D$. Denote each entire cycle by $T$. Conjugate $f$ and $T$ by a projectivity sending an ordered triple of points of $T$ to $0,1,\infty$ for which

$$
H=\frac{1}{N}\sum_{P\in T}h(P)
$$

is minimal among all such triples. At least $N/2$ points have height at most $2H$. Since all are distinct and of absolute degree at most $D$, Northcott’s theorem implies $H\to\infty$.

**Height and bad primes.** Since $f$ permutes $T$, the average of $b h(P)+h(f(P))$ is $(b+1)H$. The $2b+1$ points with the smallest such values therefore give $2b+1$ interpolation equations with total row height $O_b(H)$. Explicitly, the unknown pair $G$ of degree-$b$ forms is constrained by $G(P)\wedge f(P)=0$. The system has rank $2b+1$: for any solution the wedge with a coprime lift of $f$ has degree $2b$ and vanishes at all chosen points. The wedge vanishes identically, so the solution is proportional to that lift. Signed maximal minors now give a homogeneous lift $F_f$ with projective coefficient height $O_b(H)$. Normalize one coefficient to 1.

The elementary estimate $|h(f(P))-b h(P)|\ll_b 1+h(F_f)$ follows from evaluation and the Bézout identities expressing $\operatorname{Res}(F_f)X_i^{2b-1}$ as combinations of the two forms with adjugate coefficients of the Sylvester matrix. Applying the lower inequality at a maximum-height point on the cycle gives $\max_{T} h(P)\ll_b H$. Write $\nu_v=\log\#\kappa(v)/[K:\mathbb{Q}]$. Declare a finite place $v$ bad if any lift coefficient is nonintegral or the resultant is not a unit. The sum of $\nu_v$ over all bad places is $O_b(H)$: charge denominator primes to coefficient heights and nonunit primes to the height of the nonzero resultant.

**Average collisions.** For distinct cycle points let $C(P,Q)$ be the sum of $\nu_v$ over good places where $P,Q$ have identical reductions. Fix $\ell\ge1$ and $s=b^\ell\le N$. With $F_f^j$ the unscaled homogeneous iterate, form the $s$ binary forms indexed by $0\le a_j<b$,

$$
B_a=\prod_{j=0}^{\ell-1} (F_{f,0}^j)^{a_j}(F_{f,1}^j)^{b-1-a_j}.
$$

They form a basis in degree $s-1$: divide by the product of the second coordinates to power $b-1$ and use independence of $1,z,\ldots,z^{b-1}$ over $K(f(z))$ inductively. For any $s$ distinct points of $T$ the determinant of the evaluation matrix $(B_a(P_i))_{i,a}$ is nonzero. At each good place choose primitive point coordinates; all iterates are then primitive and each row is primitive. The determinant is the homogeneous Vandermonde product of the pairwise wedges times an integral change-of-basis determinant, so its valuation is at least the number of colliding unordered pairs. The projective height of row $i$ is exactly $(b-1)\sum_{j<\ell} h(f^j(P_i))$. Applying the product formula to the determinant gives

$$
\sum_{i<k}C(P_i,P_k)\le
(b-1)\sum_{i=1}^s\sum_{j<\ell} h(f^j(P_i))+\log(s!).
$$

Indeed the logarithm of the product of the row sup norms divided by the absolute determinant is scaling-invariant, nonnegative at the other finite places, and at least $-\log(s!)$ at infinity. Average over all $s$-element subsets, using the fact that $f^j$ permutes $T$. We obtain

$$
\operatorname{avg}_{P\ne Q} C(P,Q)\le
\frac{s(b-1)\ell H+\log(s!)}{\binom{s}{2}}\ll_b\frac{\ell}{s}H .
$$

**Selecting cross-ratios.** Choose an ordered quadruple $A,B,C,P$ of distinct cycle points uniformly, and let $t$ be the image of $P$ by the projectivity sending $A,B,C$ to $0,1,\infty$. Then $h(t)\ll_b H$ by the cross-ratio formula; moreover $\operatorname{avg} h(t)\ge H$ by our minimizing normalization. Write $G(t)$ for the sum of $\nu_v$ over good places where $t$ meets $0,1,\infty$. Such a place has a collision in at least one of the six pairs of the quadruple. For a fixed sufficiently large $\ell=\ell(b,D)$ we therefore have

$$
\operatorname{avg}(\tfrac12 h(t)-D G(t))\ge \tfrac38 H .
$$

The upper bound $O_b(H)$ gives a fixed positive fraction with $\tfrac12 h(t)-D G(t)\ge H/4$. Fixing one suitable triple of anchors gives a set $U$ of such $t$ with $\#U\gg_b N$ by injectivity in $P$.

**Paying the fixed costs once.** For every tuple in $U^m$, its field $F$ is generated by at most $D$ entries, by greedily adjoining entries increasing the field degree. Hence its normalized log discriminant is $O_{b,D}(H)$ independently of $m$. To see this, take an integer linear combination of these generators separating the at most $D$ embeddings, with coefficients bounded by $D^2$ by avoiding the finitely many hyperplanes on the integer grid $[0,D^2]^D$. The primitive element has height $O_{b,D}(H)$. Multiplication by the leading coefficient of its primitive integral minimal polynomial makes it integral and still of height $O_{b,D}(H)$ by the coefficient bound from Mahler measure. The discriminant of its power basis bounds the field discriminant.

Each finite contact place of $F\subseteq K$ has some extension in $K$ at which the same contact holds. Its normalized weight is at most $D$ times that of the extension, using $[K:\mathbb{Q}]\le D$. Different places of $F$ give distinct places of $K$. Thus the whole contact sum is at most

$$
D\left(\sum_{v\ {\rm bad}}\nu_v+\sum_{j=1}^m G(t_j)\right).
$$

There is a tuple in $U^m$ outside $Z$ once $N$ is sufficiently large for fixed $m$: a fixed nonzero polynomial vanishing on $Z$ in the affine chart cannot vanish on a grid larger than its degree in each coordinate. Applying the assumed inequality gives

$$
mH/4 \ \le\ \sum_j\bigl(\tfrac12h(t_j)-D G(t_j)\bigr)
\ \le\ C(b,D) H+O_{m,D}(1).
$$

The coefficient $C(b,D)$ is independent of $m$. Choose $m>4C(b,D)$, then let $N\to\infty$. This contradiction proves the proposition. $\square$

**Effectivity.** The contradiction uses only existence of the Vojta constant and exceptional set. To extract a numerical period bound by this route one needs bounds for that constant and for the degree of a nonzero equation vanishing on the exceptional set in the affine chart, as well as explicit constants in the elementary estimates. Northcott’s step can then be made quantitative by counting minimal polynomials of bounded degree and height. We give no numerical bound here.

## Acknowledgment

OpenAI Dot developed the reduction and assisted in checking the arguments and preparing this note. The appendix follows the cited work on periodic and preperiodic points. Its use of Theorem A is separate from the equivalence proved in Sections 1–5.

## References

* **MS.** P. Morton and J. H. Silverman. [Rational periodic points of rational functions](https://academic.oup.com/imrn/article-abstract/1994/2/97/681172). Int. Math. Res. Not. 1994, no. 2, 97–110.
* **BGT.** J. P. Bell, D. Ghioca and T. J. Tucker. [Bounding periods of subvarieties of $(\mathbf P^1)^n$](https://arxiv.org/pdf/1712.02897). Math. Res. Lett. 26 (2019), 949–971. Preprint first posted in 2017.
* **DM.** L. DeMarco and N. M. Mavraki. [Dynamical relations on $\mathbf P^1$, higher bifurcations, and arithmetic bigness](https://arxiv.org/pdf/2610.40147). arXiv:2610.40147 (2026).
* **P.** F. Pakovich. [Invariant curves for endomorphisms of $\mathbf P^1\times\mathbf P^1$](https://pakovich.github.io/inv.pdf). Math. Ann. 385 (2023), 259–307.
* **P2.** F. Pakovich. [Bounds on periods of curves for split rational maps](https://arxiv.org/pdf/2611.29437). arXiv:2611.29437 (2026).
* **Mi.** J. Milnor. [On Lattès maps](https://arxiv.org/abs/math/0402147). in Dynamics on the Riemann Sphere, European Mathematical Society (2006), 9–43.
* **PR.** R. Pink and D. Roessler. [On $\psi$-invariant subvarieties of semiabelian varieties and the Manin–Mumford conjecture](https://www.math.univ-toulouse.fr/~rossler/mypage/pdf-files/pr2.pdf). J. Algebraic Geom. 13 (2004), 771–798.
* **Me.** L. Merel. [Bornes pour la torsion des courbes elliptiques sur les corps de nombres](https://perso.imj-prg.fr/wp-content/uploads/merel-pub/torsion.pdf). Invent. Math. 124 (1996), 437–449.
* **B.** M. Baker. [A lower bound for average values of dynamical Green’s functions](https://arxiv.org/abs/math/0507484). Math. Res. Lett. 13 (2006), 245–257.
* **T.** Teruhashisama (repository). [Uniform small points for rational maps under truncated Vojta](https://github.com/Teruhashisama/morton-silverman-p1). working preprint, December 2026.
* **WP.** P. Wu and Q. Peng. [Effective Morton–Silverman bounds from Vojta’s conjecture and a direct quantitative proof of local dynamical separation](https://doi.org/10.5281/zenodo.25144799). Zenodo 25144799, version 1.1.0, December 2026.
* **G.** D. Goel. [The uniform dynamical S-unit conjecture holds with linear bounds; dynamical Lang captures minimal resultants](https://hexagonmath.org/pdf/2612.01670v1). Hexagon 2612.01670v1, December 13, 2026.
* **OAI.** OpenAI. [Vojta’s conjecture and strong Bombieri–Lang](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L211-L252). preprint, December 11, 2026, commit 0a7d702, Theorem A.
