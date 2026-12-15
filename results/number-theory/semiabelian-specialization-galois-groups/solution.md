# Galois groups of specializations on semiabelian varieties

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

For a finite étale cover of an open subset of a semiabelian variety over a number field, we determine the Galois groups on a given finitely generated subgroup. On that subgroup, outside an effectively computable finite union of translates of proper connected subgroups, specialization retains the entire kernel of the maximal quotient that extends étale over the whole base. The surviving quotient varies periodically. We compute the exact exceptional parameters as well, by descending through finite maps and describing their rational lifts by morphisms on translates. For a dense subgroup parametrized by $\mathbb Z^s$ this gives a periodic answer with $O(N^{s-1})$ exceptions in $[-N,N]^s$. A cubic on an elliptic curve illustrates why irreducible specializations can still alternate between two Galois groups. The proof uses Kawamata's structure theorem and the effective truncated Vojta inequality from OpenAI's preprint.

## 1. The specialization theorem

Let $K$ be a number field and $G$ a semiabelian variety over $K$, thus an extension of an abelian variety by a torus, not assumed split. Fix $s\ge1$ and points $g_1,\ldots,g_s\in G(K)$. Write
$$
 \gamma(n)=\sum_{i=1}^s n_i g_i,\qquad
 \Gamma=\gamma(\mathbb Z^s).
$$
A lattice coset in $\mathbb Z^s$ is specified by an offset and a basis for a subgroup of any rank. A translate in $G$ means a geometric translate of a connected algebraic subgroup. When a translate is defined over $K$ the translation point need not belong to $G(K)$.

Let $U\subset G$ be nonempty open and let $C\to U$ be finite étale of degree $d\ge1$. With compatible geometric base points let
$$
 \theta:\pi_1(U)\twoheadrightarrow\Delta\le S_d,\qquad
 R=\theta\big(\ker(\pi_1(U)\to\pi_1(G))\big),\qquad
 p:\Delta\to B=\Delta/R .
$$
We use arithmetic étale fundamental groups, so $\Delta$ includes the action on any constant field. The map $\pi_1(U)\to\pi_1(G)$ is onto: a connected finite étale cover of the normal variety $G$ stays connected on restriction to $U$. Thus $B$ describes the maximal quotient of the monodromy which extends étale over $G$. For $g\in U(K)$ let $\Delta_g\le\Delta$ be the Galois image of the specialization. For $g\in G(K)$ write $B_g\le B$ for the image in the extended quotient. Use compatible choices up to simultaneous conjugacy, with $p(\Delta_g)=B_g$ on $U(K)$.

**Theorem 1.** The groups $\Delta,R,B$ are computable. Put $m=|B|$. The conjugacy class of $B_{\gamma(n)}$ depends only on $n\bmod m$. The set
$$
 E=\{n:\gamma(n)\notin U\}
 \ \cup\ \{n:\gamma(n)\in U,\ \Delta_{\gamma(n)}\ne p^{-1}(B_{\gamma(n)})\}
$$
is a computable finite union of lattice cosets. Each of these cosets maps into a computable proper translate in $G$. For each conjugacy class of subgroups of $\Delta$, the exact set of parameters in $U$ giving this class is a computable Boolean combination of lattice cosets.

In particular, if $\Gamma$ is Zariski dense, the members of $E$ in $[-N,N]^s$ number $O(N^{s-1})$ with computable constant. The density of each class is the proportion of residues $n\bmod m$ for which the subgroup $p^{-1}(B_{\gamma(n)})$ is in that class. For a dense cyclic group the exceptional list is finite and computable. Density here refers to boxes in the parameter lattice; the generators need not be independent.

**Corollary 2.** Let $X\to G$ be finite surjective, with $X$ integral and normal, and let $\Gamma$ be dense. If the map is ramified, the indices with a rational point in the fiber form a computable finite union of cosets of rank less than $s$. If the map has no nontrivial finite étale subcover, the fibers outside a computable finite union of lower-rank cosets are integral. Both conclusions hold simultaneously for finite lists of covers satisfying the respective assumptions.

Here a subcover means an intermediate cover over $K$; nontrivial means degree greater than one. For abelian varieties, Corvaja, Demeio, Javanpeykar, Lombardo and Zannier [1, Theorems 1.3 and 1.4] obtain a whole finite-index coset with the indicated good behavior, over the larger class of finitely generated fields of characteristic zero. We work over number fields and use [2] to describe all specializations on the étale locus, including the exceptional indices. The subgroup may lie in a nonsplit extension, not just a product. Our split-torus argument [8] gives Laurent polynomial formulas there; for a general semiabelian variety we replace these by morphisms and keep track of the whole permutation group. The pullback condition and the condition on the Galois closure are different [1, Section 4]; the calculation in Section 6 exhibits the difference.

### Rational lifts

The input for Theorem 1 is the following description of the image of a finite map. There is no dominance assumption.

**Theorem 3.** Let $\pi:X\to G$ be finite. One can compute a finite union of lattice cosets equal to
$$
 I_\pi=\{n:\gamma(n)\in\pi(X(K))\}.
$$
Each output coset admits a presentation $b+D\Lambda$, with $D\ge1$, a connected $K$-subgroup $H\subseteq G$ containing $\gamma(\Lambda)$, and a $K$-morphism
$$
 \sigma:H\longrightarrow X,\qquad
 \pi\sigma(h)=\gamma(b)+[D]h .
$$
For $n=b+D\lambda$ take the lift $\sigma(\gamma(\lambda))$. As one ranges over all presentations containing $n$, these lifts exhaust every rational point in its fiber. If $X$ is normal integral and either the map is not surjective or it is ramified, every such $H$ is proper.

If $G$ is abelian, there is also a description independent of generators. One can compute finitely many maps $V_i\to X$ over $G$, with $V_i$ geometrically integral and finite étale over a translate $W_i$, such that the images of $V_i(K)$ cover $X(K)$. For a normal integral ramified cover all $W_i$ are proper. This last assertion does not decide whether each $V_i(K)$ is nonempty. We do not require an algorithm to generate a whole Mordell-Weil group.

## 2. Descent to finite étale covers of translates

**Lemma 4.** Let $X$ be normal geometrically integral and finite over $G$. Fix a group model of $G$ outside a finite set of places. Unless $X$ is finite étale over a translate via the given map, the rational points of $X$ with integral image lie in a computable proper closed $K$-subset.

*Proof.* We give the geometric and arithmetic steps separately. Over $\mathbb C$, Kawamata [3, Theorem 27] gives a semiabelian subgroup $J\subseteq G$, a finite étale cover of $X$ and a bundle from that cover onto a normal variety $Y$ finite over $G/J$. The fiber is a finite étale cover of $J$, and
$$
 \bar\kappa(Y)=\dim Y=\bar\kappa(X)\ge0
$$
for logarithmic Kodaira dimension; see also [4, proof of Lemma 4.4]. Neither finiteness nor this theorem requires surjectivity onto $G$.

If $Y$ is a point, a connected component $V$ of the cover is finite étale over both $X$ and $J$. For $e=\deg(V/J)$ the map $[e!]$ on $J$ kills the monodromy: on the fundamental group of a connected complex commutative Lie group it induces multiplication by $e!$. The classification of finite étale covers by topological covers [5, XII, Theorem 5.1] gives a lift $J\to V$ of $[e!]$. This lift is finite étale surjective since both maps to $J$ are finite étale and $V$ is connected. The composite $J\to X\to G$ is a translation of a homomorphism by [6, Lemma 5.4.8] applied to addition. It is finite, hence is an isogeny onto a translate up to translation. It is étale onto that image in characteristic zero, so the same holds for $X$ by étale descent on the source.

Otherwise, over a finite extension $k/K$ there exist a finite étale surjection $p_0:\widetilde X\to X_k$ from a geometrically integral variety and a dominant morphism $q:\widetilde X\to Y$ with $\dim Y>0$ and $Y$ of log general type. Choose a connected covering component dominating $Y$ if needed. All these varieties are quasi-projective. For a certificate use a projective closure $\overline Y$, a projective birational resolution $\rho:Z\to\overline Y$ with $Z$ smooth projective, and a reduced geometric simple normal crossings divisor
$$
 D=(Z\setminus\rho^{-1}(Y))_{\mathrm{red}} .
$$
Require a nonzero section of $aL-H_0$ for $L=K_Z+D$, some $a>0$ and a very ample bundle $H_0$. Such data exist by resolution and bigness. Kawamata [3, p. 271] uses a proper birational resolution of a singular variety; exceptional divisors over the interior are not added to $D$.

This is an effective alternative. Compute the image, translate by a geometric point, check the subgroup laws and test étaleness over the image. If this fails, search for the data of the preceding paragraph. Use quasi-projective equations, finitely many affine charts and regular maps agreeing on overlaps. For finite maps one may give the finite algebra on each affine target chart, together with isomorphisms of the preimages to its spectra; for étale maps check local freeness and vanishing differentials. Include inverses on dense opens for birationality, the geometric boundary components and equations for the section in local trivializations. The group laws, the chart domains and gluing, dominance, smoothness, expected transversal intersections, geometric integrality and nonvanishing of the section are finite algebraic checks. With presentation sizes and degrees fixed, these are constructible conditions on coefficients by elimination, stratification by Gröbner bases and constructibility of geometric integrality. The complex data therefore specialize to $\overline K$. Enumeration over number fields terminates without an algorithm for deciding logarithmic Kodaira dimension.

Enlarge a fixed finite set $S$ of places of $k$, including all archimedean places, to spread out these charts, the finite map to $G$, the finite étale $p_0$ of degree $e$, the morphism $q$, and the projective $\rho$ with the stated complement of $D$. This is effective by clearing denominators in the presentations and identities; equality of opens can also be checked by removing the constructible images of their differences from the base. No point-dependent exclusions are made. For a rational point $x$ of $X$ as in the lemma, properness of the finite map above $G$ makes $x$ integral outside $S$. Pullback of $p_0$ along this section gives a finite étale algebra, so a lift $\widetilde x$ is integral with residue field $F/k$ of degree at most $e$ unramified outside $S$. Its image $y=q(\widetilde x)$ is integral. This means integrality in the chosen model, not membership in a single affine chart at all places.

Take a dense open $U_0\subseteq Y$ where $\rho$ is an isomorphism. For $y\in U_0$ lift to $z\in Z\setminus D$. The map $\rho^{-1}(Y)\to Y$ is proper, also on the chosen models. Its valuative criterion gives avoidance of the boundary at all places outside $S$, even if a reduction of $y$ lies outside $U_0$. This descends to $F_0=k(z)\subseteq F$ since contact would persist after extension. In the notation of [2] we have $N_S^{(1)}(D,z)=0$ and
$$
 d(F_0)=\frac{\log|\operatorname{Disc}F_0|}{[F_0:\mathbb Q]}
 \le B_0=\sum_{\ell\in\mathcal P}(1+\lfloor\log_\ell(e[k:\mathbb Q])\rfloor)\log\ell ,
$$
where $\mathcal P$ consists of the primes under $S$ and those ramified in $k$. Indeed the local different exponent for ramification index $u$ is at most $u-1+u v_\ell(u)$ by the Eisenstein derivative over the maximal unramified subfield: its nonzero terms have distinct valuations modulo $u$. Sum with the residue degrees.

For completeness we specify the height needed in Theorem A of [2]. Multiply the chosen section by a hyperplane section to get $0\ne\tau\in H^0(Z,aL)$. Take $P=bH_0$ with Veronese coordinates and $Q=P-L$ generated by sections $q_j$. For sufficiently large $b$ all $\tau q_{j_1}\cdots q_{j_a}$ are degree-$a$ forms in the Veronese coordinates by Serre vanishing for the ambient ideal. Search for generators and these identities. Off the zero divisor of $\tau$, the tuple has projective height $a h_Q$ and evaluation gives $a h_Q\le a h_P+C_0$ with $C_0$ computed from the height of the coefficient vector and the logarithm of the number of monomials. Thus $h_L=h_P-h_Q\ge-C_0/a$ there.

On $Z$ take $A=L$, the same presentations for both heights, degree bound $e$, $\varepsilon=1/2$ and an integer $C<-B_0-C_0/(2a)$, allowed since $\dim Z>0$. Outside the effective exceptional set and the zero divisor of $\tau$ the inequality gives
$$
 -C_0/(2a)\le h_L(z)/2\le d(F_0)+C<-C_0/(2a).
$$
The union of the two closed subsets has proper closed image under $\rho$ by properness and dimension. Intersect with $Y$ and add $Y\setminus U_0$. Pull back by the dominant $q$ and take the finite image under $p_0$, still proper by dimension. The union of the conjugates over a normal closure of $k/K$ descends to a computable proper closed subset of $X$ by geometric integrality. $\square$

## 3. Computing the parameters of a translate

**Lemma 5.** If $W\subset G$ is a $K$-defined translate, one can compute $\gamma^{-1}(W)$ as the empty set or one lattice coset. No rational point of $W$ is required as input.

*Proof.* Its stabilizer $H$ is obtained by subtracting any geometric point of $W$ from $W$. The result is independent of that point and is defined over $K$. The quotient $q_0:G\to Q=G/H$ exists and is semiabelian [6, Theorem 2.7.2 and Corollary 5.4.6]. The image of $W$ is one Galois-invariant geometric point $w\in Q(K)$. This does not mean $w$ has a $K$-rational lift. The quotient and $w$ can be computed: enumerate quasi-projective group presentations and homomorphisms over $K$ until a smooth surjective homomorphism with kernel $H$ is found. These requirements are checked by the group identities, Jacobian criteria, elimination and equality of closed subgroups. Such a map is the quotient by faithfully flat descent. Evaluate it at the chosen geometric point. One can likewise find a presentation
$$
 0\longrightarrow T_0\longrightarrow Q\longrightarrow A\longrightarrow 0
$$
with $T_0$ a torus and $A$ an abelian variety: include a splitting isomorphism over a finite extension for the torus, and a smooth connected projective group presentation for $A$.

It suffices to compute all integer relations among $q_0(g_1),\ldots,q_0(g_s),w$ and impose last coefficient $-1$. We give details for any list of $l$ points. Project first to $A$. Use a symmetric very ample bundle $M$, obtained by tensoring a very ample bundle with its pullback by inversion. The Néron–Tate pairing is positive definite on $A(K)\otimes_{\mathbb Z}\mathbb R$ [7, Theorem 5.4]. Its values at specified points can be approximated with certified errors, as follows.

Fix a height $h$ from generating sections of $M$. The isomorphism $[2]^*M\simeq M^4$ gives two generating tuples of $M^4$: the sections evaluated after duplication, and their fourfold products. The isomorphism can be found by enumerating local isomorphisms and checking the overlap identities. For two generating tuples $u,v$ of the same bundle, one can express each $u_i$ times each monomial of sufficiently large degree $t$ in ambient projective coordinates $X$ as
$$
 u_i X^\alpha=\sum_j v_j F_{ij\alpha}(X),\qquad |\alpha|=t,
$$
where the forms on the right have degree $t$. Indeed, twist the kernel of the surjection given by $v$ by $\mathcal O(t)$ and apply Serre vanishing, then lift the coefficients to ambient forms. Search for the identities in both directions. The height of the left tuple is $h_u+t h_X$, while the right tuple has height at most $h_v+t h_X$ plus a computable constant by local evaluation. Thus one has $|h(2P)-4h(P)|\le C_1$ with effective $C_1$. The limit of $4^{-j}h(2^jP)$ differs from its $j$th term by at most $C_1/(3\cdot4^j)$. Polarization supplies converging rational intervals for every Gram entry.

In parallel, enumerate exact integer relations on $A$ using group operations, and certify nonzero principal Gram minors by interval arithmetic. Stop when the rank of the relations found plus the size of a certified minor equals $l$, allowing the empty minor. This terminates: the Gram matrix has rank equal to the rank of the generated subgroup modulo torsion, and some principal minor of that size is positive. The relations found span the true relation lattice over $\mathbb Q$, but need not generate it integrally. Saturate their integer span in $\mathbb Z^l$ by Smith normal form. The quotient of the saturation by the span is finite; test a representative of each class by exact addition on $A$. The successful representatives together with the original relations generate the exact relation lattice on $A$.

Evaluate a basis of this lattice on the points of $Q$. These combinations belong to $T_0(K)$. After passing to the chosen splitting field, compute their exact relations in the multiplicative coordinates, by ideal factorization and unit-group algorithms in a number field. Equality is unchanged by field extension. Composing the two relation computations gives the desired lattice on $Q$, and solving for the last coefficient gives the assertion. $\square$

## 4. Proof of the rational-lift theorem

*Proof of Theorem 3.* Spread out the group laws and the given generators outside a fixed finite set of places. Every element of $\Gamma$ is then integral. We describe an induction on dimension for rational points with integral image in this model. A later enlargement of the excluded set in a step of the induction is harmless: we retain maps to the original $X$, and ultimately restrict the parameter set to the original $\gamma$.

Discard nilpotents, take the irreducible components over $K$ and normalize each. Normalization is finite here. It suffices to process the normalization and also recurse on the original closed complement of an open set of isomorphism, computed from the support of the quotient of the normalization algebra by the original one. This lower-dimensional recursion retains rational singular points that might have no rational lift to the normalization. Conversely, every point upstairs maps to a point downstairs. These operations are performed on a finite cover by affine charts, using primary decomposition and normalization of number-field algebras of finite type. An empty source gives an empty list.

A normal integral variety which is not geometrically integral has no $K$-point here: its geometric components are disjoint by geometric normality in characteristic zero and are permuted transitively. For the normal geometrically integral case, Lemma 4 either permits recursion on a proper closed subset, finite over $G$, or leaves a finite étale map $V\to W$ onto a translate. Thus we obtain a finite list of such maps together with $V\to X$ over $G$ covering all the required points. If the original normal integral map was ramified and onto, Lemma 4 forced a dimension drop before any translate was reached. For a nondominant map the same properness of the translates is immediate from the image. When $G$ is abelian, take a proper model outside finitely many places. All rational points are then integral in that model, proving the assertion independent of generators.

For $V\to W$ of degree $d_0$, write $\gamma^{-1}(W)=a+\Lambda$ by Lemma 5, skipping an empty preimage. Let $H$ be the subgroup underlying $W$, so $\gamma(\Lambda)\subset H(K)$. Put $D=d_0!$. For each representative $b$ of $a+\Lambda$ modulo $D\Lambda$ pull back along
$$
 H\longrightarrow W,\qquad h\longmapsto\gamma(b)+[D]h.
$$
As in Lemma 4 this splits the cover geometrically. Indeed a trivialization over $\mathbb C$ descends to $\overline K$ by finite presentation. The geometric components map isomorphically to $H$ and are permuted by Galois. At any $K$-point of $H$ the rational lifts are precisely the ones on fixed components. Decompose the pullback geometrically and retain every Galois-fixed component. Its inverse section followed by the maps to $V$ and $X$ gives the required $K$-morphism $\sigma$. Evaluate at $h=\gamma(\lambda)$ to cover the entire coset $b+D\Lambda$; discard this coset for this cover if there is no fixed component. This proves both directions, including rank-zero lattices. $\square$

## 5. The maximal étale quotient

*Proof of Theorem 1.* Use the finite étale scheme of ordered frames of $C$ over $U$: these are ordered $d$-tuples of distinct points of the geometric fiber. Choose a connected component $P$ over $K$. Its stabilizer under permutations of the frame identifies with $\Delta$ up to conjugacy; $P$ is a right $\Delta$-torsor. This follows by identifying the fiber of the frame scheme with $S_d$, on which arithmetic monodromy acts by left multiplication. In particular $P$ need not be geometrically connected.

For every $J\le\Delta$ let $X_J$ be the normalization of $G$ in the function field of $P/J$. This is a finite map from a normal integral variety, equal to $P/J$ over $U$. The constructions are effective: form the frame scheme by deleting the diagonals, take connected components over $K$, compute the finite invariant algebras on charts, and normalize. The transitive $\pi_1(U)$-set $\Delta/J$ extends to $G$ if and only if the kernel of $\pi_1(U)\to\pi_1(G)$ acts trivially [5, Exposé V]. Since $R$ is normal, this is equivalent to $R\subseteq J$. By uniqueness of normalization the extension condition is precisely that $X_J\to G$ be étale. Thus $R$ is computed as the intersection of all $J$ passing this finite test.

For $g\in U(K)$, the fiber of $X_J$ has a rational point if and only if $\Delta_g$ is contained in a conjugate of $J$, by the action on $\Delta/J$. Hence with $I$ as in Theorem 3 we have
$$
 E=\gamma^{-1}(G\setminus U)\ \cup\
 \bigcup_{\substack{J\le\Delta\\ R\not\subseteq J}} I_{X_J\to G}.
$$
Indeed $\Delta_g=p^{-1}(B_g)$ is equivalent to containing $R$; if containment fails one may take $J=\Delta_g$. Any extra points of the finite extensions over $G\setminus U$ are already counted. Every displayed $X_J\to G$ is ramified. Apply Theorem 3, also to the closed immersion of $G\setminus U$, obtaining the proper translates claimed. For the exact class on $U$, take all $J$ passing the rational-point test at the given parameter. Those of smallest order are precisely the conjugates of $\Delta_g$. This is a finite Boolean test on computable sets after removing the complement of $U$.

The extended $B$-torsor $X_R\to G$ is finite étale. Its geometric monodromy in the regular action of $B$ is killed by $m=|B|$. For every $c\in G(K)$ its pullback by $h\mapsto c+[m]h$ is therefore geometrically trivial, by the same fundamental group computation as in Lemma 4. This time the geometric sheets form a right $B$-set. The Galois action on that set, commuting with $B$, gives the same conjugacy class of specialization subgroup at all $K$-points of the pullback base. In particular $B_{\gamma(n)}$ can be found by computing the splitting fields and actions in the finitely many fibers above residue representatives, even when a representative is outside $U$.

If $\Gamma$ is dense, every full-rank coset maps densely, since finitely many translates of its closure cover the irreducible $G$. Hence the exceptional cosets have rank at most $s-1$. Each is in a proper affine hyperplane, contributing at most $(2N+1)^{s-1}$ indices. Counting the residue classes modulo $m$ gives the density assertion, with a computable error of the same order. $\square$

*Proof of Corollary 2.* The first part follows from Theorem 3. For the second take a nonempty open $U$ over which $X$ is finite étale and apply Theorem 1 to the restriction. If $R$ were intransitive, the set of its orbits on the $d$ sheets would be a transitive $\Delta$-set of size greater than one on which $R$ acts trivially. It therefore gives a nontrivial finite étale subcover over $G$. The intermediate map on $U$ extends over $X$ by normality, since the target is finite over $G$. Thus $R$ is transitive. Outside $E$ so is $\Delta_g$, and a finite étale algebra with transitive Galois action on its geometric points is a field. The union of finitely many exceptional lists still has the required form. $\square$

## 6. An elliptic cubic with two generic specialization groups

Consider the elliptic curve and point over $\mathbb Q$
$$
 E_0:\quad y^2=(x^2-4)(x-4/3),\qquad P=(1,1),
$$
with origin $O$ at infinity. Over $U=E_0\setminus\{O,(2,0),(-2,0)\}$ take the cubic
$$
 Z^3-3Z-x .
$$
We removed the pole and both zeros of the discriminant. This is a finite étale cubic on $U$. Its geometric monodromy is transitive: the rational map $Z\mapsto Z^3-3Z$ has degree three, so a root over $\overline{\mathbb Q}(E_0)$ would put a degree-three extension of $\overline{\mathbb Q}(x)$ inside one of degree two. The discriminant is $27(4-x^2)$, of square class $-3(x-4/3)$, since the ratio is $(3y/(x-4/3))^2$. The function $-3(x-4/3)$ has divisor $2(T)-2(O)$ for $T=(4/3,0)$. The divisor $(T)-(O)$ is not principal, since $T\ne O$ on the elliptic curve. Thus the discriminant defines a geometrically nontrivial quadratic cover which extends étale over $E_0$. In particular the geometric and arithmetic groups are both $S_3$, and $R\subseteq A_3$.

At $O$ the function $x$ has a pole of order two. At any place above it in the cubic extension of geometric function fields, with ramification index $e_0$ and normalized valuation $v$, a root satisfies $3v(Z)=-2e_0$. Hence $e_0=3$. The cover cannot itself extend étale, so $R\ne1$ and $R=A_3$. Equivalently the cubic remains geometrically irreducible after every multiplication pullback: at a point over $O$ the pole order is still two, precluding any rational function root.

The coordinates $X=9x,\ Y=27y$ give $Y^2=(X^2-324)(X-12)$. At $(9,27)$ the tangent has slope $-11/2$, so $X(2P)=97/4$. Translating to $X'=X-4$ gives the short integral model $Y^2=(X')^3-372X'+2464$. Since $X'(2P)=81/4$, Nagell-Lutz shows that $P$ is nontorsion. Its multiples are dense, and every $nP$ for $n\ne0$ lies in $U$ and avoids $T$. The quadratic character can be evaluated using $-3(x-4/3)$ at those points. It is trivial at $P$ (value $1$) and nontrivial at $2P$ (value $-49/12$). The extended quadratic cover has period two on the multiples of $P$, by the argument of Section 5, including negative multiples.

Theorem 1 now gives an effectively finite exceptional list outside which the specialized cubic is irreducible with Galois group $A_3$ for odd $n$ and $S_3$ for even $n$. We do not compute that list numerically here or assert that it is empty. The index $n=0$ is excluded from the outset because the polynomial has a pole there.

## AI Usage

OpenAI Dot developed and checked the argument and drafted this note for OpenSmallProblems. Alexey Kravatskiy directs the project and curates its results.

## References

1. P. Corvaja, J. L. Demeio, A. Javanpeykar, D. Lombardo and U. Zannier, [On the distribution of rational points on ramified covers of abelian varieties](https://doi.org/10.1112/S0010437X22007746), Compositio Math. **158** (2022), no. 11, 2109–2155.
2. OpenAI, [Vojta's conjecture and strong Bombieri–Lang](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf), preprint, 11 December 2026, [Theorem A and height conventions](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L212-L271).
3. Y. Kawamata, [Characterization of abelian varieties](https://www.numdam.org/item/CM_1981__43_2_253_0.pdf#page=20), Compositio Math. **43** (1981), no. 2, 253–276, pp. 271–272, Theorems 26–27.
4. B. Cadorel, Y. Deng and K. Yamanoi, [Hyperbolicity and fundamental groups of complex quasi-projective varieties (III): Applications](https://doi.org/10.1112/plms.70239), Proc. Lond. Math. Soc. **133** (2026), e70239. [Proof of Lemma 4.4](https://webusers.imj-prg.fr/~ya.deng/GGL3.pdf#page=13).
5. A. Grothendieck et al., [Revêtements étales et groupe fondamental (SGA 1)](https://arxiv.org/abs/math/0206203), Lecture Notes in Math. **224** (1971), Exposés V and XII. [Riemann existence theorem](https://arxiv.org/pdf/math/0206203#page=267).
6. M. Brion, [Some structure theorems for algebraic groups](https://www-fourier.univ-grenoble-alpes.fr/~mbrion/course_fin.pdf), Theorem 2.7.2, Corollary 5.4.6 and Lemma 5.4.8.
7. J. H. Silverman, [Canonical heights on abelian varieties](https://swc-math.github.io/aws/2024/2024SilvermanNotes.pdf#page=25), Arizona Winter School lecture notes, 2024, Theorem 5.4.
8. A. Kravatskiy, [Effective Hilbert irreducibility on finitely generated subgroups of a torus](https://opensmallproblems.github.io/notes/effective-hilbert-torus/), OpenSmallProblems, 15 December 2026. [Pinned source](https://github.com/alexlegeartis/OpenSmallProblems/tree/15b4200d129d8b9bde68a38dfdc457f29067af24/results/number-theory/effective-hilbert-torus).
