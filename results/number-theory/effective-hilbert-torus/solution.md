# Effective Hilbert irreducibility on finitely generated subgroups of a torus

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

For a finite morphism to a split torus over a number field, we compute which elements of a given finitely generated subgroup lift to rational points. The answer in the parameter lattice is a finite union of cosets. This gives all factorization patterns of a polynomial specialized along the subgroup, with no restriction on singular fibers. Under Zannier's pullback condition and Zariski density, the bad specializations belong to a computable finite union of lower-rank cosets. The resulting bound in a box of side $2N$ in $\mathbb Z^s$ is $O(N^{s-1})$, with optimal exponent. In particular this gives the density-one conclusion of Bary-Soroker, Garzoni and Matei without GRH and proves effective finiteness in a question of Zannier about powers of $2+i$ and $2-i$. We use Kawamata's structure theorem and the effective truncated Vojta inequality from OpenAI's preprint.

## 1. Rational lifts and polynomial specialization

Let $K$ be a number field, $T=\mathbb G_m^r$, and let
$$
 \gamma:\mathbb Z^s\longrightarrow T(K),\qquad
 \gamma(n)=g_1^{n_1}\cdots g_s^{n_s}
$$
be given by the points $g_j$. We do not assume injectivity. A lattice coset means $a+\Lambda$ with $a\in\mathbb Z^s$ and $\Lambda\le\mathbb Z^s$ given by an integer basis. All algorithms use Theorem A of [5] as an external input. No running-time estimate is intended.

**Theorem 1.** For any finite morphism $\pi:X\to T$ of $K$-schemes one can compute, as a finite union of lattice cosets, the set
$$
 I_\pi=\{n\in\mathbb Z^s:\gamma(n)\in\pi(X(K))\}.
$$
More precisely, each output coset maps into a translate $W\subseteq T$ of a connected subtorus, and comes from a geometrically integral finite étale cover $V\to W$ with a $K$-morphism $V\to X$ over $T$. Neither $\pi$ nor its components need be dominant. In any affine embedding of $X$ the algorithm can give finitely many formulas on the output cosets for all the rational lifts: the coordinates are finite sums of constants times products of fixed nonzero numbers raised to integer linear forms in the coset parameters.

For the polynomial application take $s\ge1$ and
$$
 f(t,Y)=\sum_{j=0}^d a_j(t)Y^j,\qquad
 a_j\in K[t_1^{\pm1},\ldots,t_r^{\pm1}],\quad a_d\ne0,\quad d\ge1 .
$$
A specialization is bad if it drops degree or is reducible over $K$ at full degree. A zero polynomial is recorded separately, as is a nonzero constant. We use the generic version of Zannier's condition:
$$
 \text{(PB)}\qquad
 f(t_1^b,\ldots,t_r^b,Y)
 \ \text{is irreducible in }\overline K(t_1,\ldots,t_r)[Y]
 \quad\text{for every integer }b\ge1 .
$$
This concerns the equation over the function field, so a common coefficient factor is harmless. Zannier's Proposition 2.1 [1] gives a finite test on the associated degree-$d$ cover. The polynomial hypothesis of [2, Theorem 1.1] implies the condition above.

**Theorem 2.** The bad set is a computable finite union of lattice cosets. More generally, each multiset of degrees of irreducible factors, counted with multiplicity, and the zero and constant cases have computable Boolean combinations of lattice cosets as their parameter sets. Each such set has computable rational density $\rho$ and cardinality $\rho(2N+1)^s+O(N^{s-1})$ in $[-N,N]^s$, with an effective error constant. If $\gamma(\mathbb Z^s)$ is Zariski dense in $T$ and (PB) holds, every coset in the bad set has rank at most $s-1$. In particular, for $s=1$ the entire bad set can then be listed.

For $r=s$ and $\gamma(n)=(a_1^{n_1},\ldots,a_r^{n_r})$ with each $a_i$ a nonzero integer other than $\pm1$, density follows because the product of infinite subsets of the lines is Zariski dense. Thus Theorem 2 gives an effective $O(N^{r-1})$ bound for the exceptions in [2], where the density-one conclusion was obtained under GRH. We replace GRH here by Theorem A of [5]. The exponent cannot be lowered in general: $Y^2-(2-t_1)$ satisfies (PB) since $2-t_1^b$ has only simple roots, and every $n$ with $n_1=0$ is bad. Without (PB), $Y^2-t_1$ at $t_1=2^{n_1}$ gives a full-rank bad coset. Without density one can take $t_1=1$ identically in the first example.

**Corollary 3.** For every fixed number field $K$, there are effectively only finitely many pairs $(n,y)\in\mathbb Z\times K$ satisfying
$$
 y^2=(2+i)^n+(2-i)^n+1 .
$$

*Proof.* Work over $K(i)$ and then retain the roots belonging to $K$. The valuations at the two distinct Gaussian primes above $5$ show that $2+i,2-i$ are multiplicatively independent. The cyclic subgroup is Zariski dense: on its powers distinct Laurent monomials give distinct exponentials, which are linearly independent by the Vandermonde determinant. For every $b\ge1$, $1+t_1^b+t_2^b$ is nonconstant and squarefree in $t_1$ over $\overline K(t_2)$, so is not a rational square. Apply Theorem 2 to $Y^2-(1+t_1+t_2)$, and solve the finitely many quadratic equations. This includes negative $n$. $\square$

### Background

For a single multiplicative coordinate, Dèbes already proved finiteness of the exceptions via Siegel's theorem [2, after Theorem 1.1]. Zannier [1, Theorem 1] found a whole coset of good specializations over a dense cyclic group under (PB). He posed the finiteness question in Corollary 3 and outlined a conditional route through Bombieri-Lang-Vojta and Siegel in the same discussion [1, preprint pp. 4–5]. We use that example to illustrate the general algorithm, not as a new conjectural reduction. Dvornicich and Zannier [6] study torsion specializations over a cyclotomic closure. Ferretti and Zannier [7, Theorem 1.4] treat monic equations with recurrence coefficients admitting solutions at every index and produce a recurrence solution after a field extension. Here the field is fixed and one computes every exceptional index, but the parameters are multiplicative: there is no free additive parameter. For example $Y^2-n$ has a nonperiodic infinite set of integral square indices.

For closed immersions Theorem 1 is effective toric Mordell-Lang. Goel [8] gives effective results for closed subvarieties of semiabelian varieties. We need images under finite maps, including ramified ones. We prove the closed-subvariety case within the same induction, without calling a separate Mordell-Lang algorithm.

## 2. A geometric alternative

We first work with a normal geometrically integral variety $X$ finite over $T$. We call its image $W$. It is closed, and $X$ is affine. All geometric statements in this section can first be read over $\mathbb C$.

**Lemma 4.** At least one of the following alternatives can be exhibited effectively.

1. The image $W$ is a translate of a connected subtorus, and $X\to W$ is finite étale.
2. Over a computable finite extension $k/K$ there is a finite étale surjection $p:\widetilde X\to X_k$ from a geometrically integral variety and a dominant morphism $q:\widetilde X\to Y$ to an affine geometrically integral variety $Y$ of positive dimension and of log general type.

*Proof.* Kawamata [3, Theorem 27] gives a subtorus $B$ of $T$, finite étale covers of $X$ and $B$, and a normal variety $Y$ finite over $T/B$. The covering variety of $X$ is a bundle over $Y$ with fiber the cover of $B$. In particular the map to $Y$ is regular, and $Y$ is affine. The dimension assertion in the theorem is
$$
 \bar\kappa(Y)=\dim Y=\bar\kappa(X)\ge0 ;
$$
see also [4, proof of Lemma 4.4]. Thus a positive-dimensional base gives the second alternative. If necessary choose a connected component of the cover dominating $Y$; its image in $X$ is open and closed, hence all of $X$.

If $\dim Y=0$, a connected covering component of $X$ is a torus: a connected finite étale cover of a complex torus $(\mathbb C^\times)^j$ is isomorphic over the target to the isogeny specified by a finite-index sublattice of $\mathbb Z^j$. This follows from the classification of topological covers and the Riemann existence theorem for finite étale covers. A morphism from a torus to a torus is monomial up to translation, since Laurent units are monomials times scalars. Hence $W$ is a translate. After translation, the finite surjection $X\to W$ is étale by [3, Theorem 26] since $\bar\kappa(X)=0$. These statements only use surjectivity onto the image.

Here are details ensuring effectivity without an algorithm for determining $\bar\kappa$. The first alternative can be tested by computing $W$, translating by a geometric point and testing closure under multiplication and inversion. A connected closed algebraic subgroup of a torus is a subtorus. One can enumerate saturated character lattices and check the defining monomial equations until a basis for this subtorus is found. Geometric étaleness is tested on the finite algebra, for instance by local freeness and vanishing relative differentials.

If that test fails, search for the data in the second alternative. For the log general type assertion the following finite certificate suffices. Take a projective closure $\overline Y$, a smooth projective $Z$ with a projective birational morphism $\rho:Z\to\overline Y$, and require
$$
 D=(Z\setminus\rho^{-1}(Y))_{\rm red}
$$
to be a simple normal crossings divisor. Put $L=K_Z+D$.
Give an embedding of $Z$ with very ample bundle $H$ and a nonzero section of $mL-H$ for some $m>0$, in additive notation. Such data exist by resolution of singularities, the definition of $\bar\kappa$ and the bigness criterion for line bundles. In particular, Kawamata [3, p. 271] uses a proper birational resolution of a singular variety, not just its smooth locus. Exceptional divisors lying over the interior of $Y$ are not added to the boundary.

For clarity, this search can use affine equations for $\widetilde X,Y$ and the maps, projective equations for $Z$ and the graph of $\rho$, inverse maps on nonempty opens for birationality, and local representatives of the section on a finite cover trivializing the bundles. Geometric integrality, dimensions, finiteness, étaleness, dominance, smoothness, intersections of the geometric boundary components in the expected codimensions and the section identities are all finite algebraic checks. For example one can supply monic relations for finite generators, local bases for a finite étale algebra and Jacobian rank conditions on affine charts. Dominance can be checked by elimination. For fixed finite presentations these conditions are constructible in the coefficients, using stratification by Gröbner bases and the constructibility of geometric integrality in finite type families. Thus the existence of the complex data implies existence over $\overline K$ by specialization, including the chosen certificate of bigness. Enumerating number-field presentations and checking them terminates. The certificate implies that $L$ is big; there is no need to compute the exact value of $\bar\kappa$ during the search. $\square$

## 3. A computable exceptional set for the second alternative

**Lemma 5.** In the second alternative of Lemma 4 one can compute a proper closed $K$-subset $X_{\rm exc}\subsetneq X$ containing every $x\in X(K)$ with $\pi(x)\in\gamma(\mathbb Z^s)$.

*Proof.* Fix the data over $k$ in Lemma 4, writing $e$ for the degree of $p$. Enlarge a finite set $S$ of places of $k$, containing the archimedean places, so that the following hold over $\mathcal O_{k,S}$:

* the generators $g_j$ have unit coordinates, $\pi_k$ is finite and $p$ is finite étale of degree $e$;
* $q$ is a morphism, $\rho$ is projective, and the complement of the model of $D$ in the model of $Z$ is the inverse image of the model of $Y$.

These are fixed models. The exclusions are computable: clear the denominators in the equations, the identities certifying the finite and étale presentations, the chart maps and their gluing identities, and the identities for equality of the two open sets. Equivalently, the loci where these conditions fail have constructible images avoiding the generic point of the base. No place is removed according to the point under consideration.

For $x$ as in the lemma, $\pi(x)$ is an integral section of the torus outside $S$. By properness of the finite morphism $\pi_k$, $x$ is then an integral section of the model of $X_k$. Pulling $p$ back along this section gives a finite étale algebra of rank $e$ over $\mathcal O_{k,S}$. Choose a lift $\widetilde x$ at any closed point of the generic fiber. Its residue field $F$ has degree at most $e$ over $k$ and is unramified outside $S$. The lift, and hence $y=q(\widetilde x)$, are integral outside the places over $S$.

Compute a nonempty open $U\subset Y$ on which $\rho$ is an isomorphism. If $y\in U$, let $z$ be its unique lift to $Z$. Then $z$ is integral outside $S$ in the complement of $D$: use the proper map $\rho^{-1}(Y)\to Y$ at each such place of $F$. It is immaterial if $y$ reduces to a singular point outside $U$. This avoidance of $D$ also holds over $F_0=k(z)\subseteq F$, since contact with the closed boundary would persist under extension. Thus the truncated counting term of [5] is zero.

There is an explicit bound for the normalized discriminant. Let $\mathcal P$ contain the rational primes under $S$ and those ramified in $k$, and put $b=e[k:\mathbb Q]$. Then
$$
 d(F_0)=\frac{\log|\operatorname{Disc} F_0|}{[F_0:\mathbb Q]}
 \le B:=\sum_{\ell\in\mathcal P}
 (1+\lfloor\log_\ell b\rfloor)\log\ell .
$$
Indeed $F_0$ is unramified away from $\mathcal P$. For local ramification index $u$, the different exponent is at most $u-1+u v_\ell(u)$. Over the maximal unramified subextension, differentiate an Eisenstein polynomial of a uniformizer and evaluate there: the nonzero terms have pairwise distinct valuations modulo $u$, and the leading term gives the stated upper bound on their minimum. Summing with the residue degrees proves the estimate.

We detail the height presentation to avoid an unspecified additive constant. Multiply the section of $mL-H$ by a nonzero hyperplane section to obtain $0\ne\sigma\in H^0(Z,mL)$. Take $P=aH$, with its Veronese coordinates, and choose $a$ large so that $Q=P-L$ is generated by sections $q_0,\ldots,q_v$. We can also arrange that every section
$$
 \sigma q_{i_1}\cdots q_{i_m}\in H^0(Z,mP)
$$
is given by a degree-$m$ form in the Veronese coordinates: sections of $maH$ lift to ambient forms by Serre vanishing for the ideal sheaf when $a$ is large, and each degree-$ma$ monomial is a product of $m$ degree-$a$ monomials. Searching for generating sections and these identities suffices. For $z$ outside the zero divisor of $\sigma$, evaluation of the tuple of forms gives
$$
 m h_Q(z)\le m h_P(z)+C_1,\qquad
 h_L(z):=h_P(z)-h_Q(z)\ge -C_0 .
$$
In fact the common scalar from $\sigma$ drops out of the projective height, and the tuple of all products has height $m h_Q(z)$. One may take for $C_1$ the projective height of the combined coefficient vector plus the logarithm of the number of degree-$m$ monomials in the Veronese coordinates, by the local triangle inequalities. Choose any computable integer $C_0\ge C_1/m$.

Apply Theorem A of [5] to the smooth projective $Z$ over $k$ with reduced geometric normal crossings boundary $D$, the specified model, big bundle $A=L$, the same presentation for both heights, degree bound $e$ and $\varepsilon=1/2$. Since $\dim Z>0$ we may prescribe an integer $C<-B-C_0/2$. Outside its computable proper closed exceptional set and the zero divisor of $\sigma$, the theorem would imply
$$
 -C_0/2\le h_L(z)/2\le d(F_0)+C<-C_0/2 .
$$
Consequently every such $z$ lies in the union of these two proper closed subsets. Their image under $\rho$ is closed by properness and has dimension less than $\dim Y$. Intersect this image with $Y$ and add $Y\setminus U$, obtaining a proper closed subset of $Y$ containing all the points $y$.

Its inverse image under the dominant $q$ is proper in $\widetilde X$. Its image under $p$ is closed and still proper in $X_k$, since $p$ is finite surjective and $\widetilde X$ is geometrically integral. Taking the union of the conjugates over a normal closure of $k/K$ descends this to a proper closed subset $X_{\rm exc}$ of the geometrically integral $X$. All these operations can be performed by elimination and arithmetic in finite extensions of number fields. $\square$

## 4. Exact descent for rational lifts

*Proof of Theorem 1.* We induct on the dimension of the finite source. An empty scheme gives the empty list. Discard nilpotents and split into irreducible components over $K$. For each component $C$, form its normalization $\nu:C^\nu\to C$, finite over $C$ and hence over $T$. On a computable dense open of $C$ this is an isomorphism. Use the normal case on $C^\nu$, and recurse on the original closed complement in $C$, of smaller dimension. Every rational point in the open lifts uniquely. Every point obtained upstairs maps to a rational point of $C$. The extra recursion is essential: a rational singular point need not lift to a rational point of the normalization. These computations use the usual finite algorithms for primary decomposition, normalization over a number field and the support of a finite module, applied here to the quotient of the normalization algebra by the original algebra.

For a normal integral component, if it is not geometrically integral it has no $K$-point. Indeed over $\overline K$ its different components are disjoint by normality in characteristic zero and are permuted transitively by Galois. Otherwise apply Lemma 4. In its second alternative Lemma 5 permits recursion on a proper closed subset, still finite over $T$. This strict drop in dimension proves termination once the first alternative is handled. It also shows that no separate effective theorem for intersections of a subgroup with a proper subvariety is needed.

In the first alternative write $V\to W$ for the resulting finite étale cover, of degree $d$. The translate $W$ is defined over $K$, and the underlying connected subtorus $T_0$ is split. The equations of $W$ are $\chi_j(t)=c_j$ for a basis of the saturated character lattice trivial on $T_0$, with $c_j\in K^\times$ by Galois invariance. Solving $\chi_j(\gamma(n))=c_j$ simultaneously gives the empty set or one coset $a+\Lambda$. Indeed the finitely many numbers involved lie in a computable group of $S$-units of $K$, enlarging the set of places for this computation. Standard number-field algorithms for ideals and units and Smith normal form reduce the problem to linear equations and congruences over the integers.

Set $D_0=d!$. For each representative $b$ of $a+\Lambda$ modulo $D_0\Lambda$, pull the cover back along
$$
 T_0\longrightarrow W,\qquad h\longmapsto\gamma(b)h^{D_0}.
$$
Over $\mathbb C$ this cover is trivial: multiplication by $D_0$ on the fundamental group kills the permutation action on the $d$ sheets. The finite étale classification used in Lemma 4 gives the same triviality over $\overline K$; one may also descend the isomorphism by the finite-presentation argument there. Galois permutes the geometric sheets, each mapping isomorphically to $T_0$. For any $K$-point of $T_0$ the rational points above it therefore correspond exactly to the fixed sheets. Test the fiber at $h=1$ by factoring the finite étale algebra over $K$. If it has a rational point, output $b+D_0\Lambda$; otherwise discard this entire coset. This works because $\gamma(\lambda)\in T_0(K)$ for every $\lambda\in\Lambda$. It includes rank-zero lattices and zero-dimensional translates.

Each recursive source carries a morphism to the original $X$ over $T$. For each fixed sheet above, its inverse to the projection onto $T_0$ is a $K$-morphism computable from that sheet. Composing with the projection to $V$ and then to $X$ gives a morphism $\sigma_b:T_0\to X$ with
$$
 \pi\sigma_b(h)=\gamma(b)h^{D_0}.
$$
The sheets can be computed by decomposing the pullback geometrically and testing Galois invariance. For $n=b+D_0\lambda$ use $h=\gamma(\lambda)$. In coordinates on the split torus the morphism is given by Laurent polynomials, as claimed. All rational points in every fiber are covered because the induction retains all components and all singular complements, and the final step retains every fixed sheet. The formulas may list a point more than once. $\square$

## 5. Factorizations and counting

*Proof of Theorem 2.* First make the monic polynomial
$$
 F(t,Y)=Y^d+\sum_{j=0}^{d-1}a_j(t)a_d(t)^{d-1-j}Y^j .
$$
Where $a_d\ne0$ this is $a_d^{d-1} f(t,Y/a_d)$ and hence preserves all factor degrees. If $a_d=0$ and $d\ge2$, the polynomial $F$ specializes to $Y^{d-1}(Y+a_{d-1})$, which is reducible.

For an ordered list of positive degrees adding to $d$, consider the scheme over $T$ parametrizing factorizations of $F$ into monic polynomials of those degrees. It is finite over $T$. Indeed the universal multiplication map of monic polynomials corresponds to the inclusion of the symmetric functions in $d$ formal roots into the ring of functions symmetric in each of the indicated blocks. Both are polynomial rings on their respective elementary symmetric functions. Each root is integral over the first ring, hence so is each generator of the second; this is a finite extension. Base change along the coefficient map of $F$ proves finiteness. The argument also covers repeated roots and singular fibers.

Theorem 1 therefore computes all indices admitting any prescribed monic factorization over $K$. If $d\ge2$, the union over the two-part lists $(j,d-j)$, $1\le j<d$, is the entire bad set, including every degree drop. For $d=1$ the bad set is the preimage of the closed locus $a_1=0$, again by Theorem 1. In particular for a monic polynomial, applying the formula part of Theorem 1 to its zero scheme gives all its $K$-roots along the subgroup.

For the finer classification, separate the actual degrees using Boolean combinations of the conditions $a_j=0$. The simultaneous vanishing of all coefficients means the zero polynomial, and vanishing precisely above degree zero with $a_0\ne0$ gives a nonzero constant. At any positive actual degree repeat the construction on the truncation at that degree and intersect with its degree locus. The longest attainable lists, up to order, are exactly the degrees of the irreducible factors with their multiplicities: otherwise a reducible factor could be split again. Unique factorization and the finitely many possible lists give the claimed Boolean description.

To compute a density, intersect lattice cosets by integer linear algebra and use inclusion-exclusion. Each coset of rank less than $s$ lies in a proper affine hyperplane with integer normal. Fixing the other $s-1$ coordinates leaves at most one value of a coordinate with nonzero coefficient. Thus the box contains at most $(2N+1)^{s-1}$ points of this coset. A full-rank coset is a union of residue classes modulo its index in $\mathbb Z^s$. Counting one coordinate at a time gives rational density and the stated effective error term.

Finally suppose the image of $\gamma$ is dense and (PB) holds. The image of every full-rank coset is dense, since finitely many translates of its closure cover the irreducible torus. For $d=1$ this excludes a full-rank bad coset by $a_1\ne0$. For $d\ge2$ such an output coset would, by Theorem 1, give a finite étale cover $V\to T$ of some degree $D$ mapping over $T$ to one of the two-factor schemes, because its translate $W$ must be all of $T$. Pull back by the power map $[D!]$. The cover becomes trivial over $\overline K$ by the same monodromy argument as in Section 4. A geometric sheet, evaluated at the generic point, factors $F(t^{D!},Y)$ over $\overline K(t)$. Undoing the change of variable gives a factorization of $f(t^{D!},Y)$, contrary to (PB). This excludes every full-rank output coset, and the counting bound excludes any other full-rank coset in their union. $\square$

## AI Usage

OpenAI Dot developed and checked the argument and drafted this note for OpenSmallProblems. Alexey Kravatskiy directs the project and curates its results.

## References

1. U. Zannier, [Hilbert irreducibility above algebraic groups](https://doi.org/10.1215/00127094-2010-027), Duke Math. J. **153** (2010), no. 2, 397–425. [Example and discussion](https://arxiv.org/pdf/1001.3079#page=4).
2. L. Bary-Soroker, D. Garzoni and V. Matei, [On the irreducibility of $f(2^n,3^m,X)$ and other such polynomials](https://doi.org/10.1007/s00209-025-03717-7), Math. Z. **310** (2025), article 11.
3. Y. Kawamata, [Characterization of abelian varieties](https://www.numdam.org/item/CM_1981__43_2_253_0.pdf#page=20), Compositio Math. **43** (1981), no. 2, 253–276, pp. 271–272, Theorems 26–27.
4. B. Cadorel, Y. Deng and K. Yamanoi, [Hyperbolicity and fundamental groups of complex quasi-projective varieties (III): Applications](https://doi.org/10.1112/plms.70239), Proc. Lond. Math. Soc. **133** (2026), e70239. [Proof of Lemma 4.4](https://webusers.imj-prg.fr/~ya.deng/GGL3.pdf#page=13).
5. OpenAI, [Vojta's conjecture and strong Bombieri–Lang](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf), preprint, 11 December 2026, [Theorem A and height conventions](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L212-L271).
6. R. Dvornicich and U. Zannier, [Cyclotomic Diophantine problems (Hilbert irreducibility and invariant sets for polynomial maps)](https://doi.org/10.1215/S0012-7094-07-13934-6), Duke Math. J. **139** (2007), 527–554.
7. A. Ferretti and U. Zannier, [Equations in the Hadamard ring of rational functions](https://www.numdam.org/item/ASNSP_2007_5_6_3_457_0.pdf#page=4), Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) **6** (2007), no. 3, 457–475.
8. D. Goel, [The Skolem Problem Is Decidable in Every Finitely Generated Commutative Ring](https://hexagonmath.org/pdf/2612.01979v1), preprint, 13 December 2026.
