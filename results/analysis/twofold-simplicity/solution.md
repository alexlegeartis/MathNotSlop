# Twofold Simplicity Implies Simplicity for Transformations

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026

## Abstract

We reduce the twofold simplicity question of del Junco and Rudolph for a single transformation to the ordered-array argument in OpenAI's preprint on multiple mixing. A hypothetical pairwise independent joining gives a finite expansion on graphs of powers of the transformation. Positivity forces one of the resulting sequences of centralizer elements to have convergent conjugations on a subgroup of finite index. We pass to a compact normal quotient and take differences of carefully chosen pairs of terms. The resulting four maps in each row commute with all maps in every other row, even though the original centralizer need not be abelian.

## 1. The question and the reduction

Let $T$ be an invertible ergodic probability-preserving transformation of a standard probability space $(X,\mu)$. Write $\Gamma=C(T)$ for its centralizer in the group of measure-preserving automorphisms, with the usual Polish topology of strong convergence on $L^2$. All assertions about maps and factors are modulo null sets. A self-joining of order $r$ is a $T^{\times r}$-invariant probability with marginals $\mu$. We call $T$ twofold simple if each ergodic self-joining of order two is either product or the law of $(x,Ax)$ with $A\in\Gamma$. Simplicity of all orders means that each ergodic finite self-joining is a product of graph joinings on blocks of coordinates. Within one block all coordinates are images of a single point by elements of $\Gamma$.

**Theorem 1.** A twofold simple transformation is simple of all orders. In particular, twofold minimal self-joinings imply minimal self-joinings of all orders.

This addresses the question in [1, p. 552] for $\mathbb Z$-actions. For minimal self-joinings, where all graph maps are powers, the mixing case already follows by combining Ryzhikov's multiple-mixing criterion [6, Theorem 4.1] with [4]; Lemma 3 below also recovers mixing under the hypothetical obstruction. Here we treat an arbitrary centralizer. We do not assert that every weakly mixing transformation of zero entropy has only product pairwise independent joinings.

We use the theorem of Glasner, Host and Rudolph [2] that for a weakly mixing transformation threefold simplicity implies simplicity of every order. Thus in the weakly mixing case it suffices to rule out an ergodic nonproduct self-joining of three copies whose pairs are independent. Indeed, if a pair is a graph, the triple is determined by a twofold joining. We call a joining of the exceptional kind a *proper triple*.

Our other principal input is the contradiction from ordered arrays in [4, §§3–7]. It is important that we use the argument there, not just the statement about powers of one map. We isolate the needed consequence at the end of the proof. Our starting point is Ryzhikov's construction of induced joinings [5], where simplicity also follows in the presence of uncountably many weakly mixing automorphisms in the centralizer. Instead of identifying their components with translates by powers of $T$, we retain the full centralizer and extract a commuting family on a factor.

## 2. Graph components and active subspaces

We record the compact-factor argument of Veech and del Junco–Rudolph in the form used below. If $\mathcal F$ is a nontrivial $T$-factor, its pointwise fixer $K$ in $\Gamma$ is compact and $\mathcal F$ is exactly the $K$-invariant factor. Indeed, in the relatively independent square over $\mathcal F$ the two factor coordinates agree. Thus product has no weight, and the ergodic decomposition is supported on graphs of $K$. Here a pointwise fixer preserves each event of the factor modulo null sets. The group $K$ is closed and its action on the second coordinate preserves the relative square. Uniqueness of the decomposition gives a left-invariant probability on $K$, whence compactness. Averaging graph operators now identifies conditional expectation onto $\mathcal F$ with the Haar projection. Here and below the graph parameter is measurable: the graph map is an injective Borel map between standard Borel spaces. To see the compactness assertion directly, a compact set of measure greater than $1/2$ meets each of its translates.

If $T$ is not weakly mixing, its nontrivial Kronecker factor is a rotation of a compact metrizable abelian group. Every element of $\Gamma$ induces a translation there. Conversely every translation lifts: lift its graph by relatively independent conditional measures on the two fibres and take an ergodic component. The projected graph is ergodic, so this component must itself be a graph. The resulting continuous homomorphism of $\Gamma$ onto the rotation group has compact kernel by the preceding paragraph. It is open by the open mapping theorem for Polish groups. Thus $\Gamma$ is compact: from a sequence with convergent images one can correct by elements tending to the identity to obtain a sequence in a fixed kernel coset. The powers of $T$ are precompact, so $T$ itself is a compact rotation. Coordinate differences are constant in each ergodic joining, as required.

Suppose henceforth that $T$ is weakly mixing, twofold simple and has a proper triple. Its space is nonatomic. We work with complex Hilbert spaces and write $H=L^2_0(X)$ for the functions of integral zero.

**Lemma 2.** Let $\lambda$ be an ergodic joining of $x\in X$ and a variable $w$ with a fixed ergodic law $\omega$, and let

$$
J_\lambda:H\longrightarrow L^2_0(\omega),\qquad
 J_\lambda f=\mathbb E_\lambda[f(x)\mid w].
$$

If $\lambda$ is not product, the group $K_\lambda$ fixing $\lambda$ by acting on $x$ alone is compact, and $J_\lambda^*J_\lambda=c P_{K_\lambda}$ on $H$, for $c>0$ and $P_{K_\lambda}$ the Haar projection. For any two nonproduct such joinings their ranges are orthogonal or they differ by a change of $x$ by an element of $\Gamma$. In the latter case the ranges coincide.

*Proof.* Take the relatively independent product of the two joinings over $w$. Each ergodic component projects to the prescribed two joinings by their ergodicity. Its projection on $(x,x')$ is product or a graph. A graph forces the change of variable asserted in the lemma. Without a graph component of positive total weight the ranges are orthogonal. For the relative square the graph part is supported on $K_\lambda$ and has positive weight $c$ since $J_\lambda\ne0$. Invariance on the second copy of $x$ gives normalized Haar measure there, by the same argument as for the compact-factor assertion. This proves the operator identity and closedness of the range. □

Apply the lemma to a proper triple $(x,y,z)$, with $w=(x,y)$ and distinguished variable $z$. Denote its range in $H\otimes H$ by $W$. There are only countably many such nonzero spaces by orthogonality and separability. The classes are measurable: equality of the range with a given one can be detected by nonorthogonality on a countable dense family of tests, using conditional expectations computed by finite partitions.

**Lemma 3.** The group

$$
H_W=\{A\in\Gamma:(U_A\otimes I)W=W\},\qquad U_A f=f\circ A,
$$

is compact and open. Moreover, as $A$ leaves every compact subset of $\Gamma$, the law of $(x,Ax)$ tends to $\mu^2$.

*Proof.* The group is closed and has countable index, hence is open by Baire's theorem. By Lemma 2, for each $A\in H_W$ there is a $B\in\Gamma$ with $(A,I,B)$ preserving the triple.

If $H_W$ were noncompact it would act ergodically on $X$: otherwise its invariant factor, preserved by $T$, would have compact pointwise fixer. In fact the action would be weakly mixing. For an ergodic group action an irreducible unitary representation of dimension $d$ occurs at most $d$ times in $L^2$. Indeed, for mutually orthogonal copies, the $d$-vectors of values of corresponding orthonormal bases have invariant mutual inner products, hence are almost everywhere nonzero and mutually orthogonal. Thus any finite-dimensional subrepresentation of $H$ would give a nonzero finite-dimensional isotypic component invariant under the commuting $T$.

For a bounded centered test of $y$, its conditional expectation given $(x,z)$ belongs to $H\otimes H$ and is fixed by all pairs $(A,B)$ just described. A nonzero such vector would give a nonzero Hilbert–Schmidt intertwiner and hence, by taking a positive compact square, a nonzero finite-dimensional $H_W$-invariant subspace on the $x$ side. All these expectations vanish, a contradiction.

Now given a sequence escaping compact sets, pass to a subsequence on which the spaces $(U_A\otimes I)W$ are distinct. This is possible since each fibre is a coset of the compact stabilizer. Hence these spaces are mutually orthogonal. Consequently $U_A$ tends weakly to zero on the closed span of the $x$-slices of $W$ (contract against any fixed function of $y$). This span is exactly $H^{K_x}$, where $K_x$ fixes the triple on the $x$ coordinate alone: it is the closed range of the adjoint in Lemma 2 for $x$ given $(y,z)$, by testing on products of functions of $y,z$.

Every subsequential joining limit therefore projects to product on the nontrivial factor $X/K_x$ and the other copy of $X$. This product is ergodic by weak mixing, so no graph component is possible: in a graph the factor coordinate is a function of the other coordinate. Twofold simplicity forces the limit to be product. The subsequence argument applies to every subsequence and proves the claim. □

Joining limits throughout can be taken on bounded product tests, by compactness of the space of joinings in this topology. Equivalently use a countable generating algebra in standard compact models and approximate tests in $L^1$ using the fixed marginals. The compact open subgroup $H_W$ contains no $T^r$ for $r\ne0$: the powers of a weakly mixing transformation on a nonatomic space cannot be precompact. Each compact set meets only finitely many cosets, so $T^m$ escapes compact sets as $m\to\infty$. Thus $T$ is mixing.

## 3. A finite expansion along the powers

Fix a proper triple $\lambda$ with coordinates now named $(x,a,b)$. Choose a compact open subgroup $K$ of $\Gamma$ from Lemma 3 and let $Y=X/K$ be the factor of invariant functions. Denote its projection by $\pi$ and write $\bar a=\pi(a)$. No normality is assumed.

**Lemma 4.** The law of $\bar a$ conditional on $(x,b)$ is almost surely uniform on a fixed finite number $q$ of points.

*Proof.* For two relatively independent draws of $a$ given $(x,b)$, the graph part of their joint law has positive mass and parameter Haar on the compact group $K_a$ fixing $a$ alone, by Lemma 2. The open subgroup $K_a\cap K$ has positive Haar mass there. Thus two draws of $\bar a$ coincide with positive probability. The mass assigned by the conditional law to the sampled point is invariant under time, hence constant by ergodicity; its expectation is this positive collision probability. This proves the assertion. □

For bounded centered $f$ on $Y$ let

$$
p_f(x,b)=\mathbb E_\lambda[f(\bar a)\mid x,b],\qquad
 F_{f,g}(x,y)=\int p_f(x,b)\overline{p_g(y,b)}\,d\mu(b).
$$

The functions $p_f$ are centered in either variable. We evaluate $F_{f,g}(x,T^m x)$ by this integral, not by restriction of an unspecified almost-everywhere representative. The resulting tests on the graphs have the expected mixing limits. In particular, for fixed $A\in\Gamma$,

$$
\lim_m\int F_{f,g}(Ax,AT^m x)\overline{F_{f,g}(x,T^m x)}\,d\mu(x)
 =\int F_{f,g}(Ax,Ay)\overline{F_{f,g}(x,y)}\,d\mu^2(x,y).
 \tag{1}
$$

Indeed approximate each $p_f$ in $L^2$ by uniformly bounded finite sums of products, using conditional expectations on finite rectangular partitions. The error in $F$ in $L^2$ is uniformly small for every coupling of $x,y$ by Cauchy–Schwarz in $b$ and the fixed marginals. This also proves that the graph tests are asymptotically orthogonal to each fixed single-coordinate test in $x$ or $T^m x$.

Fix a free ultrafilter on $m\in\mathbb N$. All limits in the next two sections are along this ultrafilter. For a sequence in the locally compact group $\Gamma$, either it has a limit in $\Gamma$ or it escapes every compact set; write the latter alternative as $\to\infty$.

**Proposition 5.** There is a finite list of sequences $S_{mj}\in\Gamma$, independent of $f,g$, such that

$$
F_{f,g}(x,T^m x)=\sum_j h_{j,f,g}(S_{mj}x)+o_{L^2}(1).
 \tag{2}
$$

Each $h_{j,f,g}$ is a fixed bounded centered function. For every index $j$,

$$
S_{mj}\longrightarrow\infty,\qquad T^{-m} S_{mj}\longrightarrow\infty.
$$

The limiting law of $(x,T^m x,S_{mj}x)$ is nonproduct with independent pairs.

*Proof.* Over independent $x,b$ draw $\bar a,\bar a'$ independently from the laws at $(x,b)$ and $(T^m x,b)$. This invariant extension of the ergodic base $(x,b)$ has at most $q^2$ ergodic components: every invariant set of positive measure has measure at least $q^{-2}$, by conditioning on the base. The three coordinates $(x,\bar a,\bar a')$ have independent pairs for all large $m$. Only the last pair needs verification. Before projection to $Y$ its centered correlations are inner products between the range for $a$ given $(x,b)$ and its translate in $x$ by $T^m$. By Lemmas 2 and 3 these ranges are orthogonal. Each pair remains independent on every ergodic component, since product on the pair is ergodic.

Project the components to $(x,\bar a,\bar a')$. Their weights are constants, not functions of $x$, as the first marginal is ergodic. Pass to a fixed number of terms along the ultrafilter and take limits of the weights. Each term of $F_{f,g}(x,T^m x)$ is its weight times
$J^*_{m,j}(f\otimes\overline g)$, using Lemma 2 for $x$ given the last two coordinates. Product components contribute zero. For each remaining index either the range is fixed along the ultrafilter or it avoids every finite list of ranges. In the latter case the adjoint applied to any fixed test tends to zero in norm, by orthogonality and contractivity. In the former, the joining is a fixed one after replacing $x$ by $S_{mj}x$ for an appropriate $S_{mj}\in\Gamma$. This gives (2), with the limiting weights absorbed in the coefficients.

Group terms for which $S_{mj}S_{mk}^{-1}$ converges in $\Gamma$, absorbing that fixed change of variable into the coefficient, with vanishing $L^2$ error by strong continuity. Different groups are asymptotically orthogonal by Lemma 3. If a representative converges or $T^{-m}S_{mj}$ converges, its contribution is asymptotic to a fixed test on a single coordinate. Thus the coefficient vanishes by (1) and the single-coordinate observation after it. The other groups have independent pairs in the limit by Lemma 3. If their triple limit is product, testing (2) against the corresponding summand gives zero in the limit on the left by the same finite-sum approximation as in (1), and the squared norm of the coefficient on the right. Discard these groups as well. All deletions are valid for every fixed $f,g$. □

## 4. A finite-index subgroup and a normal compact quotient

**Lemma 6.** For every $A\in\Gamma$ there exists a bounded centered complex $f$ for which the right side of (1), with $g=f$, is strictly positive.

*Proof.* Let $L_f$ be the Hilbert–Schmidt operator with kernel $p_f(x,b)$, from the $b$ space to the $x$ space. Writing $F_{f,f}$ as the kernel of $L_f L_f^*$, the integral becomes

$$
\operatorname{tr}(U_A L_f L_f^* U_A^* L_f L_f^*)=\|L_f^* U_A L_f\|_{\mathrm{HS}}^2.
$$

 If these norms all vanish, complex polarization gives $L_f^* U_A L_g=0$ for every $f,g$.

The joining $(x,\bar a,b)$ is not product, by Lemma 4 and nonatomicity of $Y$. Indeed the $K$-invariant factor is nontrivial: if $K$ acted ergodically then its compact action would have finite-dimensional isotypic components, contrary to weak mixing of the commuting $T$. A nontrivial weakly mixing factor is nonatomic. The closed span of the ranges of the $L_f$ is therefore $H^L$ for a compact subgroup $L$ of $\Gamma$, by Lemma 2 applied to $x$ given $(\bar a,b)$. Polarization would give $P_L U_A P_L=0$ on $H$. This is impossible: on full $L^2$ that operator would be expectation onto constants, while it is an average of graph operators over $L A L$. The product joining is ergodic and cannot be such an average. □

For every $A$, (1), (2) and Lemma 6 give two indices $j,k$ with

$$
S_{mj} A S_{mk}^{-1}\ \text{convergent in }\Gamma.
 \tag{3}
$$

Otherwise every term of the expanded inner product tends to zero by Lemma 3. For fixed $j,k$, the set of $A$ satisfying (3) is empty or a right coset of the subgroup

$$
D_j=\{A:S_{mj} A S_{mj}^{-1}\ \text{converges in }\Gamma\}.
$$

The finite-coset covering lemma of B. H. Neumann [3] gives an index $j$ for which $D=D_j$ has finite index in $\Gamma$.

Write $S_m=S_{mj}$ and $\theta(A)=\lim_m S_m A S_m^{-1}$ for $A\in D$. This is a homomorphism; we need neither its continuity nor surjectivity. The limiting law $\rho$ of $(x,T^m x,S_m x)$ is invariant under

$$
(A,A,\theta(A)) \qquad (A\in D),
 \tag{4}
$$

since $A$ commutes with $T$ and the changes in the last coordinate converge strongly. All three pairs are independent, and $\rho$ is not product.

**Lemma 7.** There is a compact open normal subgroup $N$ of $\Gamma$.

*Proof.* Almost every ergodic component of $\rho$ has independent pairs since each pair marginal is ergodic. Proper triples have positive total weight. Associate to each its range $W$ for the third coordinate given the first two. By (4), the resulting nonzero finite measure on a countable set of ranges is invariant under simultaneous changes of the two input coordinates by $D$. Some range of positive mass therefore has finite orbit. Its stabilizer $D'$ in $D$ has finite index in $\Gamma$. Conjugating $(U_B\otimes I)$ by simultaneous coordinate changes shows that $D'$ normalizes $H_W$. By Lemma 3, $H_W$ is compact and open. It has only finitely many conjugates in $\Gamma$, whose intersection works. □

Let $Z=X/N$, with measure $\nu$. Every element of $\Gamma$ acts on $Z$ by normality. We keep the notation $T$ for the factor map in time. The image of $\rho$ in $Z^3$ is still not product. Otherwise averaging $\rho$ by $N^3$ gives $\mu^3$ (test on rectangles). This contradicts ergodicity of $\mu^3$: almost every translate would have to equal product. In particular $Z$ is nontrivial.

The mixing system $Z$ has zero entropy. Indeed, every ergodic twofold joining of $Z$ is the image of an ergodic joining of $X$, by lifting relatively independently and taking a component. Thus there are at most countably many, since $\Gamma/N$ is discrete and countable. The same countability passes to every factor. Positive entropy would give a nontrivial Bernoulli factor by Sinai's theorem; such a factor has uncountably many ergodic twofold joinings, by independently repeating different couplings of one symbol.

## 5. Four commuting maps from two noncommuting rows

The next step uses exact commutation on $Z$. In the discrete-centralizer case one may simply take $N=\{I\}$ throughout this step.

**Lemma 8.** There are $k\in\{3,4\}$ and maps $B_{n,t}$, $n\ge1$, $1\le t\le k$, on $Z$, all preserving $\nu$ and commuting with each other and with $T$, for which

$$
(B_{n,1}z,\ldots,B_{n,k}z),\qquad z\sim\nu,
$$

converges in joining law to a nonproduct with product marginals on all proper subsets of the slots.

*Proof.* Since $D$ has finite index, left multiplication by a fixed element of $\Gamma$ places $S_m$ in $D$ along the ultrafilter. This merely changes the third coordinate of the limiting law by a fixed automorphism of $Z$, and preserves convergence of conjugations on $D$. Write $S_m$ for the adjusted maps. There are bounded centered real $f,h$ on $Z$ such that

$$
g_m(u)=f(S_m^{-1}u)h(T^m S_m^{-1}u)
 \quad\text{has weak ultralimit }g\ne0\text{ in }L^2(\nu).
$$

Indeed, test the nonproduct limit on $Z^3$ against a centered product, and use $u=S_m z$.

For two indices $i,j$ put $A_{ij}=S_i^{-1}S_j$ and consider on $Z$ the row

$$
I,\quad T^j,\quad A_{ij},\quad T^i A_{ij}.
 \tag{5}
$$

The integral of $f,h,f,h$ at these four slots is $\langle g_i,g_j\rangle$, by $u=S_j z$. Its iterated limit, first $j$ and then $i$, is $\|g\|_2^2>0$. All pair limits are product. Within each of the two pairs this follows from mixing of $T$. For a cross pair with $i$ fixed the relative map, up to a fixed left multiplier, is either $S_j$ or $T^{-j}S_j$. Both escape compact sets by Proposition 5, so Lemma 3 applies also to tests on $Z$.

We realize the iterated limit by rows commuting across all indices. Having chosen finitely many rows, keep their $A_{ij}$ as elements $C\in D$ before projection. For each such $C$, the coset $S_m C S_m^{-1}N$ is constant along the ultrafilter because it converges in the discrete quotient. Choose both new indices $i,j$ in the common set of these equalities, with $S_i,S_j\in D$. Then

$$
S_i C S_i^{-1}N=S_j C S_j^{-1}N
 \quad\Longrightarrow\quad A_{ij}C N=C A_{ij}N .
$$

This gives exact commutation on $Z$ with all earlier maps. At step $n$ we may also take $j>i>n$ and approximate the iterated limit on the first $n$ tests in a countable determining family within $1/n$: choose $i$ first so the inner limits approximate the targets, then $j$ so the tests approximate those inner limits. Both choices meet the prescribed ultrafilter sets.

The limiting fourfold law is nonproduct and all its pairs are product. Keep a minimal nonproduct set of slots, the same for the entire sequence. This proves the lemma. □

## 6. Ordered arrays and the contradiction

We state the precise consequence of [4] that is needed. It is the contradiction obtained there after the construction of the initial array laws, not an assertion that (5) consists of powers.

**Lemma 9.** Let $(X_0,\mu_0,T_0)$ be a mixing two-sided finite-alphabet process of entropy zero. Put $I=\{1,\ldots,k\}$ with $k\ge3$. Suppose $\rho_n$ are laws on $X_0^{I^n}$, $n\ge0$, with the following properties:

1. $\rho_0=\mu_0$, and $\rho_n$ is invariant under simultaneous time translation.

2. Fixing any one axis at any slot gives $\rho_{n-1}$.

3. Every proper family of last-axis planes is independent as whole planes.

Then $\rho_1$ has zero integral against every product of bounded centered real one-site functions.

*Proof.* This is the ordered-array implication in [4, §§3–7]. To specify the use of that preprint, a nonzero integral, after rescaling and changing a sign, supplies exactly the fourth condition in its §3.1. The given laws supply the first three. Starting with the constant parameter in §3.2, the saturation and rolling arguments of §3 and the operator argument of §4 apply to these laws. The finite-block witness in §5 yields nonnegative uniformly bounded measurable sums whose integrals have the same strictly positive value at every time. Orbit cancellation in §6 makes their time averages tend to zero in almost every fibre, contradicting bounded convergence as in §7. No times representing the slots as powers are used after §3.1. We cite these arguments as an external input.

For an explicit statement, see the separate lemma in [7]. Its input consists of precisely these laws, with proper families tested on the last axis. Take the alphabet observation at time zero, choose any slot for the centered observable, and scale each test to absolute value at most one. The required word entropy divided by length tends to zero by hypothesis. This citation concerns only the array implication, not a formalization of our reduction. □

*Proof of Theorem 1.* Choose bounded centered simple real functions on $Z$ witnessing the nonproduct in Lemma 8; centering is allowed by the proper marginal property. Code their common finite partition under $T$ as a two-sided process $X_0$, with factor map $p:Z\to X_0$. This process is mixing and has zero entropy. The functions become one-site tests.

For $n\ge1$ and $b_1,\ldots,b_n\ge1$ take the law of the array

$$
\left(p(B_{b_1,t_1}\cdots B_{b_n,t_n} z)\right)_
 {(t_1,\ldots,t_n)\in I^n},\qquad z\sim\nu.
$$

Take successive limits along a free ultrafilter in $b_n$ first, then $b_{n-1}$, and so on, defining $\rho_n$. Use $\rho_0=\mu_0$. Limits on cylinder probabilities determine these laws. Simultaneous time invariance holds since every map commutes with $T$. Fixing an axis inserts a common map that can be moved to the right and absorbed into $z$ before taking limits, by exact commutation across rows. The coding need not be preserved by any of the $B_{n,t}$.

Finally, hold all earlier indices fixed. A cylinder test on the last-axis plane with slot $t$ is a fixed bounded measurable function of $B_{b_n,t}z$. On a proper set of planes the integral of a product of such tests therefore tends to the product of their integrals by Lemma 8. The other successive ultralimits preserve this factorization. Cylinder tests suffice for independence of entire planes. Lemma 9 contradicts the choice of one-site tests. This rules out a proper triple and completes the reduction to [2]. □

## Acknowledgment

OpenAI Dot helped develop the proof, check references and prepare this note. The separate OpenAI multiple-mixing preprint is a mathematical input to the proof.

## References

1. A. del Junco and D. Rudolph, [On ergodic actions whose self-joinings are graphs](https://doi.org/10.1017/S0143385700004193), Ergodic Theory Dynam. Systems 7 (1987), 531–557.

2. E. Glasner, B. Host and D. Rudolph, [Simple systems and their higher order self-joinings](https://doi.org/10.1007/BF02801575), Israel J. Math. 78 (1992), 131–142.

3. B. H. Neumann, [Groups covered by finitely many cosets](https://doi.org/10.5486/PMD.1954.3.3-4.07), Publ. Math. Debrecen 3 (1954), 227–242.

4. OpenAI, [Rokhlin's multiple-mixing problem for one transformation](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Rokhlins-multiple-mixing-problem-for-one-transformation-September-23-2026/build/sections), preprint, 23 September 2026. The link fixes the source revision; see 03-arrays through 07-main-proof.

5. V. V. Ryzhikov, [Around simple dynamical systems. Induced joinings and multiple mixing](https://doi.org/10.1007/BF02471764), J. Dyn. Control Syst. 3 (1997), 111–127.

6. V. V. Ryzhikov, [Unsolved problems on joinings, multiple mixing, spectrum, and rank](https://arxiv.org/abs/2405.03641), arXiv:2405.03641 (2024), in Russian.

7. OpenAI, Lean source accompanying [4], namespace OAI.Rokhlin.ArrayObjects: [InitialLaws](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Dynamics/MultipleMixing/Arrays.lean#L71-L78) and [initial_correlation_zero](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Dynamics/MultipleMixing/WeakLimits.lean#L15-L48).
