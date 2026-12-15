# Spectral Multiplicities of Mixing Transformations

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026

## Abstract

We construct a mixing automorphism of a standard nonatomic probability space with any prescribed nonempty set of spectral multiplicities. A finite family of models with different integer speeds approximates one spectral test at a time. The models need not mix. A second approximation transfers the test to a mixing system. Both approximations compare correlations at all integer lags by a common-center probability. The construction uses Ryzhikov's mixing rank-one map with simple Cartesian product of its distinct positive powers.

## 1. The question

For a probability-preserving automorphism $R$ write $U_R f=f\circ R$ and let $\mathcal M(R)$ be the set of essential values of its spectral multiplicity on the complex space $L^2_0=L^2\ominus\mathbb C1$. We take mixing to mean that $\langle U_R^k f,g\rangle\to0$ as $|k|\to\infty$ for all $f,g\in L^2_0$.

**Theorem 1.** For every nonempty $E\subseteq\{1,2,\ldots\}\cup\{\infty\}$ there exists a mixing automorphism $R$ of a standard nonatomic probability space with $\mathcal M(R)=E$. When $\infty\notin E$ the construction has singular maximal spectral type.

The case $\infty\notin E$ is Problem (Pr2) of Danilenko [2, p. 1]. Here (Pr2) refers to the mixing problem in that paper, not to the prescription of a full Koopman operator in [3, p. 2]. His main theorem handles sets meeting $\{1,2\}$ and gives mixing of all orders. Tikhonov [6] realizes each singleton. We use his idea of leaving the space of mixing actions for a spectral approximation and then returning to it. Our second approximation must preserve not only an auxiliary group action but also a compact extension of one central element.

We first encode $E$ by a homogeneous base of multiplicity $n=\min E$ and a family of twisted operators. To prove simplicity of one twist we rotate a compact fiber by a generator of a stabilizer. To separate two twists we keep the fiber fixed. These incompatible choices work in separate density arguments. The common step is Lemma 5: in each approximation a matrix coefficient at lag $k$ is multiplied, up to uniform error, by a number $p_k\in[0,1]$ close to one on a prescribed finite interval. In particular neither approximation revives large correlations at distant lags.

## 2. Groups and the space of actions

For now take $\varnothing\ne E\subseteq\mathbb N=\{1,2,\ldots\}$, $n=\min E$, and list $E\setminus\{n\}$ as $p_1,p_2,\ldots$, possibly terminating.

**Lemma 2.** There is a countable torsion-free discrete abelian group $G$, a subgroup $H$ and a compact metrizable procyclic group $D$ acting continuously on $G$ by automorphisms with finite orbits such that

$$
\{|(D\cdot h)\cap H|:0\ne h\in H\}=E\setminus\{n\}.
$$

*Proof.* In the orbit construction of [3, Appendix] use additive blocks over cyclotomic integers. Put $r_j=\prod_{i<j}p_i$, choose a primitive $p_j$th root $\zeta_j$, and set $B_j=\mathbb Z[\zeta_j]$,

$$
G=\bigoplus_j B_j^{r_j},\qquad
 H=\bigoplus_j(B_j\times\{0\}^{r_j-1}).
$$

Let $u$ shift each block cyclically, multiplying an entry crossing from last to first by $\zeta_j$. It has order $r_j p_j$ on that block. Let $D$ be the closure of its powers in the product of these finite cyclic groups, written additively with generator $\delta$. Every element of $G$ has finite support, so its orbit is its finite $u$-orbit. If $h\in H$ has last nonzero block $j$, then $u^a h$ lies in $H$ exactly for $r_j\mid a$. Indeed $u^{r_j}$ fixes the earlier blocks and multiplies block $j$ by $\zeta_j$. This gives exactly $p_j$ distinct returns. For the empty list all groups are trivial. □

Let $K=\widehat G$, with characters $\chi_g$, $g\in G$. Define $\rho_d$ by $\chi_g(\rho_dc)=\chi_{d\cdot g}(c)$; these automorphisms form an action since $D$ is abelian. In particular, for Haar $c$ and $g\ne g'$, the ratio $\chi_g(c)/\chi_{g'}(c)$ is uniform on the circle: a nontrivial character indexed by the torsion-free group $G$ has infinite compact image. Let

$$
J=D\ltimes K,\qquad (d,z)(v,b)=(d+v,z+\rho_d b).
$$

Write $\pi:J\to D$ for projection. All compact groups carry normalized Haar measure; on $J$ it is product measure. Fix a compatible bi-invariant metric on $J$.

Let $r$ generate $C_n=\mathbb Z/n\mathbb Z$, with $re_jr^{-1}=e_{j+1}$ on the usual basis of $\mathbb Z^n$, indexed by $C_n$. Put

$$
P=\mathbb Z^n\rtimes C_n,\qquad \Gamma=\mathbb Z\times P,\qquad s=(1,1_P).
$$

On a standard nonatomic probability space $Y$ take a probability-preserving left action $a$ of $\Gamma$, a measurable $D$-valued cocycle $v_\gamma$ and a measurable $b:Y\to K$. Thus

$$
A_\gamma(y,d)=(a_\gamma y,d+v_\gamma(y))
$$

is an action on $X=Y\times D$. Write $T=A_s$. Extend only $T$, to an automorphism of $Y\times J$, by

$$
R(y,j)=(a_s y,j Q_s(y)),\qquad Q_s(y)=(v_s(y),b(y)).
$$

Use $Q_{s^k}$ for its iterated right multiplier. There is no requirement that $R$ extend to an action of $\Gamma$ on this larger space. Write

$$
W_g f(y,d)=\chi_g(\rho_d b(y)) f(T(y,d))\qquad (g\in G).
$$

Fourier expansion in $K$ identifies $U_R$ with $\bigoplus_{g\in G}W_g$ on copies of the same fixed $L^2(X)$; in particular $W_0=U_T$.

The space of data $(a,v,b)$ is Polish in the weak topology on automorphisms of $Y$ and convergence in measure on each function. Indeed the identities are closed by joint continuity of composition, seen by approximation with simple functions. We call this the ordinary topology. All displayed unitaries vary strongly continuously. An isomorphism $\phi$ of quotient spaces and a measurable $q:Y\to J$ transport data via

$$
(y,j)\mapsto(\phi(y),j q(y)),\qquad
 (y,d)\mapsto(\phi(y),d+\pi q(y)).
$$

The transports of $R$ and $A$ again have the indicated form with consistent projection. This transport preserves each Fourier summand, hence conjugates each $W_g$ separately.

Let $\mathcal M$ consist of data for which $R$ is mixing. Following [6], strengthen its topology by requiring uniform convergence in $k\in\mathbb Z$ of the coefficients $\langle U_R^k f,g\rangle$ for a countable dense list of bounded centered test vectors. This is Polish: embed the data as their graph in the ordinary space times a countable product of $c_0(\mathbb Z)$ spaces. The graph is closed by continuity at each $k$ and the mixing criterion on the dense list. We will use the following spectral tests.

**Lemma 3.** Each of the following conditions is $G_\delta$ in the ordinary topology: simplicity of a specified $W_g$; simplicity of the joint representation of $T,A_r$; mutual singularity of two specified maximal spectral types; singularity to Lebesgue measure; and weak mixing of a specified $A_\gamma$.

*Proof.* For simplicity require any finite list of vectors from a countable dense set to be approximable to a prescribed positive rational tolerance by finite linear combinations of translates of one common vector. Each test is open. If multiplicity is at least two on a positive-measure set, two fiberwise orthonormal sections there, extended by zero and normalized in $L^2$, have sum of squared errors at least one from any common cyclic subspace, since it is fiberwise at most a line. This proves sufficiency, and necessity follows from a cyclic vector.

A representative of maximal type is a sum of spectral measures of a dense list of unit vectors with summable positive weights. It varies weakly continuously, by the Fourier coefficients. Mutual singularity of probability measures $\mu,\nu$ is equivalent to $\inf_{0\le f\le1}(\mu(f)+\nu(1-f))=0$ with $f$ continuous, by regularity. Finally, weak mixing is the vanishing of limits of Cesàro averages of squared absolute matrix coefficients on a countable dense list in $L^2_0$. The limits exist by the mean ergodic theorem on the tensor product with the conjugate, so one can test arbitrarily late averages. □

## 3. Two sources for approximation

Our first source uses a mixing rank-one automorphism $C$ on a standard nonatomic probability space $\Omega$ for which $C\times C^2\times C^3\times\cdots$ has simple spectrum [5, §4]. We use two consequences. First, $C$ mixes to all orders by [4]. Second, on $L^2_0(\Omega)$ each $C_l=C^l$, $l\ge1$, has simple spectrum with type $\sigma_l$, and these types are pairwise singular by restriction to the orthogonal coordinate subspaces of the Cartesian product.

In fact, writing $\omega\sigma$ for rotation by $\omega$, we have

$$
\sigma_l\perp\omega\sigma_{l'}\quad
 \text{for every root of unity }\omega\text{ unless }l=l'\text{ and }\omega=1.
 \tag{1}
$$

For $\omega^m=1$ and $l\ne l'$ push both measures forward by $z\mapsto z^m$, obtaining types of $C^{lm},C^{l'm}$. For $l=l'$ and $\omega\ne1$ an overlap would give a nonzero intertwiner between $U_{C_l}$ and $\omega U_{C_l}$ on the centered space. This intertwiner commutes with $U_{C_l}^m$, whose commutant is abelian by simplicity. It would therefore commute with $U_{C_l}$, a contradiction. In particular $\sigma_l$ is singular to Lebesgue measure: a positive-measure set of positive density of its absolutely continuous part overlaps its sufficiently small rotations.

### The finite mixture

Choose an integer $L$ and on the quotient

$$
Y'=\{1,\ldots,L\}\times C_n\times\Omega
$$

use equal weights on the finite factors. For positive integers $q_{l,j}$ and fixed $(l,i,x)\in Y'$, set

$$
\begin{aligned}
 a'_s(l,i,x)&=(l,i,C_l x),\\
 a'_r(l,i,x)&=(l,i+1,x),\\
 a'_{e_j}(l,i,x)&=(l,i,C_l^{q_{l,j-i}}x).
 \end{aligned}
$$

These maps satisfy the group relations. Let $v'_s=\tau\in D$ be constant, $v'_p=0$ for $p\in P$, and $b'(l,i,x)=c_{li}\in K$. Only $L$ and the integers $q_{l,j}$ will be constrained by the approximation. This source is not required to be mixing. In particular the quotient action need not be free.

### The Bernoulli source

Use the shift of $\Gamma$ on $([0,1]\times J)^\Gamma$. It commutes with simultaneous left multiplication of all $J$-coordinates. Factoring out this left action leaves the independent uniform labels and the relative coordinates $j_e^{-1}j_\gamma$, $\gamma\ne e$. The identity coordinate $j_e$ is an independent Haar fiber variable. In these coordinates the action has right multipliers depending only on the relative coordinates. Projecting them to $D$ and retaining the full multiplier for $s$ gives data of our kind. The extended $R'$ is the Bernoulli $s$-shift and is mixing; every infinite-order $A'_\gamma$ is mixing as a factor of that shift in direction $\gamma$, by independence on disjoint coordinate sets. In particular $\mathcal M$ is nonempty.

### Uniformly distributed finite patterns

We need finitely many nearly independent labels at arbitrary distinct times, with an error independent of the times. This role of almost independent sets in the topology of mixing is familiar from [1]. We give a direct argument for our source. Mixing of all orders enters only in this argument, twice: in the uniform bound on sign moments and in separating delayed copies. The final transformation is required to mix in the two-point sense only.

**Lemma 4.** Suppose $B$ mixes to all orders on a nonatomic probability space. For integers $b,m\ge1$ and $\varepsilon>0$ there is a measurable function into $\{-1,1\}^b$ whose values at any at most $m$ distinct iterates of $B$ have law within $\varepsilon$ in total variation of independent uniform labels.

*Proof.* Take $f$ with values $\pm1$ of equal probability. For any $1\le h\le m$ and distinct integers $t_1,\ldots,t_h$,

$$
\left|\int\prod_{i=1}^h f(B^{t_i}x)\,dx\right|\le\theta<1
 \tag{2}
$$

for a common $\theta$. Equality with one for a single pattern would impose a deterministic signed product relation at every translate almost surely. Given the intervening entries, either endpoint of the pattern determines the other. Thus the bi-infinite sign sequence is periodic with uniformly bounded period by the finite number of states, contradicting mixing and balance. A singleton is immediate. For uniformity, pass in any sequence of patterns to a subsequence with each pairwise time difference fixed or diverging in modulus. The fixed-difference clusters factor in the limit by mixing of all orders, and each nonempty cluster has absolute expectation less than one.

For each output bit allocate a separate block of $M$ distinct positive integer indices $j$, disjoint across bits, and take as that bit the product of $f(B^{N2^j}x)$ over its block. We bound any nonempty mixed moment involving the output bits at at most $m$ distinct query times. Along a sequence $N\to\infty$, pass to a subsequence fixing the choice of bits at each query and having every pairwise difference of expanded times $t_i+N2^j$ fixed or diverging in modulus.

For each ordered pair of distinct queries $i,i'$, there is at most one ordered pair $j\ne j'$ for which

$$
t_i-t_{i'}+N(2^j-2^{j'})
$$

stays bounded: nonzero ordered differences of powers of two are distinct. Thus at most $2m^2$ indices $j$ interact with any other index in fixed-difference clusters. At least $M-2m^2$ used indices remain. For each such index its queries have distinct times, so its limiting contribution, after factoring the clusters, has modulus at most $\theta$ by (2). All other factors have modulus at most one. The limsup of the absolute moment, uniformly in query times, is therefore at most $\theta^{M-2m^2}$. Take $M$ large and then $N$ large. Fourier inversion on the finite sign cube gives the assertion. □

## 4. Transport of action and correlation tests

For $\gamma=s^t p$, $p\in P$, define the lift

$$
Q_\gamma(y)=(v_p(y),0)\,Q_{s^t}(a_p y).
$$

It projects to $v_\gamma$ and has precisely the compatibility we need:

$$
Q_{s^k\gamma}(y)=Q_\gamma(y)Q_{s^k}(a_\gamma y).
 \tag{3}
$$

Use primes for the same quantities in a source. Denote integration on any of the probability spaces by $\mathbb E$.

**Lemma 5.** Fix target data $(a,v,b)$, an ordinary neighborhood, a finite list of bounded centered tests $f,g$ on $Y\times J$, a tolerance $\varepsilon>0$ and an integer $K_0$. Either source can be transported into that neighborhood so that, with $U$ the target and $\widetilde U$ the transported extended Koopman operator, for all integers $k$ at once,

$$
\left|\langle\widetilde U^k f,g\rangle-p_k\langle U^k f,g\rangle\right|<\varepsilon,
 \qquad 0\le p_k\le1,\qquad p_k>1-\varepsilon\ \ (|k|\le K_0).
 \tag{4}
$$

For the mixture, $L$ may be taken sufficiently large and then $q_{l,j}$ chosen independently of $\tau,c_{li}$. For a further finite list of bounded tests $w$ on $Y\times D$ we may also require

$$
\left\|\mathbb E\big[w\circ F_D\mid l,i,d\big]-\mathbb E w\right\|_2<\varepsilon,
 \tag{5}
$$

where $F_D(y',d)=(\phi(y'),d+\pi q(y'))$ is the transport from the mixture to the target space.

*Proof.* Select a finite list of group elements $u$ for the neighborhood, including $s$. We need to match the action on finitely many measurable sets of $Y$ and match the functions $v_u,b$ in measure. Take a finite set $F\subset\Gamma$ with

$$
p_k=\frac{|F\cap s^kF|}{|F\cup s^kF|}>1-\varepsilon
 \quad(|k|\le K_0)
$$

and with $|F\cap uF|/|F\cup uF|$ arbitrarily close to one for the selected generators and elements. Large boxes in $\mathbb Z\times\mathbb Z^n$ times $C_n$ work since the cyclic permutation preserves a cube. Enlarge the prescribed interval if necessary to include $k=1$ with the desired accuracy.

*Choice of a center.*
At a source quotient point $x$ consider the candidate centers $z=a'_{\gamma^{-1}}x$, $\gamma\in F$. Each center carries a priority, a sample $y_z$ from the target $Y$ and a Haar element $j_z\in J$. First calculate with ideal independent triples at distinct centers, with independent continuous uniform priorities. We justify the finite measurable implementation below. At $x$ use the center of least priority. With its displacement $\gamma$, so $x=a'_\gamma z$, prescribe the provisional image and fiber adjustment

$$
y(x)=a_\gamma y_z,\qquad q(x)=Q'_\gamma(z)^{-1}j_z Q_\gamma(y_z).
 \tag{6}
$$

In this calculation source multipliers are fixed independently of the labels: in the mixture they depend only on $l,i$ and the group element, and for the Bernoulli source one conditions on all relative coordinates.

Given $x$ and a fiber point $j$, the image $(y(x),j q(x))$ has target product law in the ideal calculation, even conditional on the chosen displacement. The same holds after projection to $D$. For a pair $x,a'_u x$, the lists of formal centers are indexed by $F$ and $u^{-1}F$ in the coordinates of $x$. Provided they have no accidental identifications, the chance of a common center is $|F\cap uF|/|F\cup uF|$. On that event the second displacement is $u\gamma$ and $y(a'_u x)=a_u y(x)$. The cocycle identities in $D$ give

$$
v'_u(x)+\pi q(a'_u x)=\pi q(x)+v_u(y(x)).
$$

For $u=s^k$, (3) gives the full equality

$$
Q'_{s^k}(x)\,q(a'_{s^k}x)=q(x)\,Q_{s^k}(y(x)).
 \tag{7}
$$

Thus on a common center the extended pair has exactly the law of a target orbit pair at lag $k$. On different centers the two images have independent target laws, even for a prescribed starting fiber value, by the two independent Haar adjustments. Hence their contribution for centered tests is zero. This proves the formula in (4) without error in the ideal calculation. It also gives the desired means in (5).

*Accidental identifications.*
The Bernoulli source has independent labels at the distinct formal centers by construction. In the mixture write $\gamma=(t,v,r^a)$ with $v\in\mathbb Z^n$. From $x=(l,i,\omega)$ the center for $\gamma$ has phase $i-a$ and $\Omega$-coordinate

$$
C_l^{-t-\sum_j v_j q_{l,j-i}}\omega.
 \tag{8}
$$

Choose $q_{l,j}=B^{n(l-1)+j+1}$, using residues $j=0,\ldots,n-1$ in the exponent. For large $B$ the pair (phase, integer exponent) distinguishes the elements of each $F\cup u^{-1}F$ for the fixed finite list: the bounded digits of a nonzero difference cannot cancel its leading power. Distinct exponents give distinct points almost surely by aperiodicity.

For the pair at lag $k$, a collision between the two lists in (8) with matching phase requires

$$
k=t'-t+\sum_j(v'_j-v_j)q_{l,j-i},\qquad
 (t,v,r^a),(t',v',r^{a'})\in F.
 \tag{9}
$$

If $v'=v$ the collision is exactly the formal overlap. Otherwise take a fixed integer $D_0\ge1$ bounding the absolute digit differences including $t'-t$. For large $B$ the right side in absolute value lies between $\frac12 B^{n(l-1)+1}$ and $2D_0 B^{nl}$. These intervals are disjoint in $l$. Thus for every $k$, regardless of its size, accidental identifications affect at most one of the $L$ equally weighted parts. Their cost in a coefficient is at most $2\|f\|_\infty\|g\|_\infty/L$.

*Finite labels and an actual isomorphism.*
We give the approximation details, since the error in (4) must not depend on $k$. Work first with functions which are constant on a finite partition of $Y$ in the first variable and continuous in the compact fiber. Such functions, with unchanged means after centering, approximate the indicated tests in $L^2$. Errors in the final coefficients and conditional means from this replacement are bounded by Cauchy--Schwarz and contraction, once the transport is measure preserving.

Refine that partition to $\mathcal B$ to include the sets used to test $a_u$, their inverse images under $a_u$, and to make $v_u,b$ vary by at most $\eta$ on each atom, for arbitrarily small $\eta>0$. Next partition the possible seed $y_z$ into finitely many sets so that for each $\gamma\in F$ the atom of $a_\gamma y_z$ in $\mathcal B$ is fixed and $Q_\gamma(y_z)$ has diameter at most $\eta$. Replace each sample by a representative of its set and approximate $j_z$ to within $\eta$. Choose representatives in the conull sets of validity of the identities. In (6) the resulting quotient atom is unchanged, and the fiber adjustment changes by at most $2\eta$, uniformly in all left and right factors. Thus the errors in the calculations are arbitrarily small by uniform continuity on the compact fibers. This includes the second image at any lag, since its displacement also belongs to $F$ and the extra source multiplier in (7) acts by an isometry.

Discretize the priorities finely enough that a tie among $2|F|$ independent labels has arbitrarily small probability, breaking ties in a fixed order. Approximate the resulting finite label law in total variation by the image of finitely many fair bits; the error for $2|F|$ labels is bounded by $2|F|$ times the one-label error. For the Bernoulli source read the bits from the independent coordinate at each center. For the mixture use Lemma 4 with $B=C_l$ for each $l$, requesting a separate set of bits for each phase at any one time. This supplies labels by a measurable function of the phase and the $\Omega$-coordinate. At up to $2|F|$ distinct pairs (phase, exponent) their joint distribution is arbitrarily close to independent, uniformly in the exponents. In (5) this calculation applies for every fixed $l,i,d$ since (6) uses the fixed source multipliers and the law on $\Omega$.

The resulting prescribed $\mathcal B$-atom of $y(x)$ has frequencies arbitrarily close in total variation to those on $Y$. Reassign a proportion equal to this distance on the nonatomic source quotient to achieve the exact atom masses. Choose an isomorphism $\phi$ from this quotient onto $Y$ respecting the assignments, by isomorphisms on corresponding atoms. Keep $q(x)$ from (6). A reassigned set of mass $\delta$ costs at most $2\delta$ in exceptional probability for any orbit pair, by invariance. Its effect in (5) is at most $2\|w\|_\infty\sqrt{\delta}$ in norm. For points not reassigned, the atom information suffices to match every tested image set and compare every target multiplier up to the prescribed accuracy. In particular the first coordinate of (7) at $k=1$ matches $v_s$ and the second matches $b$ after transport. All lifted transports are measure preserving by Haar invariance. Choosing the boundary error small, $L$ large, and then the finite-label errors small proves the lemma. □

**Proposition 6.** In an arbitrary neighborhood in $\mathcal M$, one can first realize the estimates of Lemma 5 by the transported mixture, then preserve any ordinary open condition true at that mixture while returning to $\mathcal M$.

*Proof.* The neighborhood prescribes an ordinary open set and a finite list of uniform coefficient tolerances. By mixing of the target choose $K_0$ so its tested centered coefficients outside $[-K_0,K_0]$ are smaller than one fourth of their tolerances. Use Lemma 5 first with the mixture, then with that transported mixture as target and the Bernoulli source. In the second step also impose the desired ordinary open condition. The final coefficients equal the initial ones times $p_k^{(1)}p_k^{(2)}$ up to $2\varepsilon$. The product lies in $[0,1]$ and is at least $(1-\varepsilon)^2$ on the chosen interval. Taking $\varepsilon$ sufficiently small proves membership in the neighborhood. For example, at a lag beyond $K_0$ with coefficient tolerance $t$, the change is bounded by $2\varepsilon+(1-p_k^{(1)}p_k^{(2)})t/4\le2\varepsilon+t/4$. This estimate uses no mixing of the intermediate system. The final system belongs to $\mathcal M$ since its extension is conjugate to the Bernoulli source. □

## 5. Spectral tests on the mixture

**Proposition 7.** The following hold simultaneously on a dense $G_\delta$ subset of $\mathcal M$.

1. The joint action of $T$ and $A_r$ has simple spectrum, and $A_{e_j-e_0}$ is weakly mixing for $j\ne0$.

2. Each $W_h$ for $0\ne h\in H$ has simple spectrum.

3. $W_g,W_h$ have mutually singular maximal types for $g,h\in H$ in distinct $D$-orbits, including the zero orbit.

4. $U_R$ has singular maximal spectral type.

*Proof.* We verify density for each ordinary open test in Lemma 3. For the weak mixing assertions the Bernoulli source in the second step of Proposition 6 already has the required property. For the other tests use the mixture in the first step, before the return. In the source coordinates let $\mathcal B_0$ be the space of functions on $Y'\times D$ independent of $\omega\in\Omega$. This space and its orthogonal complement reduce the mixture operators under consideration. For the joint base test use bounded vectors and include them in (5). After pulling them back to the source it suffices to have joint simplicity on $\mathcal B_0^\perp\oplus\mathbb C1$: the projection error to this space is precisely the norm in (5). For a nonzero twist we prove simplicity on the full space.

For the joint base test set $\tau=\delta$. On $\mathcal B_0^\perp$, Fourier expansion in $i$ and $d$ yields one copy of $U_{C_l}$ on the centered space for each $l$, character of $C_n$ and character $\eta$ of $D$, multiplied for $T$ by $\eta(\delta)$. The character of $C_n$ records the eigenvalue of $A_r$. All $\eta(\delta)$ are distinct roots of unity since $D$ is procyclic with finite cyclic quotients. Thus (1) makes the joint representation simple on this complement. The constants add a single joint eigenvalue disjoint from the continuous part. By (5) any finite simplicity test is satisfied to the required accuracy.

Fix now $0\ne h\in H$. Its stabilizer $D_h$ is open, and is topologically generated by $\tau=m\delta$ with $m=|D\cdot h|$, since $D/D_h$ is cyclic and the powers of $\delta$ are dense. In part (2) use this $\tau$. On each coset $d_0+D_h$ the multiplier is the constant $\chi_{d_0\cdot h}(c_{li})$. On the full space in this coset and component $(l,i)$, $W_h$ is the tensor product of $U_{C_l}$ with the rotation of $D_h$ by its generator, times this scalar. It is simple: the character eigenvalues are distinct roots of unity, the rotated continuous types are disjoint by (1), and the constant-in-$\Omega$ part contributes one copy of each corresponding eigenvalue.

Choose the $c_{li}$ independently with Haar law. The ratios of scalar factors between different cosets or components have uniform law on the circle. For a single component and different cosets this uses torsion-freeness in Lemma 2, and between components it uses independence. A Haar-random rotation of one fixed singular measure is almost surely singular to another fixed singular measure, by integrating the mass assigned to a null support of the latter. Hence almost surely these finitely many simple summands are mutually singular, including their point parts. The whole $W_h$ is simple, as required even for noncentered vectors.

For part (3) use $\tau=0$. On a given $(l,i)$, $W_g$ is a sum with possible repetitions of scalar multiples of $U_{C_l}$ by $\chi_{d\cdot g}(c_{li})$, since the orbit is finite. For two distinct orbits the corresponding ratios across the two lists are uniform, including when one of the characters is trivial. The same null-support argument gives mutual singularity. With $\tau=0$ all $W_g$ have singular types for all $g\in G$, so $U_R$ does too, proving part (4).

Each assertion required only one ordinary open test to be met before the return. Proposition 6 puts that test inside the prescribed neighborhood in $\mathcal M$. The result follows by Baire's theorem and countability. □

## 6. The realized multiplicities

*Proof of Theorem 1.* Choose data as in Proposition 7. A joint cyclic vector and its $n$ translates under $A_r$ generate for $T$, so on $L^2_0(X)$ the multiplicity is at most $n$. For the reverse bound use the joint spectral resolution of $\mathbb Z^n$ on this centered space. The sets $z_j=z_0$ for $j\ne0$ have zero projection by weak mixing of $A_{e_j-e_0}$. Thus the cyclic permutation acts freely off a null set. A measurable selector and its rotations give $n$ orthogonal projections summing to the identity. They reduce $T$ and are permuted transitively by $A_r$, which commutes with $T$. The resulting restrictions of $U_T$ are equivalent and so $T$ has homogeneous multiplicity $n$ on its centered space.

Factor $R$ by the subgroup $H^\perp\le K$ annihilating $H$, that is, keep the base and take $z$ modulo $H^\perp$. This is a mixing factor with centered representation

$$
U_T|_{L^2_0(X)}\ \oplus\!
 \bigoplus_{0\ne h\in H} W_h .
$$

Translation by $d\in D$ on $X$ commutes with $T$ and conjugates $W_h$ to $W_{d\cdot h}$. Thus exactly one type occurs per orbit meeting $H$, distinct orbits giving singular types. The zero orbit gives $n$ and each other orbit contributes its number of points in $H$ by simplicity. This is precisely $E$, and its maximal type is singular.

Finally a nonatomic Bernoulli shift has homogeneous countably infinite Lebesgue multiplicity: take tensor products of basis functions with finite nonempty support in the time coordinates, choosing a one-coordinate orthonormal basis containing $1$. Their shift orbits form countably many bilateral shift bases. Use this alone for $E=\{\infty\}$ or take its product with the example for $E\setminus\{\infty\}$. The product is mixing. The new summand is homogeneous Lebesgue of infinite multiplicity, since tensoring a bilateral shift with any unitary $V$ is equivalent to a shift with a multiplicity space, via $e_k\otimes v\mapsto e_k\otimes V^{-k}v$ for the forward shift. Its type is singular to the previous part, so it adds only $\infty$. □

## AI Usage

OpenAI Dot developed the argument and drafted this note.

## References

1. A. Bashtanov. [Generic mixing transformations are rank 1](https://arxiv.org/abs/1203.6430). Mathematical Notes 93 (2013), 209–216.

2. A. I. Danilenko. [New spectral multiplicities for mixing transformations](https://doi.org/10.1017/S0143385710000672). Ergodic Theory and Dynamical Systems 32 (2012), 517–534. [Preprint, Problem (Pr2)](https://arxiv.org/pdf/0908.1640#page=1).

3. A. I. Danilenko. [A survey on spectral multiplicities of ergodic actions](https://arxiv.org/abs/1104.1961). Ergodic Theory and Dynamical Systems 33 (2013), 81–117.

4. V. V. Ryzhikov. [Mixing, rank, and minimal self-joining of actions with an invariant measure](https://doi.org/10.1070/SM1993v075n02ABEH003391). Russian Academy of Sciences. Sbornik Mathematics 75 (1993), 405–427.

5. V. V. Ryzhikov. [Simple Spectrum for Tensor Products of Mixing Map Powers](https://arxiv.org/pdf/1107.4745#page=6). arXiv:1107.4745 (2011), §4.

6. S. V. Tikhonov. [Mixing transformations with homogeneous spectrum](https://doi.org/10.1070/SM2011v202n08ABEH004185). Sbornik: Mathematics 202 (2011), 1231–1252.
