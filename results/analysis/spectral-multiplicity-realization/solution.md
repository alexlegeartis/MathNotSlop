# Spectral Multiplicities of Weakly Mixing Transformations

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026

## Abstract

Every nonempty subset of the positive integers, with or without the additional value infinity, occurs as the set of spectral multiplicities of a weakly mixing probability-preserving transformation. We use an auxiliary group action to prescribe one multiplicity on the base. We extend only a central element of this action, so that the nontrivial character spaces can have simple spectrum before grouping them into equivalence classes. Two rotation arguments give simplicity and spectral separation in the same space of equivariant cocycles. If infinity is not requested, the transformation can be chosen rigid.

## 1. The realization problem

For an invertible probability-preserving transformation $R$, write $U_R f=f\circ R$ and $L^2_0=L^2\ominus\mathbb C1$, with complex scalars. In a spectral representation of $U_R|_{L^2_0}$ over a measure $\sigma$ of maximal spectral type, let $m_R(z)$ be the fiber dimension. Put

$$
\mathcal M(R)=\{k\in\mathbb N\cup\{\infty\}:\sigma\{z:m_R(z)=k\}>0\},
 \qquad \mathbb N=\{1,2,\ldots\}.
$$

We address Danilenko's problem (Pr1) [2], also Problem 4 of Lemańczyk [4]. We prescribe the multiplicities, not the maximal spectral type.

**Theorem 1.** For every nonempty $E\subseteq\mathbb N\cup\{\infty\}$ there is an invertible weakly mixing transformation $R$ of a standard nonatomic probability space with $\mathcal M(R)=E$. If $\infty\notin E$, there is such an $R$ for which $U_R^{q_j}\to I$ strongly along a sequence $q_j\to\infty$.

This includes $\{3,4\},\{3,5\},\{3,7\}$ from [4, Problem 6]. The probability assumption matters: the corresponding general realization with infinite invariant measure is due to Danilenko and Ryzhikov [3].

We combine two earlier constructions. The auxiliary group method of Ageev [1] gives a central transformation $T=S^n$ of homogeneous multiplicity $n$ off the constants. The orbit construction of Danilenko [2, Lemmas A.4 and A.5] supplies a compact abelian group $D$ and a countable module encoding the remaining multiplicities. The key choice is to let $D$ commute with the entire auxiliary action but to specify a cocycle only for $T$. Requiring a cocycle for the entire group could carry the mechanism forcing multiplicity $n$ over to the twisted operators as well.

To see the role of this choice, consider a model in which $T$ rotates $n$ separate components and $S$ cycles them. The cocycle can be chosen independently on those components. On each one a cyclic approximation gives simple twisted spectrum. Different scalar weak limits of powers then separate their spectral types. Consequently a nontrivial twist can be simple on the whole space, although $T$ itself has multiplicity $n$. We transfer these properties by Baire category before taking the final compact extension.

## 2. Encoding the remaining multiplicities

First let $\varnothing\ne E\subseteq\mathbb N$, set $n=\min E$ and enumerate $E\setminus\{n\}$ as $p_1,p_2,\ldots$, stopping if necessary. In particular all $p_j>1$. We give the orbit construction explicitly.

**Lemma 2.** There exist a countable discrete abelian group $G$, a subgroup $H\le G$ and a continuous action by automorphisms of a compact metrizable procyclic group $D$ on $G$ such that

$$
\{|(D\cdot h)\cap H|:0\ne h\in H\}=E\setminus\{n\}.
$$

Every orbit in $G$ is finite.

*Proof.* Following [2, Appendix], put $r_j=\prod_{k<j}p_k$. Choose a finite field $B_j$ with an element $\zeta_j$ of multiplicative order $p_j$: take a sufficiently large extension of a prime field of characteristic coprime to $p_j$, with extension degree a multiple of the order of that prime modulo $p_j$. Use additive groups and put

$$
G=\bigoplus_j B_j^{r_j},\qquad
 H=\bigoplus_j(B_j\times\{0\}^{r_j-1}).
$$

On block $j$, let $u$ shift coordinates cyclically, multiplying the entry crossing from last to first by $\zeta_j$. Take $D$ to be the closure of the powers of $u$ in the product of the finite block automorphism groups. Write $D$ additively and denote its topological generator $u$ by $\delta$. For an empty list use trivial groups.

Every element of $G$ has finite support, so its $D$-orbit is precisely its finite $u$-orbit. If the last nonzero block of $h\in H$ is $j$, then $u^a h$ belongs to $H$ precisely when $r_j$ divides $a$. Indeed $u^{r_j}$ multiplies block $j$ by $\zeta_j$ and fixes every earlier block. Thus there are exactly $p_j$ points of this orbit in $H$, and every listed value occurs. ∎

Write $D_s$ for the image on the first $s$ blocks (all blocks if fewer), $m_s=|D_s|$, and $\pi_s:D\to D_s$ for the projection. These cyclic quotients separate points. Put $K=\widehat G$ and write $\chi_g$ for the character of $K$ indexed by $g\in G$. The dual automorphisms $\rho_d$ of $K$ are defined by

$$
\chi_g(\rho_d c)=\chi_{d\cdot g}(c).
$$

They form an action since $D$ is abelian. Throughout, compact groups carry normalized Haar measure. Define

$$
\lambda_g(c)=\int_D\chi_g(\rho_d c)\,dd
     =\frac{1}{|D\cdot g|}\sum_{g'\in D\cdot g}\chi_{g'}(c).
$$

Different orbits give distinct functions by character orthogonality. Also $\lambda_0\equiv1$, while for $0\ne h\in H$ some $c$ has $|\lambda_h(c)|<1$, since the squared $L^2(K)$ norm is $1/|D\cdot h|<1$. A fixed countable dense subset $C\subset K$ containing $0$ suffices to witness all these distinctions by continuity.

## 3. A space of actions and cocycles

Let $C_n=\mathbb Z/n\mathbb Z$ act on $\mathbb Z^n$ by cycling the standard basis vectors $e_1,\ldots,e_n$ in order. In

$$
\Gamma=\mathbb Z^n\rtimes C_n,\qquad r=(0,1),\qquad s=e_1r,
 \qquad t=s^n=e_1+\cdots+e_n,
$$

the element $t$ is central. We identify $\mathbb Z^n$ with its image in $\Gamma$.

Let $Y$ be a standard nonatomic probability space, $X=Y\times D$, and $L_d$ translation by $d$ on the second coordinate. Consider probability-preserving left actions $A$ of $\Gamma$ on $X$ commuting with all $L_d$ and free on the quotient $Y$. Here and below all maps are taken modulo null sets. An automorphism commuting with the translations has the form

$$
F(y,d)=(\bar F y,d+a(y)).
$$

Indeed its first coordinate and the difference between its second coordinate and $d$ are translation invariant, hence functions of $y$ alone by Fubini; the inverse gives the inverse quotient map.

Write $S=A_s$, $T=A_t$. Together with $A$ choose a measurable function

$$
\beta(y,d)=\rho_d b(y),\qquad b:Y\longrightarrow K.
$$

We call such functions equivariant. The function $\beta$ specifies the one-step cocycle for $T$; no relation with $S$ is imposed. On the full $L^2(X)$ define the unitaries

$$
W_g f(x)=\chi_g(\beta(x))f(Tx),\qquad g\in G .
$$

In particular $W_0=U_T$.

The space $\mathcal P$ of pairs $(A,\beta)$ is Polish. Indeed, use the usual weak topology on probability-space automorphisms, equivalently strong operator convergence of their Koopman unitaries. This is a Polish group: its Koopman image is closed in the unitary group, since strong limits there preserve indicators, constants and the measure algebra in both directions. The group laws and commutation requirements give closed conditions in a countable product. Passage to the quotient is continuous by restriction to functions of $y$. Freeness there is $G_\delta$: for each nonidentity element, the measure of its fixed set is the decreasing limit of the continuous probabilities that a point and its image agree on successively finer finite generating partitions. For the cocycle coordinate use $L^0(Y,K)$ with convergence in measure, equivalently convergence in measure of $\beta$ on $X$ by compactness and continuity of the action. The operators $W_g$ vary strongly continuously, as their multipliers are bounded and converge in measure.

Call a property generic if it holds on a dense $G_\delta$ set. The next two lemmas give the transfer principle we will use.

**Lemma 3.** For any free probability-preserving action of $\Gamma$ on a standard probability space, any integer $N\ge1$ and any $\varepsilon>0$, there is a measurable base $B$ whose translates by

$$
F_N=\{0,\ldots,N-1\}^n\times C_n
$$

are disjoint and cover measure greater than $1-\varepsilon$.

*Proof.* Write $FB$ for a union of translates. Suppose a region $U$ is already covered by disjoint towers of shapes $F_L$ with $L>M$. Set $Q=Y\setminus F_M^{-1}U$, writing $Y$ for the space of the action. Choose $B\subset Q$ with disjoint $F_M$-translates so that $Q\subset F_M^{-1}F_M B$ modulo null sets. To do so, partition $Q$ into countably many measurable pieces each having disjoint $F_M$-translates. Such pieces are obtained by specifying distinct atoms of a partition in a refining generating sequence of finite partitions for the images of a point under the elements of $F_M$; freeness makes this possible almost everywhere. Process the pieces successively, including every point whose $F_M$-translates avoid all levels already chosen in this step.

Since coordinate permutations preserve the boxes, for $L\ge M$ we have

$$
|F_M^{-1}F_L|=n(L+M-1)^n.
$$

Thus the new tower covers at least $2^{-n}\mu(Q)$ outside $U$. If the successive sizes decrease by a sufficiently large factor, then $(1+M/L)^n\le1+\eta$ for every previous $L$, with $\eta>0$ fixed in advance. Summing over the old towers gives $\mu(F_M^{-1}U)\le(1+\eta)\mu(U)$. The uncovered measure $a$ therefore decreases to at most $(1-2^{-n})a+2^{-n}\eta$ at this step.

Start with no towers and use a finite decreasing list of multiples of $N$, with the required ratios. After $k$ steps the remainder is at most $(1-2^{-n})^k+\eta$, which can be made smaller than $\varepsilon$. Finally, for each multiple $L$ of $N$,

$$
F_L=\bigsqcup_{a\in\{0,\ldots,L/N-1\}^n} F_N(Na,0).
$$

Indeed on each $C_n$-slice the block indices $a$ are merely permuted. Combining the translated bases now gives a single $F_N$-tower. ∎

**Lemma 4.** Every pair has dense orbit in $\mathcal P$ under the following operations:

$$
(A,\beta)\mapsto(FAF^{-1},\beta\circ F^{-1}),\qquad
 (A,\beta)\mapsto(A,\beta+\phi\circ T-\phi),
$$

where $F$ commutes with all $L_d$ and $\phi:X\to K$ is equivariant. In particular any nonempty $G_\delta$ condition preserved by these operations is generic.

*Proof.* For two actions take $F_N$-towers for their quotient actions by Lemma 3, trimming the bases to equal measure while retaining coverage above $1-\varepsilon$. Identify the two bases by any measure-space isomorphism, lifted by the identity on $D$. If this lift is $F_0$, define $F$ on the level indexed by $\gamma$ to be $A'_\gamma F_0 A_\gamma^{-1}$, where $A'$ is the target action. Identify the remainders in the same equivariant manner as the bases. The conjugated map for $g\in\Gamma$ agrees with the target on every lifted target level indexed by $\gamma$ with $g\gamma\in F_N$. For each fixed $g$ the proportion of such indices tends to one as $N\to\infty$, since left multiplication permutes coordinates and translates the box by a fixed vector. This gives the required approximation of actions.

For any fixed action the quotient $\bar T$ is aperiodic, since $t$ has infinite order. Take an arbitrarily tall tower for $\bar T$ with coverage arbitrarily close to one, using the case $\Gamma=\mathbb Z$ of Lemma 3. Given the difference $\Delta$ between the desired and current cocycles, set $\phi=0$ on the lifted base, then prescribe $\phi(Tx)=\phi(x)+\Delta(x)$ on successive levels, and put $\phi=0$ outside the tower. Equivariance follows since $T$ commutes with translations. The equation holds except on the top level and the remainder. Thus, given any product neighborhood of a target pair, the first operation places the action in its prescribed neighborhood, and the second places the cocycle in its own without changing the action. This proves density, and in particular density of equivariant coboundaries for each fixed action. ∎

The first operation conjugates the Koopman and twisted operators by the same coordinate change. The second leaves the action unchanged and conjugates each $W_g$ separately by multiplication by $\chi_g(\phi)$:

$$
W'_g=M_{\chi_g(\phi)}^{-1}W_gM_{\chi_g(\phi)}.
$$

### Spectral criteria

We record the elementary $G_\delta$ tests used below. A unitary $V$ has simple spectrum if and only if each finite list from a countable dense set of vectors is approximable to any prescribed accuracy by finite linear combinations of powers of $V$ applied to a single vector. These are countably many open conditions, taking rational tolerances. For necessity take a cyclic vector. For sufficiency, if the multiplicity were at least two on a set of positive spectral measure, choose two measurable orthonormal sections there, zero off it, normalized by the square root of the measure of the set. The sum of their squared errors from any common cyclic subspace is at least one, since that subspace is fiberwise at most a line. This contradicts the approximation test by density.

Weak mixing of a transformation is $G_\delta$ by the same method: on $L^2_0$ the Cesàro averages of squared absolute matrix coefficients must tend to zero on a countable dense set. These averages have limits by the mean ergodic theorem on the tensor product with the conjugate operator, and their vanishing is equivalent to the absence of eigenvectors. For any countable list of unitaries $V_i$ and fixed scalars $a_i$ of modulus at most one, the condition

$$
V_i^{k_j}\longrightarrow a_i I\quad\text{weakly for all }i
 \quad\text{along some common }k_j\to\infty
$$

is likewise $G_\delta$: require arbitrarily large exponents passing any finite initial list of matrix coefficient tests to any rational tolerance. These facts apply to strongly continuous families of unitaries.

Two operators with distinct scalar limits along the same sequence have mutually singular maximal spectral types. Indeed an intertwiner would intertwine the limits and so vanish, whereas overlap would give a nonzero intertwiner by the spectral theorem. A scalar weak limit of modulus less than one excludes eigenvalues.

## 4. The homogeneous base

We give two actions in the space just defined. First use the Bernoulli action of $\Gamma$ on $(D\times[0,1])^\Gamma$ with independent Haar and Lebesgue coordinates. Simultaneous translation of all $D$-coordinates commutes with the action. Use the $D$-coordinate at the identity as the fiber variable, subtracting it from all other $D$-coordinates. This identifies the space equivariantly with $Y\times D$, since the quotient is standard nonatomic. The quotient is free by the independent continuous labels. Every element of infinite order acts mixingly, by independence on finite sets of coordinates and approximation.

For the second action identify $Y$ with $\mathbb T\times C_n$, where $\mathbb T=\mathbb R/\mathbb Z$, and write $X$ in the order $(x,d,i)\in\mathbb T\times D\times C_n$. Fix an irrational $\alpha$ and choose real numbers $\theta_i$ summing to $\alpha$ such that $1$ and all $\theta_i$ are rationally independent. This is possible by choosing the first $n-1$ independent together with $1,\alpha$. Choose $d_i\in D$ summing to $\delta$. Let $A_r$ cycle the components $i$, let $A_{e_1}$ translate by $(\theta_i,d_i)$ on component $i$, and define the other $A_{e_j}$ by cyclic conjugation. They commute. To check freeness on the quotient, an element $(a,\ell)$ with $\ell\ne0$ changes the component. For $\ell=0$ and $a\ne0$, its action on component $i$ shifts the circle by $\sum_{j=1}^n a_j\theta_{i-j+1}$ with indices read modulo $n$. This is nonzero modulo one by rational independence. In contrast to the individual basis elements, $T$ acts on each component by the same translation

$$
T_0(x,d)=(x+\alpha,d+\delta).
$$

Its eigenvalues $e^{2\pi i k\alpha}\eta(\delta)$, indexed by $(k,\eta)\in\mathbb Z\times\widehat D$, are all distinct: $\delta$ generates a dense subgroup and each character of $D$ factors through a finite quotient. In particular $T_0$ is ergodic.

**Proposition 5.** Generically $T$ is weakly mixing and $U_T|_{L^2_0(X)}$ has homogeneous multiplicity $n$.

*Proof.* In the rotation action $U_S$ is simple. For each Fourier character of $\mathbb T\times D$ the $n$ copies on the components form a weighted cycle under $U_S$. Its $n$th power is multiplication by the corresponding eigenvalue of $U_{T_0}$. It has $n$ distinct eigenvalues, and different cycles have disjoint eigenvalues. By Lemma 4, simplicity of $U_S$ is generic. By the Bernoulli action and the same lemma, $T$ and all $A_{e_j-e_1}$, $2\le j\le n$, are generically weakly mixing.

On the intersection of these generic sets the multiplicity of $U_T=U_S^n$ is at most $n$, by grouping the powers of a cyclic vector for $U_S$ modulo $n$. For the reverse bound use the joint spectral resolution of the commuting $U_{A_{e_j}}$ on $L^2_0(X)$ over the $n$-torus. Each set $z_j=z_1$ for $j>1$ has zero spectral projection, since its range would be fixed by $U_{A_{e_j-e_1}}$. Thus cyclic permutation of the $n$ spectral coordinates acts freely off a null set. Select one point of each free orbit measurably, for instance the lexicographic minimum. The $n$ rotated selections give orthogonal projections summing to the identity, permuted by $U_{A_r}$ by the group relations. Their ranges reduce $U_T$, and its restrictions are unitarily equivalent since $t$ is central. The multiplicity is therefore a multiple of $n$ almost everywhere, as in [2, Section 5]. ∎

## 5. Simple and disjoint twisted spectra

The next two lemmas concern the fixed rotation action, not the whole space $\mathcal P$. Write $W_{g,i}$ for the restriction of $W_g$ to component $i$, equipped with its normalized measure. All genericity statements here are in $L^0(Y,K)$ for the cocycle parameter $b$ alone.

Choose the irrational $\alpha$ so that there are reduced fractions $a_j/q_j$ with

$$
q_j\to\infty,\qquad q_j\ge m_j,\qquad
 \gcd(q_j,m_j)=1,\qquad |\alpha-a_j/q_j|<q_j^{-10}.
$$

For example, for each $j$ the intervals of the indicated radii around reduced fractions with prime denominator larger than $m_j+j$ form a dense open union. Intersect these unions and exclude the rationals.

**Lemma 6.** For a generic cocycle all $W_{g,i}$ have simple spectrum.

*Proof.* Fix $g,i$, a finite list of bounded test functions on this component and a tolerance in the simplicity test. For large $j$ put $q=q_j$, $m=m_j$, and partition $\mathbb T\times D$ into $qm$ cells by the $q$ equal half-open circle intervals and the fibers of $\pi_j$. Conditional expectations onto these partitions approximate the tests in $L^2$: continuous functions are dense, and the cell diameters tend to zero in a compatible product metric. Approximate any given $b(\cdot,i)$ in measure by a function constant on each of the $q$ intervals, leaving the other components unchanged. This is possible for all large $q$ by approximation by finite-valued functions constant on intervals. The resulting multiplier

$$
w(x,d)=\chi_g(\rho_d b(x,i))
$$

is constant on cells, because $d\cdot g$ depends only on $\pi_j(d)$ once the blocks supporting $g$ are included.

Let $V$ have this multiplier but replace $\alpha$ by $a_j/q$ in $T_0$, and write $W$ for the operator with the actual rotation and this same multiplier. The rational translation permutes the cells in a single cycle, since the two coordinate cycles have coprime lengths $q,m$. For one fixed cell $B$, the vectors $V^k1_B$, $0\le k<qm$, are the distinct cell indicators times unimodular scalars. A conditional expectation of any test $f$ is therefore a linear combination of them with coefficients bounded by $\|f\|_\infty$.

For $0\le k<qm$, the values $W^k1_B$ and $V^k1_B$ agree unless at some step $0\le h\le k$ the two circle positions occupy different intervals. The measure of this exception is at most

$$
2q\sum_{h=0}^{k}h|\alpha-a_j/q|
 \le 2q(qm)^2q^{-10}\le 2q^{-5}.
$$

The pointwise difference is at most two. Hence replacing $V^k1_B$ by $W^k1_B$ in the linear combination costs at most $2\sqrt{2}\|f\|_\infty qm q^{-5/2}$ in $L^2$, tending to zero. This proves density of each open approximation test with bounded functions from a countable dense set. Intersect over the tests, $g$ and $i$. ∎

**Lemma 7.** For a generic cocycle and each tuple $(c_i)_{i\in C_n}\in C^n$, there is a common sequence of exponents tending to infinity along which

$$
W_{g,i}^{k_j}\longrightarrow \lambda_g(c_i)I\quad\text{weakly for all }g,i.
$$

The sequence may depend on the tuple.

*Proof.* Fix a tuple. Take integers $q\to\infty$ with $(q\alpha,q\delta)\to(0,0)$ in $\mathbb T\times D$, possible by recurrence of translations on compact groups. Then $U_{T_0}^q\to I$ strongly by continuity of translations.

For the circle rotation by $\alpha$, choose a tower of height $q^2$ covering more than $1-1/q$ of the circle, by Lemma 3. Number its levels $0,\ldots,q^2-1$. Define an equivariant cocycle $\beta_q$ on the product as follows. On level $h$ divisible by $q$ put

$$
\beta_q(x,d,i)=\rho_{d-h\delta}c_i;
$$

put zero elsewhere. Its support has measure at most $1/q$, so $\beta_q\to0$ in measure.

For a point starting at level $0\le h\le q^2-q$, the $q$ consecutive levels contain just one marked level $h+a$. At that level the fiber coordinate is $d+a\delta$. Hence

$$
\sum_{v=0}^{q-1}\beta_q(T^v(x,d,i))
   =\rho_{d+a\delta-(h+a)\delta}c_i
   =\rho_{d-h\delta}c_i.
$$

Thus the formula applies outside a set of measure at most $2/q$. Denote the character $\chi_g$ of the sum on the left by $P_{q,g,i}(x,d)$. Its mean tends to $\lambda_g(c_i)$ by Haar integration in $d$ on each valid level. Also

$$
\|P_{q,g,i}\circ T_0-P_{q,g,i}\|_2\longrightarrow0,
$$

because the formula is unchanged under one more step except on the remainder and the top $q$ levels. Every weak $L^2$ limit point is therefore constant by ergodicity of $T_0$, and its mean determines that constant. As $|P_{q,g,i}|=1$, density of $L^2$ in $L^1$ yields convergence against all $L^1$ tests. Combining with strong convergence of $U_{T_0}^q$ gives

$$
W_{g,i}(\beta_q)^q=M_{P_{q,g,i}}U_{T_0}^q
       \longrightarrow \lambda_g(c_i)I\quad\text{weakly}.
$$

Here the cocycle has varied with $q$. To pass to a single cocycle, take any open test for the required weak limits: finitely many matrix coefficients and indices, a positive tolerance, and a lower bound on the exponent. The test is met by $\beta_q$ for all sufficiently large $q$. It is also met eventually by $\beta_q+\phi\circ T-\phi$ for any fixed equivariant $\phi$, since the conjugating multiplication operators preserve the components and do not depend on $q$. These cocycles approach the coboundary in measure. Equivariant coboundaries are dense by Lemma 4, so each open test is dense. The countable intersection over tests and tuples proves the lemma. ∎

**Proposition 8.** Generically in $\mathcal P$, every $W_h$ with $0\ne h\in H$ is simple on $L^2(X)$. Moreover for each $c\in C$ there is a sequence $k_j\to\infty$ along which $W_g^{k_j}\to\lambda_g(c)I$ weakly for every $g\in G$.

*Proof.* In the rotation action take a cocycle satisfying both lemmas. For $0\ne h\in H$ and distinct components $i,i'$, use a tuple with $c_i=0$ and $|\lambda_h(c_{i'})|<1$. Lemma 7 separates the spectral types of $W_{h,i}$ and $W_{h,i'}$. Their pairwise disjointness and Lemma 6 give simplicity of the full direct sum $W_h$. Taking constant tuples $c_i=c$ gives the asserted scalar limits on the full space. All the conditions to be transferred are now on the single fixed space $L^2(Y\times D)$: the projection to a rotation component is no longer involved. In particular it is the full $W_h$ to which we apply the cyclic approximation test. The operators depend strongly continuously on the pair, so the full-space conditions are $G_\delta$. They are invariant under the operations of Lemma 4, hence generic. ∎

## 6. The compact extension

*Proof of Theorem 1.* First take $\varnothing\ne E\subseteq\mathbb N$ and a pair satisfying Propositions 5 and 8, possible by the Baire category theorem. Let

$$
H^\perp=\{c\in K:\chi_h(c)=1\text{ for every }h\in H\}.
$$

On $X\times(K/H^\perp)$ with product probability measure define

$$
R(x,z)=(Tx,z+\beta(x)+H^\perp).
$$

This map is invertible and measure preserving. The character group of the quotient is $H$, so Fourier expansion in the last variable gives

$$
U_R|_{L^2_0}\ \simeq\
 U_T|_{L^2_0(X)}\ \oplus\
 \bigoplus_{0\ne h\in H}W_h.
$$

In fact the function $f(x)\chi_h(z)$ is sent to $(W_h f)(x)\chi_h(z)$.

If $h'=d\cdot h$, then $W_h$ and $W_{h'}$ are conjugate by pullback under $L_d$, since $\beta(L_dx)=\rho_d\beta(x)$ and $TL_d=L_dT$. This comparison is on $L^2(X)$; we do not need $H$ to be $D$-invariant. If $h,h'$ are in distinct orbits, including the case $h'=0$, choose $c\in C$ with $\lambda_h(c)\ne\lambda_{h'}(c)$. Proposition 8 then gives spectral disjointness. Each $W_h$ with $0\ne h\in H$ has no eigenvalues, by choosing $c$ with $|\lambda_h(c)|<1$. Thus $R$ is weakly mixing.

The base contributes exactly $n$. On the spectral type of any nontrivial orbit meeting $H$, there is one copy of a simple operator for each of its points in $H$. Distinct orbits contribute on mutually singular types, so Lemma 2 yields $\mathcal M(R)=E$. Using $c=0$ in Proposition 8 gives a common weak limit $I$ on every summand. This implies strong convergence there by unitarity, and on the whole direct sum by density of finite sums. In particular the spectral type is singular with respect to Lebesgue measure: on any absolutely continuous part the matrix coefficients would tend to zero by the Riemann–Lebesgue lemma.

If $\infty\in E$ and $E\setminus\{\infty\}\ne\varnothing$, take the product of the transformation just constructed for $E\setminus\{\infty\}$ with a fair two-sided binary Bernoulli shift. On the shift's mean-zero space, products of signs over nonempty finite subsets of $\mathbb Z$ form an orthonormal basis. Translation has countably infinitely many orbits of these subsets, each a bilateral shift. Tensoring a bilateral shift with any unitary $V$ gives a shift of the same kind with a multiplicity space: the basis fibers at index $j$ can be identified using $V^j$. Hence the added part has Lebesgue type and homogeneous infinite multiplicity, disjoint from the singular part already present. The product remains weakly mixing. For $E=\{\infty\}$ the Bernoulli shift alone suffices. ∎

### The first two-value example

For $E=\{3,4\}$ one has $n=3$ and can take $G=H=\mathbb F_5$ additively, with $\delta$ acting by multiplication by $2$. The four nonzero characters of $K$ form a single orbit. The base contributes a homogeneous triple, and the other spectral type carries four copies of one simple operator. In particular the latter multiplicity is four, not twelve: simplicity in Proposition 8 was proved before the four equivalent copies were added.

## AI Usage

OpenAI Dot developed the argument and drafted this note.

## References

1. O. N. Ageev. The homogeneous spectrum problem in ergodic theory. Inventiones Mathematicae 160 (2005), 417–446.

2. A. I. Danilenko. [A survey on spectral multiplicities of ergodic actions](https://doi.org/10.1017/S0143385711000800). Ergodic Theory and Dynamical Systems 33 (2013), 81–117. [Preprint, (Pr1)](https://arxiv.org/pdf/1104.1961#page=2), Section 5 and Appendix.

3. A. I. Danilenko and V. V. Ryzhikov. [Spectral multiplicities for infinite measure preserving transformations](https://arxiv.org/abs/0905.3486). Functional Analysis and Its Applications 44 (2010), 161–170.

4. M. Lemańczyk. [On some spectral problems in ergodic theory](https://www-users.mat.umk.pl/~mlem/files/Le2019spectral.pdf). Author's version, Problems 4 and 6, pp. 4 and 12.
