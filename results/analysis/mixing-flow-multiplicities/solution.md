# Spectral Multiplicities of Mixing Flows and All Their Nonzero Time Maps

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026

## Abstract

For any nonempty set of positive integers, possibly augmented by infinity, we construct a mixing probability-preserving flow with exactly those spectral multiplicities, both as a flow and at every nonzero time. We use a mixing rank-one transformation with simple symmetric square. Different suspension heights separate spectral types in one approximation. Equal heights in a second approximation exclude all nonzero frequency translations. To retain mixing, we approximate each model by a marked Poisson shift and control matrix coefficients uniformly over the entire real line.

## 1. The question

For a probability-preserving flow $R=(R_t)_{t\in\mathbb R}$ let $U(t)f=f\circ R_t$. Write $\mathcal M(R)$ for the essential values of the spectral multiplicity on the complex space $L^2_0=L^2\ominus\mathbb C1$, with characters $t\mapsto e^{2\pi i t\xi}$. Write $\mathcal M(R_t)$ for the analogous set for one time map. Mixing means that $\langle U(t)f,g\rangle\to0$ as $|t|\to\infty$ for all $f,g\in L^2_0$.

**Theorem 1.** For each nonempty $E\subseteq\{1,2,\ldots\}\cup\{\infty\}$ there is a mixing flow on a standard nonatomic probability space such that

$$
\mathcal M(R)=\mathcal M(R_t)=E \qquad(t\ne0).
$$

If $\infty\notin E$ the flow and its nonzero time maps can be chosen with singular maximal spectral type.

Danilenko and Lemańczyk [4, Theorem 0.1] proved the simultaneous assertion for weak mixing when $E\subseteq\mathbb N$ meets $\{1,2\}$. Danilenko and Solomko [5] constructed weakly mixing flows with any single finite multiplicity. Ryzhikov and Troitskaya [10, p. 1] asked about arbitrary homogeneous multiplicities for mixing flows and obtained multiplicity two. The time-one conclusion also addresses the mixing realization problem in [2, p. 1, (Pr2)]. We do not prescribe the full spectral type.

The proof uses two separate density arguments. In the first a cyclic permutation forces multiplicity $n=\min E$ on the base, and a compact extension adds the other multiplicities. We separate the continuous types of finitely many copies of a single map by varying their return times. In the second we need only the spectral type, not the multiplicity. We give all copies the same short return time and use simplicity of a symmetric square to exclude spectral overlap with a compact family of nonzero frequency translates.

The approximating suspensions do not mix. In both arguments we use the idea of Tikhonov [11]: meet a finite spectral test outside the mixing space, then return to it without losing the test. The return here uses an independently marked Poisson process. The essential estimate in Lemma 6 covers *all real lags* with one choice of conjugacy.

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
P=\mathbb Z^n\rtimes C_n,\qquad \Gamma=\mathbb R\times P,\qquad s^t=(t,1_P).
$$

On a fixed standard nonatomic probability space $Y$, take a probability-preserving left action $a$ of $\Gamma$ and a $D$-valued cocycle $v_\gamma$, so

$$
A_\gamma(y,d)=(a_\gamma y,d+v_\gamma(y))
$$

is an action on $X=Y\times D$. Write $T_t=A_{s^t}$. Extend just this central flow to $Y\times J$ by

$$
R_t(y,j)=(a_{s^t} y,jQ_t(y)),\qquad Q_t(y)=(v_{s^t}(y),b_t(y)).
$$

Thus $Q_{t+u}(y)=Q_t(y)Q_u(a_{s^t}y)$. We do not require a full lift of $\Gamma$ to $Y\times J$. For $g\in G$ put

$$
W_g(t)f(y,d)=\chi_g(\rho_d b_t(y)) f(T_t(y,d)).
$$

The Fourier expansion in $K$ identifies $U$ with $\bigoplus_{g\in G}W_g$ on copies of the same fixed $L^2(X)$; $W_0$ is the Koopman representation of $T$.

Use continuous actions into the Polish group of measure-algebra automorphisms with the weak topology, and continuous maps into $L^0$ with convergence in measure for the multipliers. Identities hold modulo null sets for each parameter. Spatial realizations of the final flow are available by Mackey's point realization theorem [7]. The space of data $(a,v,Q)$ is Polish in the ordinary topology of uniform convergence on compact parameter sets in compatible complete metrics. Indeed these identities are closed: joint continuity of composition with a measurable function follows by approximation with simple functions. The unitaries vary strongly continuously, locally uniformly in time, by approximation with bounded functions continuous in the fiber.

An isomorphism $\phi$ of quotient spaces and a measurable $q:Y\to J$ transport data via

$$
(y,j)\mapsto(\phi(y),j q(y)),\qquad
 (y,d)\mapsto(\phi(y),d+\pi q(y)).
$$

The transported data have the same form. The first isomorphism preserves the Fourier summands, since it adds a function of $(y,d)$ to the $K$-coordinate. Thus it conjugates the $W_g$ separately.

Let $\mathcal M$ consist of data with $R$ mixing. Strengthen the ordinary topology on $\mathcal M$ by uniform convergence on $\mathbb R$ of $\langle U(t)f,g\rangle$ on a countable dense list of bounded centered test vectors. This is Polish. Indeed, the graph of these coefficients in the ordinary space times a countable product of $C_0(\mathbb R)$ spaces is closed by continuity at each $t$ and the mixing criterion on a dense list.

**Lemma 3.** Each of the following is $G_\delta$ in the ordinary topology: simplicity of one $W_g$; simplicity of the joint representation of $T$ and $A_r$; mutual singularity of two specified maximal spectral types; weak mixing of a specified $A_p$; and singularity of the maximal type of $U$ to all its translations by $b$ in a prescribed compact subset of $\mathbb R\setminus\{0\}$.

*Proof.* For simplicity require any finite list of vectors from a countable dense set to be approximable to a prescribed positive rational tolerance by finite linear combinations of translates of one common vector. Each test is open. If multiplicity is at least two on a positive-measure set, two fiberwise orthonormal sections there, extended by zero and normalized in $L^2$, have sum of squared errors at least one from any common cyclic subspace, since it is fiberwise at most a line. This proves sufficiency, and necessity follows from a cyclic vector.

A representative of maximal type is a sum of spectral measures of a dense list of unit vectors with summable positive weights of total one. It varies weakly continuously by the continuity theorem for characteristic functions. Mutual singularity of probability measures $\mu,\nu$ is equivalent to $\inf_{0\le f\le1}(\mu(f)+\nu(1-f))=0$ with $f$ continuous, by regularity. The infimum is upper semicontinuous also when $\nu$ is a translate of $\mu$ by a variable $b$. Its maximum over a fixed compact range of $b$ is still upper semicontinuous, giving the stated countable tests. Weak mixing is tested by Cesàro averages of squared absolute matrix coefficients on a countable dense list on $L^2_0$: the limits exist by the mean ergodic theorem on the tensor product with the conjugate, so arbitrarily late small averages suffice. □

## 3. The two approximating models

Throughout use one mixing rank-one transformation $C$ on a standard nonatomic probability space $\Omega$ with simple symmetric square on $L^2_0(\Omega)$, by Ryzhikov [9, Theorem 4.1]. It has simple centered spectrum by rank one: level indicators on an approximating tower are translates of one base indicator, and such towers approximate each finite list. Also $C$ mixes to all orders by [8].

**Lemma 4.** The centered maximal spectral type $\sigma$ of $C$ is singular to its rotation by each $\omega\ne1$ on the circle. In particular $\sigma$ is singular to Haar measure.

*Proof.* On $L^2_{\rm sym}(\sigma\otimes\sigma)$ the operator of multiplication by $z_1 z_2$ has simple spectrum. Multiplication by $z_1+z_2$ commutes with it, hence by the simple spectral theorem

$$
z_1+z_2=F(z_1 z_2)\quad\text{almost everywhere}
$$

for some Borel function $F$. If a nonzero finite measure $\nu$ satisfies $\nu\ll\sigma$ and its rotation by $\omega$ is also absolutely continuous relative to $\sigma$, both pairs $(x,\omega y)$ and $(\omega x,y)$ satisfy the identity for $\nu\otimes\nu$-almost every $(x,y)$. This gives $(1-\omega)(x-y)=0$, impossible since mixing makes $\sigma$ atomless. Finally any nonzero absolutely continuous part would overlap its sufficiently small rotations by continuity of translation in $L^1$. □

### The suspension mixture

Use $M$ equally weighted components $l=1,\ldots,M$ with quotient

$$
C_n\times\Omega\times[0,h_l),\qquad h\le h_l\le 2h,
$$

and normalized product measure. At $(l,i,x,u)$ time $t$ takes $x$ to $C^k x$ and $u$ to $u+t-kh_l$, where $k=\lfloor(u+t)/h_l\rfloor$. The element $r$ cycles $i$; $e_j$ takes $x$ to $C^{q_{l,j-i}}x$ for positive integers $q_{l,j-i}$. These transformations satisfy the group relations.

The extended flow multiplies the fiber on the right by $(\tau,c_{li})^k$, where $\tau\in D$ and $c_{li}\in K$ are arbitrary. Take $v_p=0$ for $p\in P$, so all the required projections are consistent. The formulas are continuous in the weak and convergence-in-measure topologies, since short time translations cross a roof on a set of small measure. The integer speeds, not the fiber constants, will control overlaps between the source coordinates.

### The Poisson model

Take a stationary Poisson process on $\Gamma$ of intensity $c>0$ times Lebesgue measure times counting measure. Attach independent marks to each event: a Haar element of $J$, a continuous uniform priority, a sample from $Y$, and a second independent Haar element of $J$. Translate positions by left multiplication. The action commutes with the simultaneous left translation of all first marks by $J$.

Use as fiber coordinate the first mark of the first event at nonnegative time on the identity line of $P$. Divide every first mark on the left by this reference mark to obtain the quotient coordinates; retain the other marks and positions there. Conditional on the positions, the reference is independent Haar with respect to the relative marks and remaining labels. The quotient is standard nonatomic. The fiber multiplier for $\gamma$ is the inverse old reference times the new one, hence is a function only of the positions and relative first marks. These formulas give a full lifted action. Project the multipliers to $D$ and keep the full multipliers for the central flow. All formulas are defined on the invariant set where each line has locally finite, two-sided unbounded event times without ties.

The action is continuous: for bounded observables of counts in finitely many bounded intervals with prescribed mark sets, a small translation alters a count only if an event lies in a set of vanishing intensity. Such observables span a dense subspace. Continuity of the multipliers in measure follows as well, since a short translation rarely changes the reference event. The extended flow is mixing by independence on disjoint windows. Every infinite-order $A_p$ is mixing as a factor of the Poisson shift in direction $p$, by the same argument. Thus $\mathcal M$ is nonempty.

### Finite labels in the suspension model

We need finitely many nearly independent labels at arbitrary distinct times, with an error independent of the times. This role of almost independent sets in the topology of mixing is familiar from [1]. We give a direct argument for our source. Mixing of all orders enters only in this argument, twice: in the uniform bound on sign moments and in separating delayed copies. The transfer construction itself needs only two-point mixing of the final flow.

**Lemma 5.** Suppose $B$ mixes to all orders on a nonatomic probability space. For integers $b,m\ge1$ and $\varepsilon>0$ there is a measurable function into $\{-1,1\}^b$ whose values at any at most $m$ distinct iterates of $B$ have law within $\varepsilon$ in total variation of independent uniform labels.

*Proof.* Take $f$ with values $\pm1$ of equal probability. For any $1\le h\le m$ and distinct integers $t_1,\ldots,t_h$,

$$
\left|\int\prod_{i=1}^h f(B^{t_i}x)\,dx\right|\le\theta<1
 \tag{*}
$$

for a common $\theta$. Equality with one for a single pattern would impose a deterministic signed product relation at every translate almost surely. Given the intervening entries, either endpoint of the pattern determines the other. Thus the bi-infinite sign sequence is periodic with uniformly bounded period by the finite number of states, contradicting mixing and balance. A singleton is immediate. For uniformity, pass in any sequence of patterns to a subsequence with each pairwise time difference fixed or diverging in modulus. The fixed-difference clusters factor in the limit by mixing of all orders, and each nonempty cluster has absolute expectation less than one.

For each output bit allocate a separate block of $M$ distinct positive integer indices $j$, disjoint across bits, and take as that bit the product of $f(B^{N2^j}x)$ over its block. We bound any nonempty mixed moment involving the output bits at at most $m$ distinct query times. Along a sequence $N\to\infty$, pass to a subsequence fixing the choice of bits at each query and having every pairwise difference of expanded times $t_i+N2^j$ fixed or diverging in modulus.

For each ordered pair of distinct queries $i,i'$, there is at most one ordered pair $j\ne j'$ for which

$$
t_i-t_{i'}+N(2^j-2^{j'})
$$

stays bounded: nonzero ordered differences of powers of two are distinct. Thus at most $2m^2$ indices $j$ interact with any other index in fixed-difference clusters. At least $M-2m^2$ used indices remain. For each such index its queries have distinct times, so its limiting contribution, after factoring the clusters, has modulus at most $\theta$ by (*). All other factors have modulus at most one. The limsup of the absolute moment, uniformly in query times, is therefore at most $\theta^{M-2m^2}$. Take $M$ large and then $N$ large. Fourier inversion on the finite sign cube gives the assertion. □

## 4. Transport at all real lags

For target data write $Q_{s^t}=Q_t$ and define the auxiliary lift

$$
Q_{s^t p}(y)=(v_p(y),0)Q_t(a_p y).
$$

It projects to $v_{s^t p}$ and satisfies the only full compatibility needed:

$$
Q_{s^t\gamma}(y)=Q_\gamma(y)Q_t(a_\gamma y).
 \tag{1}
$$

Use primes for the analogous objects in a source.

**Lemma 6.** Fix target data $(a,v,Q)$, an ordinary neighborhood, finitely many bounded centered coefficient tests $(f,g)$ on $Y\times J$, a tolerance $\varepsilon>0$, and $A>0$. Either source admits a transport into that neighborhood with

$$
\left|\langle \widetilde U(t)f,g\rangle-p(t)\langle U(t)f,g\rangle\right|<\varepsilon
 \quad(t\in\mathbb R),
 \qquad 0\le p(t)\le1,\qquad p(t)>1-\varepsilon\quad (|t|\le A),
 \tag{2}
$$

where $\widetilde U$ is the transported extended representation and $U$ the target.

In the suspension mixture one may choose $M$ sufficiently large and $h$ sufficiently small, then use any heights in $[h,2h]$ and any constants $\tau,c_{li}$, choosing the integer speeds sufficiently separated. For finitely many additional bounded tests $w$ on $Y\times D$ we may require

$$
\left\|\mathbb E[w\circ F_D\mid l,i,u,d]-\mathbb E w\right\|_2<\varepsilon,
 \qquad F_D(x,d)=(\phi(x),d+\pi q(x)),
 \tag{3}
$$

where $(\phi,q)$ is the transport from the mixture.

*Proof.* An ordinary neighborhood is tested by finitely many measurable quotient sets and the multipliers in measure, for a finite list $P_0\subset P$ and all $|t|\le T$ with $T\ge A$. Indeed joint continuity of composition reduces general compact sets to these two kinds of tests. Take $F_0\subset P$ finite with

$$
|F_0\cap p^{-1}F_0|/|F_0\cup p^{-1}F_0|
$$

as close to one as needed for all $p\in P_0$. Large cubes in $\mathbb Z^n$ times $C_n$ work. Choose a window length $L$ much larger than $T+1$. We first describe an ideal sampling rule, then its implementation in both sources.

*A common center.*
At each source quotient point $x$ there will be a list of candidates, called centers, with displacements $\gamma=s^v p$ such that $x=a'_\gamma z$ for the corresponding center $z$. Each candidate carries a priority, a sample $y_z$ from $Y$ and a Haar element $j_z$ of $J$. In the ideal calculation these triples are independent at different centers, with independent continuous uniform priorities. Choose the candidate of least priority. Round the time of its displacement down to a grid of spacing $h_*$, constant on each source component and at most $2h$, writing

$$
\bar\gamma=s^{h_*\lfloor v/h_*\rfloor} p.
$$

Use the tentative image and fiber adjustment

$$
y(x)=a_{\bar\gamma}y_z,\qquad
 q(x)=Q'_\gamma(z)^{-1}j_z Q_{\bar\gamma}(y_z).
 \tag{4}
$$

Only the target uses the rounded displacement. Source multipliers in (4) are fixed conditional on the positions and relative first marks in the Poisson case, or on the component, phase, height and displacements in the mixture.

For any prescribed starting fiber $j$, the pair $(y(x),j q(x))$ has target product law in this calculation, even given the chosen displacement. For the pair $x,a'_\lambda x$, when both points use the same center, their displacements are $\gamma,\lambda\gamma$. For $\lambda=s^t$ put

$$
\Delta=h_*\big(\lfloor(v+t)/h_*\rfloor-\lfloor v/h_*\rfloor\big).
$$

Then $|\Delta-t|<h_*$ and $\overline{\lambda\gamma}=s^\Delta\bar\gamma$. By (1) we obtain exactly

$$
y(a'_\lambda x)=a_{s^\Delta}y(x),\qquad
 Q'_t(x)q(a'_\lambda x)=q(x)Q_\Delta(y(x)).
 \tag{5}
$$

For $\lambda\in P_0$ rounding commutes with left multiplication by $\lambda$, so

$$
y(a'_\lambda x)=a_\lambda y(x),\qquad
 v'_\lambda(x)+\pi q(a'_\lambda x)=\pi q(x)+v_\lambda(y(x))
 \tag{6}
$$

by the $D$-cocycle identity.

On different centers the two images have independent product laws, even with the source starting fiber fixed and its second value advanced by the source multiplier. Their contribution to a centered coefficient is zero. On a common center the coefficient is the target coefficient at $\Delta$, differing from the one at $t$ by at most

$$
\|g\|_2\sup_{|r|\le 2h}\|U(r)f-f\|_2 .
 \tag{7}
$$

This bound tends to zero uniformly over all real $t$ by strong continuity and unitarity.

*Poisson windows.*
The candidates are the events $\gamma$ in $F=[0,L)\times F_0$, with $z=a'_{\gamma^{-1}}x$. Use the actual last three marks and $h_*=h$. In the coordinates of $x$, the second window is $\lambda^{-1}F$. If a window is empty, use the labels of the reference event with formal displacement the identity for that point, charging the whole pair as an error. Conditional on positions and relative first marks the sampling rule is exact. The source correction in (4) is defined even at an event time by the explicit reference rule; it does not depend on the three sampling marks.

Put $V=|F|$, $I=|F\cap\lambda^{-1}F|$, and $W=2V-I$. Conditional on a nonempty union its least-priority event is distributed uniformly there. Thus

$$
\mathbb P(\text{common event in the two windows})=(1-e^{-cW})I/W.
$$

Take this as $p(t)$ at $\lambda=s^t$. Here $I=|F_0|\max(L-|t|,0)$; for $\lambda\in P_0$ the intersection is $L|F_0\cap\lambda^{-1}F_0|$. Both probabilities are as close to one as desired on the prescribed tests when $F_0,L$ and then $c$ are sufficiently large. Empty windows cost at most $2e^{-cV}\|f\|_\infty\|g\|_\infty$ at every lag. Apart from (7) this is the only error in the tentative coefficient.

*Suspension windows.*
In component $l$ take $h_*=h_l$, $N_l=\lceil L/h_l\rceil$, and

$$
F_l=\{0,\ldots,N_l-1\}\times F_0\subset\mathbb Z\times P.
$$

At height $u$ take displacement $s^{u+a h_l}p$ for each $(a,p)\in F_l$. The centers are now at height zero in the explicit suspension. The source multipliers use the suspension formulas on this section. Under $s^t$ the return index advances by $k=\lfloor(u+t)/h_l\rfloor$, so the second index set in the coordinates of the first point is $F_l-(k,0)$, where subtraction affects only the integer coordinate. On a common center $\Delta=k h_l$. Use for $p(t)$ the average over $l,u$ of

$$
\frac{\max(N_l-|k|,0)}{2N_l-\max(N_l-|k|,0)}.
$$

This is the ideal probability of a common index, and tends uniformly to one for $|t|\le T$ as $L$ grows with $h\le1$. For $\lambda\in P_0$ the corresponding probability is the overlap ratio of $F_0$ and $\lambda^{-1}F_0$.

We check that extra identifications of indices in this source have small probability. Write $p=(w,r^b)$ with $w\in\mathbb Z^n$. At $(l,i,\omega,u)$ the center for $(a,p)$ has phase $i-b$ and $\Omega$-coordinate

$$
C^{-a-\sum_j w_j q_{l,j-i}}\omega .
$$

Choose $q_{l,j}=B^{n(l-1)+j+1}$, using representatives $0,\ldots,n-1$. At sufficiently large $B$ all formal indices in $F_l$ and its unions with the finitely many translates for $P_0$ give distinct pairs of phase and integer exponent: bounded digits cannot cancel a nonzero leading digit. The corresponding points are distinct almost surely since $C$ is aperiodic.

For an arbitrary real lag $t$ an extra coincidence requires matching phases and

$$
k=a'-a+\sum_j (w'_j-w_j)q_{l,j-i}
$$

for two indices in $F_l$. If $w=w'$ it is a formal coincidence. Otherwise, with $D_0\ge 1$ bounding all digit differences including $a'-a$, large $B$ ensures

$$
\tfrac12 B^{n(l-1)+1}\le |k|\le 2D_0 B^{nl}.
$$

Since $|k h_l-t|<h_l$ and $h_l\in[h,2h]$, this forces

$$
h\big(\tfrac12 B^{n(l-1)+1}-1\big)
 \le |t|\le 2h(2D_0 B^{nl}+1).
$$

These intervals are disjoint in $l$ for large $B$. Thus for each $t$ the ignored mass is at most $1/M$, uniformly over all heights and lags. The cost in (2) is at most $2\|f\|_\infty\|g\|_\infty/M$.

*Finite tests and an actual isomorphism.*
Approximate each test in $L^2$ by a bounded function constant on a finite partition in the quotient variable and continuous in the compact fiber. Preserve the mean by centering if needed. It suffices to work with these approximants: the final transport preserves measure, so Cauchy--Schwarz and conditional expectation contraction control the replacement errors.

Refine the partition of $Y$ by the tested quotient sets and their inverse images under each $a_\lambda$, $\lambda\in P_0$, and each $a_{s^\Delta}$ with $\Delta$ a grid multiple of magnitude at most $T+2h$ on any of the finitely many meshes. Also refine it to make $v_\lambda,Q_\Delta$ have arbitrarily small diameter on each atom. Call the partition $\mathcal B$. In (4)--(6) all target operations are on finite lists: whenever two windows share a center, $|\Delta|\le L+2h$ and both rounded displacements belong to finite grids. Take representatives satisfying all these identities on a common conull set of seeds. No target cocycle is evaluated at a section.

For the Poisson source the prescribed $\mathcal B$-atom of $y(x)$ already has the exact target frequencies. In the mixture implement the ideal calculation as follows. Partition the possible $y_z$ into finitely many sets such that for every possible rounded displacement the atom of $a_{\bar\gamma}y_z$ is fixed and $Q_{\bar\gamma}(y_z)$ has diameter at most $\eta$. Replace seeds by representatives and approximate the Haar labels to within $\eta$. Each prescribed atom stays unchanged, and the change of $q(x)$ is at most $2\eta$ by bi-invariance. This controls the error for both images at every lag by uniform continuity, since the extra source multiplier is an isometry. Discretize priorities so the tie probability among $2\max_l |F_l|$ labels is arbitrarily small, breaking ties in a fixed order. Approximate the finite label law in total variation by the image of finitely many fair bits. Apply Lemma 5 to $C$, reserving disjoint bits for each phase at one time, for at most $2\max_l|F_l|$ distinct times. This supplies the labels measurably at all centers with arbitrarily small joint error for any such list of phase-exponent pairs. In particular the one-window calculation applies conditional on every $l,i,u,d$, integrating over $\Omega$. It gives (3) to arbitrary accuracy for the tentative partition tests.

In the mixture the assigned atom frequencies are now arbitrarily close in total variation to the desired ones. Reassign a proportion equal to this distance on the nonatomic source quotient to match exactly. For either source choose an isomorphism $\phi$ of the quotient onto $Y$ respecting these assignments by isomorphisms on the atoms. Keep $q$ unchanged. Reassigning mass $\delta$ costs at most $2\delta$ in exceptional probability at every lag by invariance, and contributes at most $2\|w\|_\infty\sqrt{\delta}$ to (3). These replacements otherwise preserve the partition tests. Haar invariance gives measure preservation of the lifted transport.

For the ordinary tests, (5)--(6) and the partition determine membership in the tested sets and the target multipliers to the required accuracy at the rounded times. Replacing $\Delta$ by $t$ costs uniformly little on the compact time interval by continuity in measure of the target action and multipliers. More explicitly, at any fixed $t$ there are at most two possible rounded times on each mesh, hence at most $2M$ choices in the mixture and two for the Poisson source. Choose $M$ *before* $h$. Then $h$ can make each target error probability smaller than any prescribed tolerance divided by $2M$ uniformly over $|t|\le T$. Taking the union over the possible rounded times costs at most this tolerance since $\phi$ preserves measure, even if the rounding depends on the point. This does not require a union over all real $t$.

Choose the overlap errors small, $M$ large for the mixture, $h$ small for the target continuity errors, then the speeds large and the finite label errors small. This proves (2)--(3) for a single transport and all real $t$. □

**Proposition 7.** In any given neighborhood in $\mathcal M$, one may first apply Lemma 6 to a suspension mixture and then retain any ordinary open condition true at the transported mixture while returning to $\mathcal M$.

*Proof.* The neighborhood asks for an ordinary open condition and a finite list of uniform coefficient tolerances. Choose $A$ so the target coefficients at $|t|>A$ are smaller than a quarter of their respective tolerances. Use the lemma first with the mixture, then with the resulting data as target and the Poisson source, retaining the ordinary open conditions at both steps. If $c(t)$ is an initial coefficient, the final coefficient differs from $p_1(t)p_2(t)c(t)$ by at most $2\varepsilon$. For $|t|\le A$ the product lies in $[(1-\varepsilon)^2,1]$. For $|t|>A$ the change from the original is at most

$$
2\varepsilon+(1-p_1(t)p_2(t))|c(t)|\le 2\varepsilon+|c(t)|.
$$

Both bounds suffice for small enough $\varepsilon$. The final data belong to $\mathcal M$ by conjugacy to the Poisson source. No mixing of the intermediate mixture is used. □

## 5. Spectral tests on the suspensions

Write $\Lambda_h(\mu)$ for the measure class on $\mathbb R$ obtained from a circle measure $\mu$ by representing the circle as $[0,1)$ and taking the sum of the images under $\xi\mapsto(\xi+k)/h$, $k\in\mathbb Z$, with positive summable weights. For a return operator $V$ with spectral type $\mu$, the suspension representation of height $h$ has type $\Lambda_h(\mu)$ and retains the multiplicities. Indeed over $\xi$ the basis of $L^2[0,h)$ with normalized measure consists of

$$
e^{2\pi i(\xi+k)u/h},\qquad k\in\mathbb Z.
$$

The factor $e^{2\pi i\xi}$ per roof crossing gives the indicated frequencies, each arising from just one pair $(\xi,k)$. In particular singularity is preserved, as is disjointness for two measures with the same roof.

**Proposition 8.** Generically in $\mathcal M$ the following properties hold together.

1. The joint representation of $T$ and $A_r$ is simple, and $A_{e_j-e_0}$ is weakly mixing for each $j\ne0$.

2. Each $W_g$ for $0\ne g\in H$ is simple.

3. The types of $W_g,W_{g'}$ for $g,g'\in H$ in distinct $D$-orbits are mutually singular, including the zero orbit.

4. The maximal spectral type of $U$ is singular to all its nonzero translates.

*Proof.* It suffices by Lemma 3 and Proposition 7 to meet one ordinary open test at a time before the return to the mixing space. For the weak mixing assertions we can use the final Poisson model itself.

*Joint simplicity on the base.*
Take $\tau=\delta$. Include the finite bounded vectors tested for simplicity in (3). On the mixture, write $\mathcal B_0$ for the functions independent of $\omega\in\Omega$ on the base $Y'\times D$. This space and its orthogonal complement reduce $T$ and $A_r$. By (3) the distance of each pulled-back vector to $\mathcal B_0^\perp\oplus\mathbb C1$ is arbitrarily small, so joint simplicity on this latter space suffices.

On $\mathcal B_0^\perp$ expand in characters of the phase $i\in C_n$ and of $d\in D$. For each component $l$, a phase character fixes the $A_r$-eigenvalue. For each character $\eta$ of $D$ the corresponding return is $\eta(\delta)U_C$ on $L^2_0(\Omega)$. The numbers $\eta(\delta)$ are distinct since $\delta$ is a topological generator, so Lemma 4 gives disjoint simple types within the component for a fixed phase character. After suspension these types remain simple and disjoint. Each is continuous and singular to Lebesgue measure.

Choose the heights $h_l$ independently with uniform law on $[h,2h]$. Almost surely the types across different components are also mutually singular. Indeed, for each fixed nonzero $\xi+k$ the number $(\xi+k)/h_l$ has an absolutely continuous law. Integration against any fixed continuous circle measure therefore gives zero expected mass on any fixed Lebesgue-null set. Conditioning on another height and using a null support for its singular type proves the assertion for the countably many pairs. Thus the joint representation is simple on $\mathcal B_0^\perp$, and adding one constant vector preserves simplicity.

*One nonzero twist.*
Fix $0\ne g\in H$. Use a common roof $h_l=h$. The stabilizer $D_g$ is open and is generated topologically by $\tau=m\delta$ where $m=|D\cdot g|$: the cyclic quotient has order $m$ and the powers of $\delta$ are dense. For this $\tau$, in component $(l,i)$ and on a coset $d_0+D_g$, the return multiplier of $W_g$ equals $\chi_{d_0\cdot g}(c_{li})$. Its return operator is that scalar times the tensor product of $U_C$ with the rotation of $D_g$ by its generator. This is simple, because the character eigenvalues of the rotation are distinct, the corresponding rotations of $\sigma$ are disjoint by Lemma 4, and the constant-in-$\Omega$ part contributes one copy of each corresponding eigenvalue.

Choose independent Haar $c_{li}$. The ratios of the displayed scalar multipliers across distinct components or different cosets have uniform circle law, by independence or, within a component, by torsion-freeness in Lemma 2. A Haar-random rotation of a fixed singular measure is almost surely singular to any other fixed singular measure, by integrating the mass it assigns to a Haar-null support. Thus almost surely the finitely many simple summands are mutually singular, including the eigenvalue parts. Simplicity lifts to the flow by suspension.

*Distinct orbits.*
Take a common roof and $\tau=0$. On each $(l,i)$ the return for $W_g$ consists of copies of $U_C$ multiplied by $\chi_{d\cdot g}(c_{li})$ as $d$ varies. There are only finitely many possible characters. For two distinct orbits the ratios across their two lists of scalar factors have uniform law with the same random choice of $c_{li}$, also when one of the characters is trivial. The preceding null-support argument gives singularity of the two types at return and therefore for the flow.

*All nonzero translates.*
Fix a compact range $0<1/m\le |b|\le m$ and take a common roof $h<1/m$ with $\tau=0$, $c_{li}=0$. Every return on the extension is a copy of $C$ with additional identity coordinates. Thus the whole type is $\Lambda_h(\sigma+\delta_0)$, where $\delta_0$ is the point mass at frequency zero on the circle. Under projection modulo one by $\xi\mapsto h\xi$, translation by $b$ becomes rotation by $e^{2\pi i h b}\ne1$. The projected types are mutually singular by Lemma 4 and atomlessness of $\sigma$, hence so are the types before projection. This meets the entire compact test at once. Intersect over positive integers $m$ and the other countably many tests by Baire's theorem. □

## 6. The realized multiplicities

*Proof of Theorem 1.* First take nonempty $E\subseteq\mathbb N$ and data as in Proposition 8. A joint cyclic vector and its $n$ translates under $A_r$ generate for $T$, giving multiplicity at most $n$. For the reverse bound consider the joint spectral resolution for $\mathbb Z^n$ on $L^2_0(X)$. The sets $z_j=z_0$ for $j\ne0$ have zero projection by weak mixing of $A_{e_j-e_0}$. The cyclic permutation acts freely off a null set. A measurable selector and its rotations give $n$ mutually orthogonal projections summing to the identity. They reduce $T$ and are permuted transitively by $A_r$, which commutes with $T$. Thus the restrictions of $T$ to their ranges are equivalent, so the centered multiplicity is exactly $n$.

Factor the extended flow by $H^\perp\le K$, keeping the base and taking the $K$-coordinate modulo the annihilator of $H$. This is a mixing factor since $K$-coordinates are updated additively by a function of the base. Its centered representation is

$$
U_T|_{L^2_0(X)}\ \oplus\!
 \bigoplus_{0\ne g\in H} W_g.
$$

Translation by $d\in D$ on $X$ commutes with $T$ and conjugates $W_g$ to $W_{d\cdot g}$. Distinct orbits give mutually singular types, while the nonzero twists are simple. Hence the zero orbit gives $n$ and each other orbit meeting $H$ contributes exactly its number of points in $H$, as required by Lemma 2.

The spectral type of this factor inherits singularity to every nonzero translate. It is singular to Lebesgue measure as well, since any nonzero absolutely continuous part overlaps its sufficiently small translations. Fix $t\ne0$. Removing null sets we obtain a conull Borel set disjoint from its translates by $k/t$ for every nonzero integer $k$. Indeed for each such $k$ take a full set whose translate by $k/t$ is null, and then remove all these translates from the intersection. On the resulting set $\xi\mapsto e^{2\pi i t\xi}$ is injective with measurable inverse on its image. Thus restriction to time $t$ retains the multiplicities and singularity to Lebesgue measure. As in [4, Proposition 4.3], it is only the conull set, not the flow, that depends on $t$.

Finally the translation flow of a countable independent family of stationary unit-rate Poisson processes on $\mathbb R$ is mixing and has homogeneous countably infinite Lebesgue multiplicity. For bounded centered observables of finitely many processes in bounded windows, the autocorrelation has compact support by independence, so their spectral measures are absolutely continuous by Fourier inversion. These observables are dense in the mean-zero space. Each process contains a copy of the regular representation by integrating step functions against its centered counting measure, an isometry from $L^2(\mathbb R)$ by independence and the variance of Poisson counts. These copies are orthogonal by independence. Thus the flow and each nonzero time map have infinite Lebesgue multiplicity. Use it alone for $E=\{\infty\}$ or take its product with the preceding example for $E\setminus\{\infty\}$. The new summand remains homogeneous Lebesgue of infinite multiplicity, since tensoring a regular representation with a unitary representation merely adds a multiplicity space by pointwise unitary conjugacy. Its type is singular to the original one, so it adds only $\infty$. □

### Higher-order mixing

The examples also mix to all orders. In the singular case this follows for the time-one map by Host's theorem [6]. For bounded functions and real times whose pairwise gaps tend to infinity in modulus, pass to a subsequence on which each fractional part of a time converges. By strong continuity one can replace the corresponding fractional shifts of the functions by their limits with an error tending to zero in $L^2$. The functions remain uniformly bounded, so the multiple integral changes by $o(1)$. Apply the discrete result to the integer parts, whose pairwise gaps still diverge. Every subsequence has such a further subsequence. The Poisson factor mixes to all orders by independence on separated windows and approximation; products preserve this property by approximation by finite sums of bounded simple tensors.

## AI Usage

OpenAI Dot developed the argument and drafted this note.

## References

1. A. Bashtanov. [Generic mixing transformations are rank 1](https://arxiv.org/abs/1203.6430). Mathematical Notes 93 (2013), 209–216.

2. A. I. Danilenko. [New spectral multiplicities for mixing transformations](https://doi.org/10.1017/S0143385710000672). Ergodic Theory and Dynamical Systems 32 (2012), 517–534. [Preprint, Problem (Pr2)](https://arxiv.org/pdf/0908.1640#page=1).

3. A. I. Danilenko. [A survey on spectral multiplicities of ergodic actions](https://arxiv.org/abs/1104.1961). Ergodic Theory and Dynamical Systems 33 (2013), 81–117.

4. A. I. Danilenko and M. Lemańczyk. [Spectral multiplicities for ergodic flows](https://doi.org/10.3934/dcds.2013.33.4271). Discrete and Continuous Dynamical Systems 33 (2013), 4271–4289. [Preprint, Theorem 0.1](https://arxiv.org/pdf/1008.4845#page=2).

5. A. I. Danilenko and A. V. Solomko. [Ergodic Abelian actions with homogeneous spectrum](https://arxiv.org/abs/1001.2259). Contemporary Mathematics 532 (2010), 137–148.

6. B. Host. [Mixing of all orders and pairwise independent joinings of systems with singular spectrum](https://doi.org/10.1007/BF02773866). Israel Journal of Mathematics 76 (1991), 289–298.

7. G. W. Mackey. Point realizations of transformation groups. Illinois Journal of Mathematics 6 (1962), 327–335.

8. V. V. Ryzhikov. [Mixing, rank, and minimal self-joining of actions with an invariant measure](https://doi.org/10.1070/SM1993v075n02ABEH003391). Russian Academy of Sciences. Sbornik Mathematics 75 (1993), 405–427.

9. V. V. Ryzhikov. [Weak limits of powers, simple spectrum of symmetric products, and rank-one mixing constructions](https://doi.org/10.1070/SM2007v198n05ABEH003857). Sbornik: Mathematics 198 (2007), 733–754.

10. V. V. Ryzhikov and A. E. Troitskaya. [Mixing flows with homogeneous spectrum of multiplicity two](https://arxiv.org/pdf/1404.7841#page=1). Fundamentalnaya i Prikladnaya Matematika 21:5 (2016), 191–197.

11. S. V. Tikhonov. [Mixing transformations with homogeneous spectrum](https://doi.org/10.1070/SM2011v202n08ABEH004185). Sbornik: Mathematics 202 (2011), 1231–1252.
