# Prescribing Spectral Multiplicities for a Flow and All Its Nonzero Time Maps

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026

## Abstract

For each nonempty set of positive integers with optional infinity, we construct a weakly mixing probability-preserving flow whose spectral multiplicities, and those of every nonzero time map, are exactly the given set. A compact extension of a central flow separates one homogeneous summand from a family of simple twisted representations. We work in a closure of conjugates of constant-roof suspensions. Two weak limits suffice to exclude spectral overlap with every nontrivial frequency translate.

## 1. Statement

For a probability-preserving flow $R=(R_t)_{t\in\mathbb R}$ write $U_R(t)f=f\circ R_t$ and take multiplicities on the complex space $L^2_0=L^2\ominus\mathbb C1$. Write $\mathcal M(R)$ for the values of its multiplicity function on sets of positive maximal spectral measure on $\mathbb R$, using characters $t\mapsto e^{2\pi i t\xi}$. Define $\mathcal M(R_t)$ analogously for a single time map.

**Theorem 1.** For every nonempty $E\subseteq\mathbb N\cup\{\infty\}$, with $\mathbb N=\{1,2,\ldots\}$, there is a weakly mixing flow on a standard nonatomic probability space such that

$$
\mathcal M(R)=\mathcal M(R_t)=E\qquad(t\ne0).
$$

Danilenko and Lemańczyk proved this for $E\subseteq\mathbb N$ meeting $\{1,2\}$ [2, Theorem 0.1]. Danilenko and Solomko constructed homogeneous examples for the flow [3, Theorem 2.1]. We use their auxiliary group to give the central flow one multiplicity. Following the discrete-time construction [4], we extend just this flow; the remaining multiplicities count equivalent simple twists. We give all needed discrete arguments below.

Two further issues arise here. A suspension has eigenfunctions depending on the height. To make their projections against fixed mean-zero tests small we match long towers while shrinking the roof of the approximating suspension. Moreover, restricting a flow to a time map can merge spectral fibers. To prevent this simultaneously for all nonzero times, we use the two weak limits of [2, Proposition 4.3 and Lemma 4.4]. We obtain them by approximation on two copies of the space at different speeds.

## 2. Encoding the remaining multiplicities

First let $\varnothing\ne E\subseteq\mathbb N$, set $n=\min E$ and enumerate $E\setminus\{n\}$ as $p_1,p_2,\ldots$, stopping if necessary. In particular all $p_j>1$. We give the orbit construction explicitly.

**Lemma 2.** There exist a countable discrete abelian group $G$, a subgroup $H\le G$ and a continuous action by automorphisms of a compact metrizable procyclic group $D$ on $G$ such that

$$
\{|(D\cdot h)\cap H|:0\ne h\in H\}=E\setminus\{n\}.
$$

Every orbit in $G$ is finite.

*Proof.* Following [1, Appendix], put $r_j=\prod_{k<j}p_k$. Choose a finite field $B_j$ with an element $\zeta_j$ of multiplicative order $p_j$: take a sufficiently large extension of a prime field of characteristic coprime to $p_j$, with extension degree a multiple of the order of that prime modulo $p_j$. Use additive groups and put

$$
G=\bigoplus_j B_j^{r_j},\qquad
 H=\bigoplus_j(B_j\times\{0\}^{r_j-1}).
$$

On block $j$, let $u$ shift coordinates cyclically, multiplying the entry crossing from last to first by $\zeta_j$. Take $D$ to be the closure of the powers of $u$ in the product of the finite block automorphism groups. Write $D$ additively and denote its topological generator $u$ by $\delta$. For an empty list use trivial groups.

Every element of $G$ has finite support, so its $D$-orbit is precisely its finite $u$-orbit. If the last nonzero block of $h\in H$ is $j$, then $u^a h$ belongs to $H$ precisely when $r_j$ divides $a$. Indeed $u^{r_j}$ multiplies block $j$ by $\zeta_j$ and fixes every earlier block. Thus there are exactly $p_j$ points of this orbit in $H$, and every listed value occurs. □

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

## 3. Models and conjugacies

Let $r$ generate $C_n=\mathbb Z/n\mathbb Z$, acting on $\mathbb Z^n$ by cycling the basis $e_1,\ldots,e_n$, and put

$$
P=\mathbb Z^n\rtimes C_n,\qquad
 \Gamma=\mathbb R\times P,\qquad \Gamma_0=\mathbb Z\times P.
$$

On $X=Y\times D$ for $Y$ standard nonatomic, let $L_d$ denote translation by $d$ on $D$. Consider probability-preserving $\Gamma$-actions $A$ commuting with the translations. Write $T_t=A_{(t,1_P)}$. Take a measurable $K$-valued cocycle only over this central flow, with

$$
\beta_{t+v}(x)=\beta_t(x)+\beta_v(T_t x),\qquad
 \beta_t(L_d x)=\rho_d\beta_t(x).
$$

Use continuous homomorphisms to the Polish group of probability-space automorphisms in its weak topology, and continuous maps $t\mapsto\beta_t$ into $L^0(X,K)$ with convergence in measure. The identities hold modulo null sets at each parameter. These pairs form a Polish space with uniform convergence on compacts in compatible complete metrics. Indeed the identities are closed: composition of a measurable function with an automorphism is jointly continuous by approximation with simple functions. Continuous measure-algebra actions of $\mathbb R$ admit spatial realizations by Mackey's point realization theorem [5].

On the fixed space $L^2(X)$ form the unitary representations

$$
W_g(t)f(x)=\chi_g(\beta_t(x))f(T_t x)\qquad(g\in G).
$$

Here $W_0(t)=U_T(t)$. They vary strongly continuously with the pair at each fixed time. We use two operations: conjugate $A$ by an automorphism $F$ commuting with translations and replace $\beta_t$ by $\beta_t\circ F^{-1}$; or add $\phi\circ T_t-\phi$ for an equivariant function $\phi$, meaning $\phi(L_dx)=\rho_d\phi(x)$. Both operations act by unitary conjugacy on each representation, the second via multiplication by $\chi_g(\phi)$.

A *model* starts with a $\Gamma_0$-action $B$ on $X_0=Y_0\times D$ commuting with translations and free on the standard nonatomic quotient $Y_0$. Write $Q=B_{(1,1_P)}$. For a height $h>0$ use $X_0\times[0,h)$ with normalized vertical Lebesgue measure. Put

$$
T_t(x,u)=(Q^k x,u+t-kh),\qquad k=\lfloor (u+t)/h\rfloor .
$$

The $P$-action leaves $u$ fixed and acts by $B$ on the first variable. For an equivariant $b:X_0\to K$, take $\beta_t(x,u)=b^{(k)}(x)$, the additive cocycle over $Q$ with one-step value $b$ (for positive $k$, sum over the first $k$ iterates). These maps are continuous in the specified topologies by translation in $u$ and the small measure crossing a roof in a short time. Identify the quotient by $D$ with $Y$. Let $\mathcal P$ be the closure of the models and their images under our two operations.

**Lemma 3.** Every model has dense orbit in $\mathcal P$. Any finite disjoint union of models with given positive weights belongs to $\mathcal P$, allowing the two operations separately on the summands.

*Proof.* For any $M,N\ge1$ the free discrete action on the quotient admits a tower of shape

$$
B_{M,N}=\{0,\ldots,M-1\}\times F_N,\qquad
 F_N=\{0,\ldots,N-1\}^n\times C_n
$$

covering measure arbitrarily close to one. Here a tower consists of disjoint translates of a base by the indicated elements. To prove this, write $B_j=B_{jM,jN}$ temporarily. At successive integer scales $j$ decreasing by a sufficiently large factor, let $U$ be the region covered by previous towers and $V=Y_0\setminus B_j^{-1}U$, using unions of translates. Choose a base $Z\subset V$ with disjoint $B_j$-translates and $V\subset B_j^{-1}B_j Z$. Indeed partition $V$ into countably many pieces with disjoint translates within each piece: specify distinct atoms from a refining sequence of finite separating partitions for the finitely many images of a point, using freeness. In order, take all points in each piece whose translates avoid the levels already selected in this step.

For $l\ge j$, coordinate permutation gives $|B_j^{-1}B_l|\le(1+j/l)^{n+1}|B_l|$. Thus the new tower covers at least $2^{-n-1}\mu(V)$. Applied to all previous towers the estimate gives $\mu(V)\ge1-\mu(U)-\varepsilon$ for preassigned $\varepsilon>0$ if successive scale ratios are large enough. From the empty region, after $k$ steps the uncovered measure is at most $(1-2^{-n-1})^k+\varepsilon$. Subdivide each tower into right translates of $B_{M,N}$ and combine the bases. The usual grid of multiples of $M,N$ works since in each $C_n$-slice the last $n$ grid indices are merely permuted.

For a model of height $h$, use $M=\lceil L/h\rceil$. Suspending the discrete quotient tower gives a tower

$$
[0,L)\times F_N
$$

after discarding the part above $L$, losing at most $h/L$ of the tower. Coordinates are a point in the nonatomic base, a height $s\in[0,L)$ and an index $p\in F_N$, with product measure after normalization. Lift the base by including $D$ and transport it by the action to each level, using the discrete map $B_{(k,p)}$ at height $u$ for $s=kh+u$. This parametrization intertwines $D$-translations and the action within the tower.

Any two models, or one model and a finite union, admit such towers of the same shape and mass arbitrarily close to one for large $L,N$, by trimming bases. Match the quotient bases by an isomorphism, keep the lifted $D$-coordinate, $s$ and $p$ unchanged and match the remainders equivariantly. This conjugation matches the actions uniformly over a prescribed compact set except on a small fraction of levels: bounded shifts of $s$ and a finite list of left translates of $F_N$ have vanishing relative boundary.

On each matched vertical line let $\phi$ at height $s$ be the difference of the target and source cocycle increments from height zero to $s$. Use zero outside the tower. This is measurable and equivariant by the explicit suspension sums starting on the discrete base. Whenever $s,s+t\in[0,L)$, subtracting the values of $\phi$ gives the difference of the increments for time $t$. Thus a coboundary matches the cocycles up to the same small error in measure. This uses no evaluation of a general measurable cocycle on a null slice: only the two explicit suspension formulas enter. This proves approximation of every model and every finite mixture. Applying fixed conjugations and coboundaries, which act continuously and invertibly, proves the lemma. □

### Spectral criteria

We record the elementary $G_\delta$ tests used below. A unitary representation $V$ of a second countable abelian group has simple spectrum if and only if each finite list from a countable dense set of vectors is approximable to any prescribed accuracy by finite linear combinations of translates under $V$ applied to a single vector. These are countably many open conditions, taking rational tolerances. For necessity take a cyclic vector. For sufficiency, if the multiplicity were at least two on a set of positive spectral measure, choose two measurable orthonormal sections there, zero off it, normalized by the square root of the measure of the set. The sum of their squared errors from any common cyclic subspace is at least one, since that subspace is fiberwise at most a line. This contradicts the approximation test by density.

Weak mixing of a transformation is $G_\delta$ by the same method: on $L^2_0$ the Cesàro averages of squared absolute matrix coefficients must tend to zero on a countable dense set. These averages have limits by the mean ergodic theorem on the tensor product with the conjugate operator, and their vanishing is equivalent to the absence of eigenvectors. For any countable list of unitaries $V_i$ and fixed scalars $a_i$ of modulus at most one, the condition

$$
V_i^{k_j}\longrightarrow a_i I\quad\text{weakly for all }i
 \quad\text{along some common }k_j\to\infty
$$

is likewise $G_\delta$: require arbitrarily large exponents passing any finite initial list of matrix coefficient tests to any rational tolerance. The same test works for flows, including a prescribed weak limit depending weakly continuously on the pair. These facts apply to strongly continuous families of unitaries.

Two operators with distinct scalar limits along the same sequence have mutually singular maximal spectral types. Indeed an intertwiner would intertwine the limits and so vanish, whereas overlap would give a nonzero intertwiner by the spectral theorem. A scalar weak limit of modulus less than one excludes eigenvalues.

## 4. Eliminating the height eigenfunctions

**Lemma 4.** Generically in $\mathcal P$, the maps $T_1$ and $A_{(0,e_j-e_1)}$, $2\le j\le n$, are weakly mixing.

*Proof.* It suffices to make a finite list of Cesàro averages as small as desired for bounded mean-zero tests, inside any neighborhood of a target model. This suffices also at an image of a model, since conjugacy just changes the tests and the coboundary leaves the action fixed.

Use a source model of height $1/m$, with discrete action the Bernoulli shift of $\Gamma_0$ on $(D\times[0,1])^{\Gamma_0}$ and simultaneous translation on all $D$-coordinates. Taking the identity coordinate in $D$ as fiber variable and subtracting it from the others gives the required product decomposition. The quotient is free by the continuous independent labels. Every infinite-order element acts mixingly by independence on finite coordinate sets and approximation. Thus the maps in question on this source model act by mixing transformations of the discrete base, leaving the height $u$ unchanged: $T_1$ uses $Q^m$. The matrix coefficient for two functions under iterates of any of these maps tends to the inner product of their projections onto functions of $u$ alone, first by tensor products and then by density.

In the approximation of Lemma 3 fix a target tower of integer length $L$ and mass $a>1-\varepsilon$, with $a<1$. Choose $N,L$ large enough for the neighborhood and match to this very tower for every $m$, trimming only the source as needed. For a target test $f$, write $v(s)$ for its average at height $s$ over the lifted target base and all $p\in F_N$. After transport to the source model the contribution of the matched tower to its conditional expectation at height $u\in[0,1/m)$ is

$$
a\,\frac{1}{Lm}\sum_{k=0}^{Lm-1}v(u+k/m).
$$

Indeed the source tower uses exactly $Lm$ return levels with no vertical trimming. The remainder contributes at most $\varepsilon\|f\|_\infty$ uniformly. The displayed average without $a$ tends in normalized $L^2[0,1/m)$ to $L^{-1}\int_0^L v(s)\,ds$: this is uniform for continuous functions, and averaging is contractive between the normalized $L^2$ spaces. After multiplication by $a$ the limiting constant has modulus at most $\varepsilon\|f\|_\infty$, by the zero mean of $f$. Choosing $\varepsilon$ small and then $m$ large makes all projections small. The coboundary adjustment in the tower match does not affect the tested maps. The matrix coefficient limits above now give the required open tests. □

## 5. The rotation model

Choose $h=1$, $Y_0=\mathbb T\times C_n$, with $\mathbb T=\mathbb R/\mathbb Z$, and write $X_0$ in the order $(x,d,i)$. The central return $Q$ acts on each component by

$$
Q_0(x,d)=(x+\alpha,d+\delta)
$$

for an irrational $\alpha$. Let $r$ cycle the components, $e_1$ translate the circle on component $i$ by $\theta_i$, and $e_j$ act by the cyclic conjugates. Choose $1,\alpha,\theta_1,\ldots,\theta_n$ rationally independent, indexing $\theta$ cyclically. On the quotient a nonzero cyclic index changes the component, and otherwise a nonidentity element shifts the circle by a nonzero integer combination of $\alpha$ and the $\theta_i$ modulo one. Thus the quotient is free. The rotation $Q_0$ has distinct eigenvalues $e^{2\pi i k\alpha}\eta(\delta)$ on its Fourier characters since all characters $\eta$ of $D$ factor through cyclic finite quotients and $\delta$ is a topological generator. In particular it is ergodic.

**Lemma 5.** Generically $T$ has homogeneous multiplicity $n$ on $L^2_0(X)$.

*Proof.* For the rotation model the action of $\mathbb R\times C_n$ has simple spectrum. Each Fourier character for $Q_0$ with eigenvalue $e^{2\pi i\xi}$, $0\le\xi<1$, paired with a character of $C_n$, gives the frequencies $\xi+\mathbb Z$ in the suspension by multiplication by $e^{2\pi i(\xi+k)u}$, $k\in\mathbb Z$. The joint eigenvalues are distinct and these functions form a basis. Simplicity of the joint action is therefore generic by Lemma 3 and the open tests. A joint cyclic vector and its $n$ cyclic translates give multiplicity at most $n$ for $T$.

On $L^2_0(X)$ take the joint spectral resolution for $\mathbb Z^n$. By Lemma 4, the sets $z_j=z_1$, $2\le j\le n$, have zero projection. Off a null set the cyclic permutation is free. A measurable selector, for example the lexicographic minimum, and its rotations give $n$ mutually orthogonal projections summing to the identity. Their ranges reduce $T$ and are unitarily equivalent for $T$ via the action of $r$. This proves the reverse divisibility bound as in [3]. □

## 6. The twisted return operators

On the fixed rotation model, consider the discrete operators

$$
V_g f(x)=\chi_g(b(x))f(Qx)\quad(x\in X_0)
$$

and their component restrictions $V_{g,i}$ with normalized measures. The equivariant $b(x,d,i)=\rho_d b_i(x)$ are parametrized by $L^0(Y_0,K)$. Discrete equivariant coboundaries $\phi\circ Q-\phi$ are dense there: on a tall circle rotation tower, start $\phi$ at zero on the lifted base and set $\phi(Qx)=\phi(x)+b(x)$ on successive levels. Use zero off the tower. This works except on the top level and remainder, which can be arbitrarily small by the discrete tower argument of Lemma 3 in one coordinate.

Choose the irrational $\alpha$ so that there are reduced fractions $a_j/q_j$ with

$$
q_j\to\infty,\qquad q_j\ge m_j,\qquad
 \gcd(q_j,m_j)=1,\qquad |\alpha-a_j/q_j|<q_j^{-10}.
$$

For example, for each $j$ the intervals of the indicated radii around reduced fractions with prime denominator larger than $m_j+j$ form a dense open union. Intersect these unions and exclude the rationals.

**Lemma 6.** For a generic cocycle all $V_{g,i}$ have simple spectrum.

*Proof.* Fix $g,i$, a finite list of bounded test functions on this component and a tolerance in the simplicity test. For large $j$ put $q=q_j$, $m=m_j$, and partition $\mathbb T\times D$ into $qm$ cells by the $q$ equal half-open circle intervals and the fibers of $\pi_j$. Conditional expectations onto these partitions approximate the tests in $L^2$: continuous functions are dense, and the cell diameters tend to zero in a compatible product metric. Approximate any given $b_i$ in measure by a function constant on each of the $q$ intervals, leaving the other components unchanged. This is possible for all large $q$ by approximation by finite-valued functions constant on intervals. The resulting multiplier

$$
w(x,d)=\chi_g(\rho_d b_i(x))
$$

is constant on cells, because $d\cdot g$ depends only on $\pi_j(d)$ once the blocks supporting $g$ are included.

Let $V$ have this multiplier but replace $\alpha$ by $a_j/q$ in $Q_0$, and write $W$ for the operator with the actual rotation and this same multiplier. The rational translation permutes the cells in a single cycle, since the two coordinate cycles have coprime lengths $q,m$. For one fixed cell $B$, the vectors $V^k1_B$, $0\le k<qm$, are the distinct cell indicators times unimodular scalars. A conditional expectation of any test $f$ is therefore a linear combination of them with coefficients bounded by $\|f\|_\infty$.

For $0\le k<qm$, the values $W^k1_B$ and $V^k1_B$ agree unless at some step $0\le h\le k$ the two circle positions occupy different intervals. The measure of this exception is at most

$$
2q\sum_{h=0}^{k}h|\alpha-a_j/q|
 \le 2q(qm)^2q^{-10}\le 2q^{-5}.
$$

The pointwise difference is at most two. Hence replacing $V^k1_B$ by $W^k1_B$ in the linear combination costs at most $2\sqrt{2}\|f\|_\infty qm q^{-5/2}$ in $L^2$, tending to zero. This proves density of each open approximation test with bounded functions from a countable dense set. Intersect over the tests, $g$ and $i$. □

**Lemma 7.** For a generic cocycle and each tuple $(c_i)_{i\in C_n}\in C^n$, there is a common sequence of exponents tending to infinity along which

$$
V_{g,i}^{k_j}\longrightarrow \lambda_g(c_i)I\quad\text{weakly for all }g,i.
$$

The sequence may depend on the tuple.

*Proof.* Fix a tuple. Take integers $q\to\infty$ with $(q\alpha,q\delta)\to(0,0)$ in $\mathbb T\times D$, possible by recurrence of translations on compact groups. Then $U_{Q_0}^q\to I$ strongly by continuity of translations.

For the circle rotation by $\alpha$, choose a tower of height $q^2$ covering more than $1-1/q$ of the circle, by the discrete tower argument. Number its levels $0,\ldots,q^2-1$. Define an equivariant cocycle $b_q$ on the product as follows. On level $h$ divisible by $q$ put

$$
b_q(x,d,i)=\rho_{d-h\delta}c_i;
$$

put zero elsewhere. Its support has measure at most $1/q$, so $b_q\to0$ in measure.

For a point starting at level $0\le h\le q^2-q$, the $q$ consecutive levels contain just one marked level $h+a$. At that level the fiber coordinate is $d+a\delta$. Hence

$$
\sum_{v=0}^{q-1}b_q(Q^v(x,d,i))
   =\rho_{d+a\delta-(h+a)\delta}c_i
   =\rho_{d-h\delta}c_i.
$$

Thus the formula applies outside a set of measure at most $2/q$. Denote the character $\chi_g$ of the sum on the left by $P_{q,g,i}(x,d)$. Its mean tends to $\lambda_g(c_i)$ by Haar integration in $d$ on each valid level. Also

$$
\|P_{q,g,i}\circ Q_0-P_{q,g,i}\|_2\longrightarrow0,
$$

because the formula is unchanged under one more step except on the remainder and the top $q$ levels. Every weak $L^2$ limit point is therefore constant by ergodicity of $Q_0$, and its mean determines that constant. As $|P_{q,g,i}|=1$, density of $L^2$ in $L^1$ yields convergence against all $L^1$ tests. Combining with strong convergence of $U_{Q_0}^q$ gives

$$
V_{g,i}(b_q)^q=M_{P_{q,g,i}}U_{Q_0}^q
       \longrightarrow \lambda_g(c_i)I\quad\text{weakly}.
$$

Here the cocycle has varied with $q$. To pass to a single cocycle, take any open test for the required weak limits: finitely many matrix coefficients and indices, a positive tolerance, and a lower bound on the exponent. The test is met by $b_q$ for all sufficiently large $q$. It is also met eventually by $b_q+\phi\circ Q-\phi$ for any fixed equivariant $\phi$, since the conjugating multiplication operators preserve the components and do not depend on $q$. These cocycles approach the coboundary in measure. Equivariant coboundaries are dense by the tower argument above, so each open test is dense. The countable intersection over tests and tuples proves the lemma. □

**Proposition 8.** Generically in $\mathcal P$, the representations $W_h$ for $0\ne h\in H$ have simple spectrum. For each $c\in C$ there are integers $k_j\to\infty$ with $W_g(k_j)\to\lambda_g(c)I$ weakly for all $g\in G$.

*Proof.* In the rotation model take $b$ satisfying both preceding lemmas. For any two distinct components use a tuple giving $\lambda_h(c_i)=1$ on one and $|\lambda_h(c_{i'})|<1$ on the other. Thus for each $0\ne h\in H$ the $V_{h,i}$ have pairwise mutually singular spectral types. Hence $V_h$ has simple spectrum.

Its induced flow $W_h$ is also simple. In a simple spectral representation over $\xi\in[0,1)$ where $V_h$ is multiplication by $e^{2\pi i\xi}$, the fiber at $\xi$ in the suspension is $L^2[0,1)$ with basis $e^{2\pi i(\xi+k)u}$, $k\in\mathbb Z$. The suspension formula gives flow frequencies $\xi+k$, each arising just once. For constant tuples $c_i=c$ the simultaneous weak limits hold on the whole suspension since $W_g(k)=V_g^k\otimes I$ at integer times. We have thus exhibited both properties for a model. They are invariant $G_\delta$ conditions on the full fixed spaces, so Lemma 3 applies. □

## 7. All nonzero times

On the extension $X\times Z$ where $Z=K/H^\perp$ and $H^\perp$ annihilates $H$, let

$$
R_t(x,z)=(T_t x,z+\beta_t(x)+H^\perp),\qquad U(t)=U_R(t).
$$

This is a continuous probability-algebra action. Its Koopman operators vary strongly continuously with the pair, by Fourier expansion in $Z$:

$$
U|_{L^2_0}\simeq U_T|_{L^2_0(X)}\oplus\bigoplus_{0\ne h\in H} W_h.
$$

**Lemma 9.** For any fixed $a\in\mathbb R$, generically there are $s_j\to\infty$ with

$$
U(s_j)\ \longrightarrow\ \tfrac12(I+U(a))\qquad\text{weakly}.
$$

*Proof.* Take two rotation models of heights $h_0,h_1$ with respective irrational rotation parameters $\alpha_0,\alpha_1$ and zero cocycles. Choose $1/h_0,\alpha_0/h_0,1/h_1,\alpha_1/h_1$ rationally independent. Use the group element $\delta$ and finite quotients from Section 2 in both models. There are arbitrarily large common times $s_j$ such that with $v_{0,j}=s_j$, $v_{1,j}=s_j-a$,

$$
\operatorname{dist}(v_{l,j}/h_l,m_j\mathbb Z)<1/j,\qquad
 \operatorname{dist}(\alpha_l v_{l,j}/h_l,\mathbb Z)<1/j
 \qquad(l=0,1).
$$

Indeed for each $j$ the four speeds after division of the first and third by $m_j$ are rationally independent, so the real line with those speeds visits every prescribed neighborhood in the four-torus at arbitrarily large times. In model $l$ the nearest integer to $v_{l,j}/h_l$ is eventually a multiple of $m_j$, and its product with $\alpha_l$ approaches zero modulo one. Thus $U_l(v_{l,j})\to I$ strongly, by rigidity of the corresponding return powers and continuity for the vanishing time remainder. Equivalently $U_0(s_j)\to I$ and $U_1(s_j)\to U_1(a)$ strongly. These limits persist after the operations in Section 3, which conjugate the extended flow by a fixed isomorphism.

Fix a neighborhood of a target pair and an open test for the asserted weak limit. By Lemma 3 transform the two models separately to approximate the target as closely as desired. Take their equal disjoint union, identifying $Y$ with two copies of itself by splitting each atom of a prescribed finite partition of $Y$ into halves and mapping each half onto the corresponding atom in its copy. Leave $D$ and $Z$ untouched.

Here are details ensuring that this union stays in the neighborhood. A finite list of tests on $X$ or $X\times Z$ is approximable by functions depending on $Y$ only through a finite partition. For action convergence include the images of the tests under the target over the compact parameter sets defining the neighborhood, using finite nets by continuity. For cocycles likewise approximate the compact family of target functions into $K$ in measure by ones measurable in that partition and $D$. Under the identification, every such approximant is copied identically on both summands. Thus the diagonal copy of the target is as close to the target as desired on these tests. Replacing its two copies by the two approximating models adds arbitrarily small errors: squared norms on the union are averages of squared norms and measures of exceptional sets are averages of the component measures.

For the weak-limit tests, using the same partition to approximate their vectors, the limiting matrix coefficients on the union are therefore as close as desired to the average of those of $I$ and the target $U(a)$. By the same estimates the latter average is close to the coefficients of $(I+U(a))/2$ for the union itself. Hence all sufficiently large $s_j$ pass the finite test inside the given neighborhood. The union belongs to $\mathcal P$ by Lemma 3. Intersecting these dense open conditions proves the assertion. □

*Proof of Theorem 1.* For nonempty $E\subseteq\mathbb N$ choose a pair with the generic properties proved above, including Lemma 9 for $a=1,\sqrt{2}$. Twists indexed by the same $D$-orbit are unitarily equivalent by pullback via $L_d$ on $X$, even if $H$ is not $D$-invariant. Distinct orbits, including the zero orbit, have mutually singular types by Proposition 8 and the distinguishing functions $\lambda_g$. All nontrivial twists used in the extension have no eigenvectors, by choosing a limit of modulus less than one. Together with Lemmas 4 and 5, this makes $R$ weakly mixing. The base contributes $n$ and each orbit meeting $H\setminus\{0\}$ contributes exactly the number of its points in $H$. Thus $\mathcal M(R)=E$ by Lemma 2.

Let $\sigma$ be a probability measure of maximal spectral type on $L^2_0$. We claim it is singular to all its nonzero translates. We give the argument of [2, Proposition 4.3] in our normalization; the underlying translation criterion is attributed there to Lemańczyk and Parreau. Given $b\ne0$, choose $a=1$ or $a=\sqrt{2}$ so that $ab\notin\mathbb Z$. For the sequence in Lemma 9, pass to a subsequence with $e^{2\pi i s_j b}\to\lambda$. On $L^\infty(\sigma)$ the functions $e^{2\pi i s_j\xi}$ converge weak-star to $F(\xi)=(1+e^{2\pi i a\xi})/2$, since matrix coefficients test all $L^1(\sigma)$ functions. If a nonzero measure $\nu$ satisfies $\nu\ll\sigma$ and $(\xi\mapsto\xi+b)_*\nu\ll\sigma$, we get

$$
F(\xi+b)=\lambda F(\xi)\quad\text{for }\nu\text{-almost every }\xi .
$$

But this requires $(1-\lambda)+(e^{2\pi i ab}-\lambda)e^{2\pi i a\xi}=0$, with at least one coefficient nonzero. The solution set is at most countable, impossible since $\sigma$ has no atoms. This proves the claim.

For each $t\ne0$ remove null sets so that the remaining conull Borel set is disjoint from its translations by $k/t$, $0\ne k\in\mathbb Z$. This is possible by countably many applications of the claim. On it $\xi\mapsto e^{2\pi i t\xi}$ is injective with measurable inverse on the image. The spectral representation therefore retains its multiplicities under restriction to time $t$. The argument works for every $t$ for this one flow. Also $c=0$ in Proposition 8 gives a common weak limit $I$, hence strong rigidity and singular maximal spectral type by the Riemann–Lebesgue lemma. Every time map likewise has singular type, since the projection to the circle carries Lebesgue-null sets to null sets.

Finally a weakly mixing flow with homogeneous countably infinite Lebesgue multiplicity is obtained by translating a countable independent family of stationary unit-rate Poisson processes on $\mathbb R$. For bounded centered observables of finitely many processes in bounded windows, the autocorrelation has compact support by independence; hence their spectral measures are absolutely continuous by Fourier inversion. These observables are dense in the mean-zero space. Each process contains a copy of the regular representation by integrating step functions against its centered counting measure, an isometry from $L^2(\mathbb R)$ by the variance and independence of Poisson increments. These copies are orthogonal by independence. Thus the flow, and also each nonzero time map by the projection of Lebesgue type, have homogeneous infinite multiplicity. Take this flow alone for $E=\{\infty\}$ or its product with the preceding example for $E\setminus\{\infty\}$. The added spectral part remains homogeneous Lebesgue of infinite multiplicity: tensoring a regular representation with a unitary representation merely adds a multiplicity space, by pointwise conjugacy with the latter representation at the running variable. This part is singular to the previous type, so it adds only the value $\infty$. □

## AI Usage

OpenAI Dot developed the argument and drafted this note.

## References

1. A. I. Danilenko. [A survey on spectral multiplicities of ergodic actions](https://arxiv.org/abs/1104.1961). Ergodic Theory and Dynamical Systems 33 (2013), 81–117.

2. A. I. Danilenko and M. Lemańczyk. [Spectral multiplicities for ergodic flows](https://doi.org/10.3934/dcds.2013.33.4271). Discrete and Continuous Dynamical Systems 33 (2013), 4271–4289. [Preprint, Theorem 0.1](https://arxiv.org/pdf/1008.4845#page=2).

3. A. I. Danilenko and A. V. Solomko. [Ergodic Abelian actions with homogeneous spectrum](https://arxiv.org/abs/1001.2259). Contemporary Mathematics 532 (2010), 137–148.

4. A. Kravatskiy. [Spectral Multiplicities of Weakly Mixing Transformations](https://github.com/alexlegeartis/OpenSmallProblems/tree/ad47e8bcab8a3dd5bab1aba7400774a898e9a90f/results/analysis/spectral-multiplicity-realization). OpenSmallProblems, 2026.

5. G. W. Mackey. Point realizations of transformation groups. Illinois Journal of Mathematics 6 (1962), 327–335.
