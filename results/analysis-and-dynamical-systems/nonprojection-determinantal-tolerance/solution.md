# Insertion and Deletion Tolerance for Nonprojection Determinantal Processes

Alexey Kravatskiy · [OpenSmallProblems](https://opensmallproblems.github.io/) · 15 December 2026

[PDF](note.pdf) · [LaTeX](note.tex)

**Abstract.** Let a stationary determinantal process on the integer lattice have a Fourier multiplier $0\le f\le1$. If $f$ takes values strictly between zero and one on a set of positive measure, then, given all other sites, both states of every site have positive conditional probability almost surely. There is no lower bound assumption on $f$ or $1-f$; both may vanish on sets of positive measure. The proof combines a dimension argument for modulated subspaces with a matrix of measures associated with deleting one particle. The latter step distinguishes the absolutely continuous and singular parts of the deleted laws. The interval projection counterexample of Ghosh shows why a nonprojection hypothesis matters.

## 1. Statement

Let $E=\mathbb Z^d$ for $d\ge1$, with basis vectors $e_i$ in $\ell^2(E)$. Fourier transformation takes $e_j$ to $\xi\mapsto e^{2\pi i j\cdot\xi}$ on the torus with normalized Haar measure. Write $K$ for the operator with measurable multiplier $f$, $0\le f\le1$, and $\mu$ for the determinantal law of $X\subset E$:

$$
 \mu(F\subset X)=\det K_F,\qquad K_F=(K_{ij})_{i,j\in F},\quad F\subset E\text{ finite}.
$$

We take inner products linear in the second variable. Write $Y+j=Y\cup\{j\}$ and $Y-j=Y\setminus\{j\}$, reserving $\tau_a$ for spatial translations. Let $p_i$ be a version of the conditional occupation probability given the configuration away from $i$.

**Theorem 1.** If $|\{0<f<1\}|>0$, then $\mu$-almost surely $0<p_i(X)<1$ simultaneously for every $i\in E$.

Lyons and Steif asked for this conclusion whenever $f$ is neither identically zero nor identically one ([LS, Conjecture 9.9](https://rdlyons.pages.iu.edu/pdf/dyn.pdf#page=54)). They characterized the stronger, uniform two-sided bound by integrability of $1/[f(1-f)]$ ([LS, Theorem 5.16](https://rdlyons.pages.iu.edu/pdf/dyn.pdf#page=54)). Ghosh disproved the unrestricted conjecture using an interval projection ([Gho, Theorem 1.5](https://arxiv.org/pdf/1211.2435#page=6)); we recall the example at the end. This settles the nonprojection case of Lyons and Steif's question. It makes no classification within the projections. Ghosh and Krishnapur ([GK, Theorem 2.2 and Remark 2.1](https://arxiv.org/pdf/1510.08814#page=8)) showed that for a general nonprojection determinantal process some bounded set fails number rigidity. The point here is stronger in the stationary lattice setting: almost every exterior permits both states, at every site.

We prove insertion tolerance. Inclusion-exclusion gives the complementary process kernel $I-K$, so the same proof gives deletion tolerance. No tolerance assumption is used. Under the theorem's hypothesis every finite compression of both $K$ and $I-K$ is strictly positive, since a nonzero trigonometric polynomial is nonzero almost everywhere. In particular all finite patterns have positive probability, for example by the finite-dimensional construction in Section 4.

## 2. Dimension and spectral closure

Write $P_A$ for the physical coordinate projection onto $\ell^2(A)$, and $\Pi_U$ for the projection with spectral multiplier $\mathbf 1_U$. Put

$$
 Z=\{f=0\},\quad S=\{f>0\},\quad
 G_X=\overline{\operatorname{span}}\{\Pi_S e_j:j\in X\},\quad
 D(X)=\{i:\Pi_S e_i\in G_X\}\setminus X.
$$

Thus $D(X)$ consists of vacant sites whose vectors are in the closed span of the occupied ones.

Here are the dimension facts we use. For measurable translation-covariant closed subspaces $V_X\subset\ell^2(E)^m$, take

$$
 \dim_* V=\mathbb E\sum_{\alpha=1}^m
        \langle e_{0,\alpha},P_{V_X}e_{0,\alpha}\rangle,\qquad
 \operatorname{dens}(A)=\Pr(0\in A)=\dim_*\ell^2(A).
$$

Auxiliary stationary marks are allowed. Measurability means measurability of the matrix entries of the orthogonal projections. Closed spans of countably many measurable vectors are measurable by Gram–Schmidt. Complements, intersections, kernels and closed ranges below are measurable by this observation or strong limits of bounded continuous functions of positive operators. The dimension is zero only if the space is almost surely zero: all diagonal entries of its projection then vanish by stationarity and countability.

For a bounded covariant operator between such spaces, the dimension of the domain is the dimension of its kernel plus that of its closed image (closure of the range). Indeed, extend by zero and take the polar partial isometry $V$, obtainable as a strong limit using $(T^*T+\epsilon I)^{-1/2}$. The expected diagonal traces of $V^*V$ and $VV^*$ at the origin agree by summing squared matrix entries and translating the two indices. In particular a bounded injection suffices to compare dimensions; no bounded inverse is needed. The same translation identity for nonnegative covariant arrays will be called mass transport.

**Lemma 2.** Almost surely $\ell^2(X)\cap\Pi_Z\ell^2(E)=0$.

*Proof.* This follows from ([Lyons, Theorems 7.11 and 8.1](https://arxiv.org/pdf/math/0204325#page=28)): the commuting positive contractions $\Pi_Z\le I-K$ permit a coupling in which the projection sample on $\Pi_Z\ell^2(E)$ lies inside $X^c$, and the projected basis vectors at that sample almost surely span the spectral subspace densely. A vector there supported in $X$ is therefore zero. Here is a direct argument not requiring that coupling. For a finite cube $F$ the probability of any exact pattern $A\subset F$ is at most $\det K_A$. Hence

$$
 \mathbb E[-\log\det K_{X\cap F}]\le H(X\cap F)\le |F|\log 2.
$$

Let $T_X=P_X K P_X+I-P_X$. The determinant of its compression to $F$ is the one in this inequality. For $0<\epsilon<1$, apply the bound to the smaller sum of $-\log(\lambda+\epsilon)$ over compression eigenvalues. The expected normalized sum converges on growing cubes to
$\mathbb E\langle e_0,-\log(T_X+\epsilon I)e_0\rangle$.
Indeed, after translating an interior site to zero, compressions extended by zero converge strongly to $T_X$ as their distance from zero to the boundary tends to infinity. This holds along every such sequence of translated cubes. Continuous functional calculus and bounded convergence give convergence of the expected entry uniformly as that distance grows; the boundary fraction tends to zero. Letting $\epsilon$ decrease to zero (adding $\log 2$ for nonnegativity), the bound excludes any expected spectral mass at zero. Thus $\ker T_X=0$ almost surely, as claimed. ∎

**Lemma 3.** Almost surely, every vacant $j$ with $p_j(X)=0$ lies in $D(X)$. Moreover

$$
 W_X=\ell^2(X\cup D(X))\cap\Pi_Z\ell^2(E)
$$

has dimension $\operatorname{dens}(D)$ and restriction to $D$ is injective with dense image.

*Proof.* For $L=K^{1/2}$ or $\Pi_S$ let $D_L$ be the corresponding vacant set defined by the closed span of $Le_j$, $j\in X$. Then $D_{\Pi_S}\subset D_{K^{1/2}}$ by applying $K^{1/2}$. Let $A=D_{K^{1/2}}$. The closed images under $K^{1/2}$ of $\ell^2(X\cup A)$ and $\ell^2(X)$ agree. By Lemma 2 and dimension additivity, the kernel on the larger space has dimension $\operatorname{dens}(A)$. Its restriction to $A$ is injective by that lemma and therefore has dense image in $\ell^2(A)$ almost surely: the closed image has dimension $\operatorname{dens}(A)$, so its orthogonal complement in $\ell^2(A)$ has dimension zero. The same conclusion holds with $D$ once we identify the two sets. For $i\in A$ approximate $e_i$ on $A$ by these restricted kernel vectors. Applying $\Pi_S$ shows $\Pi_S e_i\in G_X$, since their remaining parts are supported on $X$. Thus $A=D$ almost surely, with the asserted properties of $W_X$.

Conditioned on occupations on a finite $J$, the chance of occupation at $j\notin J$ is the squared distance of $K^{1/2}e_j$ to the span of $K^{1/2}e_k$, $k\in J$, by the Schur complement. Additional vacancies can only increase this chance: each vacancy update adds a positive rank-one matrix to the kernel on unobserved sites. These updates follow by conditioning determinant inclusion probabilities, as detailed below. Exhaust the sites other than $j$ by finite sets and use martingale convergence. A zero conditional probability therefore forces membership in $D_{K^{1/2}}$ for a vacant $j$. All assertions hold simultaneously by countability. ∎

## 3. A single addition cannot close another site

**Lemma 4.** There is a Borel set $\mathcal T$ of full $\mu$-measure such that for $X\in\mathcal T$, for every $i$ and every $j\ne i$,

$$
 \mathbf 1_{\{i\in D(X+j)\}}=\mathbf 1_{\{i\in D(X)\}} .
$$

The target $X+j$ need not belong to $\mathcal T$.

*Proof.* Put $Q_Y=\Pi_S-P_{G_Y}$, an orthogonal projection, and $q_i(Y)=Q_Ye_i$. Group the indices with $q_i(Y)\ne0$ according to whether their vectors span the same line. Almost surely all classes are finite. Indeed in each class $C$,
$\sum_{i\in C}\|q_i(Y)\|^2\le1$ by Bessel's inequality for a unit vector on the line. If $C$ is infinite, let each member send unit mass to the members in proportion to these positive squared norms. This gives infinite incoming mass at each such member and outgoing mass at most one, impossible by mass transport.

For $j\in X$ with $p_j(X)<1$, the law of $Y=X-j$ on this event is absolutely continuous with respect to $\mu$. More precisely, for every nonnegative measurable $h$,

$$
 \mathbb E[\mathbf 1_{\{j\in X,\ p_j<1\}}h(X-j)]
 =\mathbb E[\mathbf 1_{\{j\notin Y\}}r_j(Y)h(Y)],\qquad
 r_j=\frac{p_j}{1-p_j}\quad (p_j<1)
$$

where $Y$ on the right has law $\mu$ and we set $r_j=0$ when $p_j=1$. This follows by conditioning off $j$. The reverse change under adding $j$ on $\{j\notin Y,\ p_j>0\}$ is also absolutely continuous, and the resulting site is removable ($p_j<1$) almost surely. We use translation-covariant versions of $p_j$ obtained as limits on centered cubes excluding $j$. Where the limit fails to exist we use the constant $1/2$, so $p_j(Y)=p_j(Y+j)=p_j(Y-j)$ on every configuration.

For a removable $j\in X$ with $q_j(X-j)\ne0$, put

$$
 w_j=\frac{q_j(X-j)}{\|q_j(X-j)\|^2}.
$$

Then $w_j\in\Pi_S\ell^2(E)$, and $w_j|_X=e_j|_X$. For $i\in D(X)$ the vector $q_i(X-j)$ is a multiple of $q_j(X-j)$, since adjoining one vector changes a closed span by at most its orthogonal residual. Thus there are only finitely many $i\in D(X)$ with $w_j(i)\ne0$, by the change of law and the finite-class assertion. Set $w_j=0$ for all other $j$.

We claim all these entries on $D(X)$ vanish almost surely. Otherwise some fixed displacement $a\ne0$ gives positive probability of $i\in D(X)$ and $w_{i+a}(i)\ne0$ at $i=0$. Mark all sites by independent fair bits. Keep $i$ satisfying these conditions if it is marked and no other member of $D(X)$ with nonzero entry in $w_{i+a}$ is marked. The retained set $D_0$ has positive density by finiteness. For every $i\in D_0$ and $j=i+a$, the restriction of $w_j$ to $D_0$ has exactly one nonzero entry, at $i$.

Write $M_t e_k=e^{2\pi i t\cdot k}e_k$ and choose $t$ with $e^{2\pi i t\cdot a}\ne1$. The subspace $M_t W_X$ is covariant, since the phase introduced by a translation is scalar, and its dimension equals that of $W_X$. In $M_t W_X\oplus W_X$ impose on $(u,v)$ the conditions

$$
 u|_{D\setminus D_0}=v|_{D\setminus D_0}=0,\qquad u|_{D_0}=v|_{D_0}.
$$

These are kernels of bounded covariant restrictions and differences. By Lemma 3, the dimension left is at least
$2\operatorname{dens}(D)-2\operatorname{dens}(D\setminus D_0)-\operatorname{dens}(D_0)=\operatorname{dens}(D_0)$.
On this subspace the map $(u,v)\mapsto u-v$ is injective. Indeed, orthogonality of $v$ and $M_t^{-1}u$ to $w_j$ gives for $i\in D_0$, $j=i+a$,

$$
 v(j)=-\overline{w_j(i)}v(i),\qquad
 u(j)=-e^{2\pi i t\cdot a}\overline{w_j(i)}u(i).
$$

If $u=v$, both vanish on $D_0$, hence everywhere by Lemma 2 applied to $v$.

Yet $u-v$ is supported in $X$ and has spectrum in $Z\cup(Z-t)$. Spectral restriction to $(Z-t)\setminus Z$ is injective there by Lemma 2. Thus
$\operatorname{dens}(D_0)\le |(Z-t)\setminus Z|$.
As $t\to0$ avoiding the indicated character kernel, the right side tends to zero by translation continuity in $L^1$. This proves the claim without using a nonclosed sum of spectral subspaces.

Finally take a vacant $j$ in a typical configuration $Y$. If $p_j=0$, Lemma 3 gives $G_{Y+j}=G_Y$. Otherwise $X=Y+j$ is typical with $j$ removable. If another vacant $i$ newly entered $D(X)$, the two nonzero vectors $q_i(Y)$ and $q_j(Y)$ would be proportional, contrary to $w_j(i)=0$. All exceptional sets can be removed at once, since $i,j$ range over a countable set and the assertions not involving marks depend only on the configuration. ∎

## 4. The measures obtained by removing a particle

For a Borel event $B$ define a positive operator-valued measure $M(B)$ as follows. When $B$ is a cylinder and $F$ contains its determining sites and $k,i$, put

$$
 M_{ki}(B)=\omega_F(a_k^*\mathbf 1_B a_i).
$$

Here is the finite construction and all the algebra needed. In the exterior algebra of $\mathbb C^F$ with its orthonormal subset basis, $a_i^*$ inserts the vector $e_i$ by exterior multiplication and $a_i$ is its adjoint. The occupation indicator $n_i=a_i^*a_i$ is diagonal, as is $\mathbf 1_B$. The operators satisfy
$a_i a_k^*+a_k^*a_i=\delta_{ik} I$, and two insertions or two removals anticommute. In particular $\|\sum_k t_k a_k^*\|\le\|t\|_2$. Diagonalize $\overline{K_F}$ in an orthonormal eigenbasis. Select its eigenvectors independently with probabilities their eigenvalues, wedge the selected vectors, and let $\omega_F$ denote the expectation of the vector state. For a one-particle state $v$ the entry with indices $s,t$ is $\overline{v_s}v_t$, explaining the conjugate on $K_F$. In general,

$$
 \omega_F(a_{s_1}^*\cdots a_{s_m}^* a_{t_m}\cdots a_{t_1})
       =\det [K_{s_\alpha t_\beta}]_{\alpha,\beta=1}^m .
$$

Indeed, for a fixed wedge the inner product after the two lists of removals is the sum of products of conjugate minors of the selected eigenvectors over common removed subsets. Averaging weights each such subset by the product of its eigenvalues, giving the displayed determinant by Cauchy–Binet. The identity includes repeated indices, with determinant zero. In particular diagonal events have law $\mu$ and the matrix entries just defined are consistent under enlargement of $F$: expand a cylinder in products of distinct $n_j$ and apply the identity. The positive-definite finite density matrix (all eigenvalues of $K_F$ are strictly between zero and one) also proves positivity of all finite patterns.

On cylinders $0\le M(B)\le K$ as forms on finitely supported vectors, with $M(\Omega)=K$, where $\Omega=\{0,1\}^E$. Each positive scalar form extends to a finite Borel measure by consistency on the finite cubes, then polarization and boundedness give $M$ on all Borel events. Countable additivity is in matrix entries. The diagonal measures satisfy

$$
 M_{jj}(B)=\Pr(j\in X,\ X-j\in B).
$$

Every $M_{ki}$ is absolutely continuous with respect to each of $M_{kk}, M_{ii}$ by positivity. For a bounded measurable function $b$ write $M(b)=\int b\,dM$.

**Lemma 5.** Fix $i$ and define $c(B)$ by

$$
 c_k(B)=\int \mathbf{1}_B(Y+k)\,dM_{ki}(Y).
$$

For every Borel $B$, $\|c(B)\|_2\le1$ and

$$
 K c(B)=\mu(B) K e_i-(I-K)M(B)e_i .
$$

*Proof.* On cylinders $c_k(B)=\omega_F(\mathbf{1}_B a_k^*a_i)$, since insertion evaluates the indicator at the augmented set. Testing against finitely supported vectors gives the norm bound by the exterior multiplication estimate. For $B=\{J\subset X\}$ write $R=E_J K_J^{-1} E_J^*$, with $E_J$ the coordinate embedding (zero term for $J=\varnothing$). The determinant identity and Schur complementation give

$$
 M(B)=\mu(B)(K-KRK).
$$

For $k\notin J$ the $k$-th entry of $c(B)$ is $M_{ki}(B)$. For $k\in J$ it is $M_{ki}(\{J-k\subset X\})$, equal to $\mu(B)(RK)_{ki}$ by expanding the determinant with the column at $k$ replaced by the column at $i$. As $M(B)$ vanishes on the rows in $J$,
$c(B)=\mu(B)(K-KRK+RK)e_i$.
Multiplication by $K$ gives the formula. Linearity proves it for all cylinders.

Here is the passage to general events. Extend $c$ linearly to simple functions by the displayed integrals. For a cylinder function $g$ the same finite calculation and Cauchy–Schwarz give

$$
 \|c(g)\|_2\le\|g\|_{L^2(\mu)},\qquad
 \|M(g)e_i\|_2\le\|g\|_{L^2(M_{ii})}.
$$

For the first inequality test against a finite linear combination of insertions in $\omega_F(g a_k^* a_i)$. For the second, positivity gives
$|\langle v,M(g)e_i\rangle|^2\le\langle v,Kv\rangle\int|g|^2\,dM_{ii}$ by summing over a partition. Approximate $\mathbf{1}_B$ by cylinder indicators in $L^2(\mu+M_{ii})$, taking a subsequence converging almost everywhere for this measure. Such approximations follow by thresholding conditional expectations on increasing cubes. The columns converge strongly by the two bounds. Their limits are the asserted columns by entrywise dominated convergence: $M_{ki}$ is absolutely continuous with respect to $M_{ii}$ and also to $M_{kk}$, whose pushforward by $Y\mapsto Y+k$ equals $\mathbf{1}_{\{k\in X\}}\mu(dX)$. This proves the identity for all $B$. ∎

## 5. Spectral bands and single-site separation

Write $m_Y(u,v)$ for the density with respect to $\mu$ of the absolutely continuous part of the scalar measure $\langle u,M(\cdot)v\rangle$. In particular

$$
 m_Y(e_j,e_j)=\mathbf{1}_{\{j\notin Y\}}r_j(Y)\quad\text{almost surely}.
$$

This follows from the change of law in Lemma 4: the remaining part of $M_{jj}$ is carried by vacant configurations with $p_j=1$, a $\mu$-null set. When using densities take a common countable rational complex span of the test vectors appearing below, their translates and finite truncations. By uniqueness of densities and countability the forms are positive sesquilinear there and translation-covariant simultaneously almost surely. More precisely $m_{\tau_aY}(\tau_a u,\tau_a v)=m_Y(u,v)$, since this holds for the measures by their finite determinant formulas. All restrictions, nonzero tests and limits in the following argument use this common version.

**Lemma 6.** For $U\subset\{f\le1-\epsilon\}$ and $u\in\Pi_U\ell^2(E)$,

$$
 \langle u,M(B)u\rangle\le\epsilon^{-1}\mu(B)\|u\|^2
$$

for every event $B$. In particular the mixed measures with $u$ in one slot are absolutely continuous.

*Proof.* For a prescribed finite pattern first impose its vacancies on $V$. By inclusion-exclusion from the occupied formulas, the normalized matrix for this event is

$$
 L=K+K E_V(I-K_V)^{-1}E_V^* K .
$$

In detail, if $V$ is required vacant and a disjoint set $J$ occupied, the unnormalized $ki$ entry is

$$
 \det\begin{pmatrix}
 I-K_V&-K_{VJ}&-K_{Vi}\\
 K_{JV}& K_J&K_{Ji}\\
 K_{kV}&K_{kJ}&K_{ki}
 \end{pmatrix}.
$$

Expanding each row in $V$ as an identity row minus a kernel row gives the signed sum over occupied subpatterns, even if an index is repeated. Deleting the last row and column gives the pattern probability. Schur complementation on $V$ yields the corresponding blocks of $L$; taking the second Schur complement on $J$ gives the normalized matrix $L-L E_J L_J^{-1} E_J^* L\le L$. This proof keeps even the observed rows and columns. On unobserved coordinates it gives the conditional determinantal kernel, and in particular the vacancy update used earlier.

The correction in $\langle u,Lu\rangle$ is the supremum over $h$ supported on $V$ of
$2\operatorname{Re}\langle h,Ku\rangle-\langle h,(I-K)h\rangle$.
Completing the square on the Fourier side bounds it by
$\int_U f^2|\widehat u|^2/(1-f)$, since off $U$ the linear term vanishes. Adding the $K$ term gives the desired bound. Summing patterns and then extending the measure inequality proves the assertion. Mixed absolute continuity follows by positivity. ∎

**Lemma 7.** Let $B_i=\{Y:i\in D(Y)\}$. For a bounded Fourier multiplier $T$ supported on $\{f\le1-\epsilon\}$,

$$
 m_Y(Te_i,e_i)=0\quad\text{almost surely on }B_i.
$$

*Proof.* Put $C=\|T\|^2/\epsilon$. By Lemma 6 and Cauchy–Schwarz for $m_Y$, testing against all rational finite combinations gives

$$
 \sum_j |m_Y(Te_j,e_k)|^2\le C\,m_Y(e_k,e_k)
$$

simultaneously for all $k$. Fix $\delta>0$. For $j\in X$, $p_j(X)<1$ and $r_j(X)\ge\delta$ define the covariant array

$$
 R_X(j,k)=\frac{m_{X-j}(Te_j,e_k)}{r_j(X)}
$$

and use zero otherwise. By the change of law under removal,

$$
 \mathbb E\sum_j |R_X(j,k)|^2
 \le \delta^{-1}\mathbb E\sum_j |m_Y(Te_j,e_k)|^2
 \le (C/\delta) K_{kk}.
$$

Mass transport gives the same bound for expected squared row norms. Thus almost surely every row defines a continuous functional on $\ell^2(E)$. Its entries at $k\in X-j$ vanish by the diagonal formula and positivity.

Every row also annihilates $\Pi_Z\ell^2(E)$. Indeed for a fixed $z$ in a countable dense subset of that space and finite truncations $z_n\to z$,

$$
 \mathbb E|m_Y(Te_j,z_n)|^2
 \le C\langle z_n,Kz_n\rangle\longrightarrow0 .
$$

Under the change of law, division by $r_j$ and restriction to $r_j\ge\delta$ bound the corresponding squared expectation by $1/\delta$ times this quantity. The row applied to $z_n$ therefore tends to zero in $L^2$, and also to its value at $z$ almost surely by row continuity. This proves the assertion by density.

If $Y=X-j$ and $j\in D(Y)$, the row therefore vanishes at $j$ as well: $e_j$ belongs to the closed span of $\ell^2(Y)$ and $\Pi_Z\ell^2(E)$, by the definition of $D$. Change the law back and take a sequence $\delta\downarrow0$. This proves the conclusion on $\{i\in D(Y),r_i>0\}$; for $r_i=0$ it follows directly from positivity and the diagonal formula. ∎

## 6. Singular deletions and the conclusion

*Proof of Theorem 1.* Fix $i$ and take $B=B_i$ as in Lemma 7. We must not replace the deleted laws by their absolutely continuous parts in Lemma 5. To handle the singular part, define a Borel function $b$ everywhere as follows. On $\mathcal T$ from Lemma 4, take $b=\mathbf{1}_B$. Off $\mathcal T$ use the first $k\ne i$ in a fixed enumeration with $k\notin Y$ and $Y+k\in\mathcal T$, and set $b(Y)=\mathbf{1}_B(Y+k)$, using zero if there is no such $k$. The choice is immaterial: if also $Y+l\in\mathcal T$ for another such $l$, then

$$
 \mathbf{1}_B(Y+k)=\mathbf{1}_B(Y+k+l)=\mathbf{1}_B(Y+l).
$$

This is exactly why Lemma 4 allowed an arbitrary target.

For $k\ne i$, $M_{kk}$-almost every $Y$ has $k\notin Y$ and $Y+k\in\mathcal T$, so $\mathbf{1}_B(Y+k)=b(Y)$ there, including on $\mathcal T$ by the same lemma. This carries over to $M_{ki}$. For $k=i$, $\mathbf{1}_B(Y+i)=0$ always. Consequently

$$
 c(B)=M(b)e_i-d_i e_i,\qquad d_i=\int b\,dM_{ii}\ge0.
$$

Choose $\epsilon>0$ with $U=\{\epsilon\le f\le1-\epsilon\}$ of positive measure. Take $h$ with $\widehat h=\mathbf{1}_U\widehat e_i/f$ on $U$ and zero elsewhere, and put $u=Kh=\Pi_U e_i$, $v=(I-K)h$. Both $u$ and $v$ have the form $Te_i$ of Lemma 7. The mixed measures are absolutely continuous by Lemma 6, and $b=\mathbf{1}_B$ almost surely. Thus

$$
 \langle u,M(b)e_i\rangle=\langle v,M(B)e_i\rangle=0.
$$

Pair Lemma 5 with $h$. Since $\langle u,e_i\rangle=|U|$, it gives

$$
 -d_i |U|=\langle u,c(B)\rangle=\mu(B)|U|.
$$

Hence $\mu(B)=0$. By Lemma 3, $p_i=0$ on a set of probability zero (the site is automatically vacant there). Applying this to the complementary process and intersecting the countably many full-measure events proves the theorem. ∎

**Corollary 8.** Under the hypothesis of Theorem 1, almost surely for every finite $F\subset E$ the system

$$
 \bigl\{\xi\mapsto e^{2\pi i j\cdot\xi}:j\in X\cup F\bigr\}
 \quad\text{in } L^2(\{f>0\})
$$

is minimal: none of its members belongs to the closed span of the others.

*Proof.* The proof gave $D(X)=\varnothing$ almost surely. Theorem 1 and the changes of law in Lemma 4 show that forcing any finite pattern preserves absolute continuity with respect to $\mu$, by composition. Thus $D((X\cup F)-j)=\varnothing$ for all finite $F$ and $j\in E$ simultaneously. Apply the definition of $D$ at each $j\in X\cup F$. ∎

## 7. The known projection counterexample

For completeness, let $d=1$ and $f=\mathbf{1}_I$ for an interval of length $\rho\in(0,1)$, as in Ghosh ([Gho, Theorem 1.5](https://arxiv.org/pdf/1211.2435#page=6)). Expanding the two-point determinants, the covariance at displacement $j$ is $\rho\mathbf{1}_{\{j=0\}}-|\widehat f(j)|^2$. Its spectral density is

$$
 s(t)=\rho-|I\cap(I+t)|\le |t|,\qquad -1/2\le t\le1/2 .
$$

For $h_\delta(t)=c_\delta/(|t|+\delta)$ with integral one, $c_\delta\to0$. The centered linear statistic with coefficients $\widehat h_\delta(j)$ has variance $\int s|h_\delta|^2\le c_\delta$; the statistic is defined by $L^2$ approximation since $s$ is bounded. Its coefficient at zero is one. Consequently the centered occupation at zero is an $L^2$ limit of functions of the other sites. It is determined by those sites, and both zero and one occur with positive probability. The same obstruction in any dimension follows by using the symbol $\mathbf{1}_I(\xi_1)$ and restricting to a coordinate line.

**AI usage.** OpenAI Dot developed the argument and drafted this note.

## References

- **LS.** R. Lyons and J. E. Steif. [Stationary determinantal processes: phase multiplicity, Bernoullicity, entropy, and domination](https://rdlyons.pages.iu.edu/pdf/dyn.pdf#page=54). Duke Math. J. 120 (2003), 515–575.

- **Gho.** S. Ghosh. [Determinantal processes and completeness of random exponentials: the critical case](https://arxiv.org/pdf/1211.2435#page=6). arXiv:1211.2435, Theorem 1.5.

- **GK.** S. Ghosh and M. Krishnapur. [Rigidity hierarchy in random point fields: random polynomials and determinantal processes](https://arxiv.org/pdf/1510.08814#page=8). arXiv:1510.08814, Theorem 2.2 and Remark 2.1.

- **Lyons.** R. Lyons. [Determinantal probability measures](https://arxiv.org/pdf/math/0204325#page=28). Publ. Math. IHES 98 (2003), 167–212.
