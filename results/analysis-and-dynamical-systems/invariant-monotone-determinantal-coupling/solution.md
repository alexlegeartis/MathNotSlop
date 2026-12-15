# An Invariant Monotone Coupling of the Wired and Free Uniform Spanning Forests

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026

## Abstract

On any connected locally finite network the wired and free uniform spanning forests admit a monotone coupling invariant under every network automorphism. We prove this for ordered determinantal kernels on an arbitrary countable set, without assumptions on the symmetry group. A finite-volume birth process follows the straight line between the two kernels. Conditioning a disagreement estimate on its exact state makes it possible to replace the rates by local ones uniformly in volume. For two kernels not necessarily ordered we obtain a simultaneous bound on all single-site disagreement probabilities, giving the trace-norm inequality proposed by Lyons and Thom.

## 1. The coupling problem

For a positive contraction $K$ on $\ell^2(E)$, $E$ countable, let $\mathbb P^K$ be the law on subsets of $E$ determined by

$$
\mathbb P^K(A\subseteq X)=\det K_{AA}\qquad (A\subseteq E\text{ finite}).
$$

Here $K_{AB}$ denotes the submatrix with rows in $A$ and columns in $B$. Identify sets with indicator functions. A monomial unitary maps each basis vector $e_i$ to a multiple of modulus one of $e_{g i}$ for a permutation $g$ of $E$. Invariance of a law under such a unitary means invariance under $g$.

**Theorem 1.** If $0\le P\le Q\le I$ on $\ell^2(E)$, there is a coupling $X\sim\mathbb P^P$, $Y\sim\mathbb P^Q$ with $X\subseteq Y$ almost surely, invariant under every monomial unitary commuting with both operators.

Ordinary stochastic domination follows from the ordered projection case of Lyons [2, Theorem 6.2]; see also [5, Theorem 2.1]. In general, stochastic domination alone need not give an invariant monotone coupling [4]. Bowen treated uniform spanning forests for residually amenable symmetry groups [3]; Lyons and Thom proved an invariant coupling theorem for determinantal laws on sofic groups [5, Theorem 5.1]. We require neither a group approximation nor a transitive action. OpenAI [6, Theorems 1.1 and 1.3] gives factor-of-IID constructions for individual laws, including the free forest on simple unweighted graphs, whereas our problem asks for an invariant joint law satisfying inclusion.

**Theorem 2.** On every connected locally finite network there exists an automorphism-invariant coupling of the wired and free uniform spanning forests in which every wired edge belongs to the free forest.

*Proof.* Choose one orientation per edge and use the corresponding orthonormal edge basis of the energy space. The transfer-current theorem [1, Theorem 7.8 and the subsequent formulas] gives the wired and free laws as determinantal measures of the projections onto the closed star space and the orthogonal complement of the closed cycle space, respectively. Stars are orthogonal to cycles, so the projections are ordered. Every conductance-preserving automorphism acts by a signed permutation and preserves both spaces. Apply Theorem 1. □

In particular the coupling on a Cayley graph is invariant under group translations. This answers the invariance question of Benjamini, Lyons, Peres and Schramm [1, Question 15.10]. We assert existence of the joint law, not uniqueness or sampling of the pair as a factor of IID.

## 2. A local flow on the Boolean cube

On a finite set $S$ write $\nu_C(a)=\mathbb P^C(X=a)$, where $a\subseteq S$. For $i\notin a$ write $a+i=a\cup\{i\}$, and similarly use $a-i$ for removal.

**Lemma 3.** Fix $0<\epsilon<1/2$ and $m<\infty$. Suppose $|S|\le m$, $\epsilon I\le C\le(1-\epsilon)I$ and $v\in\mathbb C^S$ with $\|v\|\le1$. There are nonnegative rates $r_i(a;C,v)$ for $a\to a+i$, zero for $i\in a$, such that

$$
\left.\frac{d}{du}\nu_{C+uvv^*}(a)\right|_{u=0}
 = \sum_{i\in a}\nu_C(a-i)r_i(a-i;C,v)
   -\nu_C(a)\sum_{i\notin a} r_i(a;C,v).
$$

They are bounded and Lipschitz in $C$ in operator norm, uniformly in $S,a,i,v$, with constants depending only on $\epsilon,m$. The choice respects relabeling and depends on $C,v$ only through the probability vector and its derivative.

*Proof.* Let $d$ be the vector on the left. Each entry of $\nu_{C+uvv^*}$ is affine in $u$ by inclusion-exclusion and multilinearity of determinants. For small $u>0$, finite determinantal domination gives a monotone coupling of $\nu_C$ and $\nu_{C+uvv^*}$. To see why no commutation hypothesis is needed, embed the coordinate space isometrically by

$$
z\mapsto(C^{1/2}z,\sqrt u\,v^*z,(I-C-uvv^*)^{1/2}z).
$$

Complete the embedded coordinate vectors to an orthonormal basis. The projections onto the first summand and onto the first two summands are nested, so their determinantal laws can be coupled monotonically by [2, Theorem 6.2] and Strassen's theorem. Restrict to the embedded coordinates.

Split each coupled move along a chain of single additions and divide the masses by $u$. Thus $d$ lies in the cone spanned by

$$
b_{a,i}=\delta_{a+i}-\delta_a,\qquad i\notin a.
$$

We give a Lipschitz choice of coefficients $w_{a,i}\ge0$ for $d=\sum w_{a,i}b_{a,i}$. The linear functional $\ell(d)=\sum_a |a|d(a)$ is one on all generators. Thus the section $\ell=1$ of the cone is their compact convex hull. Triangulate this polytope by barycentric subdivision. At each vertex of the triangulation choose a convex representation in the original generators. On each simplex interpolate the coefficient vectors affinely. They agree on shared faces. Extend homogeneously on rays and set the coefficients to zero at the origin. This continuous map is linear on finitely many polyhedral cones, hence Lipschitz on their convex union: split a segment into pieces in these cones and use the largest of the finitely many linear norms. Average the rule over all relabelings to make it equivariant.

Now $\ell(d)=\|v\|^2$, by differentiating the expected cardinality, so each $w_{a,i}\le1$. Set $r_i=w_{a,i}/\nu_C(a)$ for $i\notin a$. As shown below, $\nu_C(a)\ge\epsilon^{|S|}$. The probabilities and derivatives are polynomials in the matrix entries and in $v,\bar v$, hence uniformly Lipschitz in $C$ on these bounded sets. This proves all assertions. The empty cube needs no rates. □

## 3. Conditioning and uniform estimates

Let $\Lambda$ be finite, $\epsilon I\le K\le(1-\epsilon)I$ on $\ell^2(\Lambda)$, $S\subseteq\Lambda$, $F=\Lambda\setminus S$. Given $x\subseteq\Lambda$ let

$$
M_x=K_{FF}-\operatorname{diag}(1-x_j:j\in F),\qquad
 C_x=K_{SS}-K_{SF}M_x^{-1}K_{FS}.
$$

Empty blocks contribute zero. To see invertibility, put $J=\operatorname{diag}(2x_j-1:j\in F)$. The Hermitian part of $JM_x$ is block diagonal on occupied and vacant sites with blocks of $K$ and $I-K$, respectively. Thus $\|M_x z\|\ge\epsilon\|z\|$. Also $-I\le M_x\le I$.

The conditional law on $S$ given $x_F$ is $\nu_{C_x}$. Indeed the probability of the pattern $x_F$ equals $\det M_x$ times $(-1)$ to the number of vacant sites, by inclusion-exclusion. Requiring also $A\subseteq X$ for $A\subseteq S$ gives the enlarged determinant with no subtraction on $A$. The block determinant formula gives the conditional inclusion probabilities.

Every successive conditional kernel still lies between $\epsilon I$ and $(1-\epsilon)I$. Conditioning one site to be occupied takes a Schur complement in $K$. This is bounded below by $\epsilon I$, by minimizing the quadratic form over the removed coordinate, and bounded above by the compression of $K$. For a vacant site apply the same argument to $I-K$, the kernel of the complement. The single-site formulas follow from the displayed expression, and successive elimination gives the same Schur complement as simultaneous elimination. Every conditional probability of either value at a single site is therefore at least $\epsilon$, proving the cube bound in Lemma 3. If $x,x'$ differ at one site then

$$
\mathbb P^K(X=x')/\mathbb P^K(X=x)\le\epsilon^{-1}.
$$

**Lemma 4.** If $|S|\le m$, for each $x$ there are weights $w_j(x)$ on $F$, independent of $y$, such that

$$
\|C_x-C_y\|\le (1+\epsilon^{-1})\sum_{j\in F}w_j(x)\mathbf 1_{\{x_j\ne y_j\}},
 \qquad \sum_{j\in F}w_j(x)\le m\epsilon^{-2}.
$$

If $K$ is supported on the diagonal and edges of a graph, let $C_x^{(R)}$ denote the conditional kernel computed on the compression to sites at graph distance at most $R$ from $S$, conditioning there outside $S$. Then

$$
\|C_x-C_x^{(R)}\|\le\eta_R,\qquad\eta_R\longrightarrow0,
$$

uniformly in the volume, graph, kernel and configuration for fixed $\epsilon$.

*Proof.* Write $D=M_x-M_y$ and $B=K_{SF}M_x^{-1}$. Applying the resolvent identity twice gives

$$
C_x-C_y=B(D+DM_y^{-1}D)B^*.
$$

Since $D$ is diagonal with entries $0,\pm1$, set $w_j(x)=\|Be_j\|^2$. The norm of the first term is at most the sum of these weights on the discrepancy set; the second is bounded by $\epsilon^{-1}$ times that sum. The squared Hilbert–Schmidt norm of $B$ is at most $m\epsilon^{-2}$.

For the second estimate approximate $M_x^{-1}$ by $M_x\sum_{l=0}^k(I-M_x^2)^l$. The operator error is at most $\epsilon^{-1}(1-\epsilon^2)^{k+1}$ by the spectral bounds. In the expression for $C_x$ this polynomial uses walks of length at most $2k+3$ starting in $S$, hence gives the same matrix in the compressed calculation if $R\ge2k+3$. Twice the operator error bounds the difference; take the largest admissible $k$ for $R\ge3$. □

## 4. Two birth processes in the same finite volume

First suppose $P=aI+A^*A$, $Q=P+B^*B$ where $a\ge0$, $A,B$ commute with all the symmetries under consideration and each has at most $m$ nonzero entries per row and column. Assume the margin

$$
\epsilon I\le P\le Q\le(1-\epsilon)I.
$$

Make a graph on $E$ by joining distinct sites occurring in a common row of $A$ or $B$. It has degree at most $2m(m-1)$, is invariant, and supports $K_t=P+tB^*B$ for $0\le t\le1$.

Compress $K_t$ to a finite $\Lambda\subseteq E$ and let $\mu_t$ be its determinantal law there. The derivative of the compressed kernel is $\sum_u v_uv_u^*$, with $v_u$ the restriction of $B^*e_u$ to $\Lambda$. Omit zero vectors; at most $m|\Lambda|$ terms remain. For each term write $S_u=\operatorname{supp}v_u$, so $|S_u|\le m$, and use the conditional kernel $C_{u,x}$ for $S_u$ at time $t$ given the rest of $\Lambda$. Note that $\|v_u\|\le\|B\|\le1$.

Define a pure birth chain $X$ on subsets of $\Lambda$, starting with law $\mu_0$, with rates

$$
c_i(t,x)=\sum_{u:\ i\in S_u}r_i(x_{S_u};C_{u,x},v_u)
 \qquad (i\in\Lambda).
$$

Here $v_u$ in the local rule is restricted to $S_u$. At most $m$ terms occur for each $i$ by the column bound on $B$. The rates are bounded uniformly in $\Lambda$ and vanish at occupied sites.

**Lemma 5.** At each time $t$ the law of $X_t$ is $\mu_t$.

*Proof.* For a perturbation by $h v_uv_u^*$, the marginal outside $S_u$ is unchanged. Given that exterior, the conditional kernel on $S_u$ changes by exactly $h v_uv_u^*$, by the Schur formula. Thus Lemma 3, multiplied by the unchanged exterior probability, gives the forward equation for this directional derivative of the full law. Differentiation is linear in the direction, since each configuration probability is a polynomial in the kernel entries. Summing gives

$$
\mu'_t(x)=\sum_{j\in x}\mu_t(x-j)c_j(t,x-j)-\mu_t(x)\sum_j c_j(t,x).
$$

Uniqueness for this finite linear system proves the lemma. □

Define another birth chain $Y$ in the same volume, with $Y_0=X_0$. Its rates $b_i(t,y)$ use the same formula as $c_i(t,y)$, replacing $C_{u,y}$ by $C_{u,y}^{(R)}$ from Lemma 4, with distances in the full graph and matrices still restricted to $\Lambda$. These are local rates. Couple the chains by making births at $i$ simultaneous at rate $\min(c_i,b_i)$, with separate births at the respective residual rates.

**Lemma 6.** There is a constant $L=L(m,\epsilon)$ independent of $R\ge3$ and $\Lambda$ such that

$$
\max_{i\in\Lambda}\mathbb P(X_1(i)\ne Y_1(i))\le L\eta_R.
$$

*Proof.* Define

$$
f_i(t,x)=\mathbb P(X_t(i)\ne Y_t(i)\mid X_t=x),
 \qquad z(t)=\max_{i,x}f_i(t,x).
$$

All conditioning events have positive probability. We first claim, for every $i,x$, that

$$
\mathbb E\big[|c_i(t,x)-b_i(t,Y_t)|\mid X_t=x\big]\le C_0(z(t)+\eta_R).
$$

Indeed, first compare the two exact rates on $x,y$. For a summand indexed by $u$, if the local states disagree, pay a constant times $\sum_{j\in S_u}\mathbf 1_{\{x_j\ne y_j\}}$. For matching local states use the Lipschitz estimate of Lemma 3 with Lemma 4. The resulting exterior weights depend only on $t,u,x$, and have sum bounded by $m\epsilon^{-2}$ before multiplication by the Lipschitz and resolvent constants. Conditioning on $X_t=x$ thus replaces each discrepancy indicator by at most $z(t)$. Replacing the exact kernel on $y$ by its local version costs at most a constant times $\eta_R$. Sum over at most $m$ centers. All constants depend only on $m,\epsilon$.

We give the conditional forward equation. Suppress $t$ in the notation; write $\mathbb E_x$ for the conditional expectation given $X_t=x$ and $Y$ for $Y_t$. Let $g_i(x)=\mu(x)f_i(x)$. A jump of $X$ at $j\ne i$ leaves the discrepancy at $i$ unchanged and has total rate $c_j(x)$ irrespective of $Y$. Jumps only of $Y$ at $j\ne i$ have no effect. Every jump of $X$ removes its pre-jump contribution at $x$. For $i\in x$, an incoming jump at $i$ from $x-i$ leaves a discrepancy only if $Y(i)=0$ and the jump is not shared. A jump of $Y$ alone at $i$ removes a discrepancy if $i\in x$ and creates one if $i\notin x$. Thus

$$
\begin{aligned}
 g'_i(x)&=\sum_{j\in x,\ j\ne i}g_i(x-j)c_j(x-j)-g_i(x)\sum_j c_j(x)\\
 &\quad-\mathbf 1_{\{i\in x\}}\mu(x)\mathbb E_x[b_i(Y)]+D_i(x),\\
 D_i(x)&=\begin{cases}
 \mu(x-i)\mathbb E_{x-i}\big[\mathbf 1_{\{Y(i)=0\}}(c_i(x-i)-b_i(Y))_+\big], & i\in x,\\
 \mu(x)\mathbb E_x\big[(b_i(Y)-c_i(x))_+\big], & i\notin x .
 \end{cases}
 \end{aligned}
$$

Here $b_i(Y)=0$ when $Y(i)=1$, and $c_i(x)=0$ for $i\in x$. Dividing by $\mu(x)$ and subtracting $f_i(x)\mu'(x)/\mu(x)$ gives

$$
\begin{aligned}
 f'_i(x)={}&\sum_{j\in x,\ j\ne i}
 \frac{\mu(x-j)}{\mu(x)}c_j(x-j)\big(f_i(x-j)-f_i(x)\big)\\
 &-\mathbf 1_{\{i\in x\}}\frac{\mu(x-i)}{\mu(x)}c_i(x-i)f_i(x)
 -\mathbf 1_{\{i\in x\}}\mathbb E_x[b_i(Y)]
 +\frac{D_i(x)}{\mu(x)},
 \end{aligned}
$$

where both subtracted terms are omitted if $i\notin x$. At a maximizing $(i,x)$ the sum and both negative contributions are nonpositive. The one-site probability ratio and the conditional rate estimate bound the remaining term by $\epsilon^{-1}C_0(z+\eta_R)$. Since $z$ is a finite maximum of continuously differentiable functions, this bounds $z'$ almost everywhere. Now $z(0)=0$, so integration gives $z(1)\le(\exp(C_0/\epsilon)-1)\eta_R$. □

## 5. Symmetry in the limit

*Proof of Theorem 1 under the sparsity and margin assumptions.* Fix $R$. Define the local rates of $Y$ on all of $E$ by the same formula, now with full row supports. At $i$ the rates depend only on sites at graph distance at most $R+1$: each support containing $i$ is a clique. The rates agree with the finite-volume rules whenever this ball is in $\Lambda$. They respect the joint symmetries, since the summands are permuted, each $v_uv_u^*$ transforms by monomial conjugation, and diagonal phases do not affect local probabilities or their derivatives.

Start with $\mathbb P^P$ and use independent Poisson clocks of a common rate $M$ bounding the birth rates, each ring carrying an independent uniform mark for thinning at rate $b_i(t,y)/M$. This defines the process up to time one. Indeed, if a ball of radius $R+1$ has at most $D_R$ sites, the expected number of possible backward chains of $n$ clock rings starting at one prescribed site is at most $(MD_R)^n/n!$. At each step choose a site of the dependence ball and require strictly decreasing ring times; repeated sites are covered by the Poisson factorial moment formula. Hence no infinite backward chain occurs, and finite branching makes each required history finite. This also gives convergence of the finite-volume initial and final pair $(Y_0,Y_1)$ as $\Lambda$ exhausts $E$, by using the same initial configuration and clocks in every volume.

The resulting pair law is invariant, has first marginal $\mathbb P^P$, and is supported on inclusion. For any finite $H\subset E$ the second marginal on $H$ is within $|H|L\eta_R$ in total variation of $\mathbb P^Q$ on $H$, by Lemmas 5 and 6 and the union bound before passing to the limit. Let $R$ tend to infinity and take a weak subsequential limit on the compact product space. Inclusion and each symmetry are preserved, and the second marginal is exactly $\mathbb P^Q$. □

*Proof of Theorem 1 in general.* We approximate without losing any symmetry. On three copies of $\ell^2(E)$ take

$$
T=\begin{pmatrix}
 0&P^{1/2}&(Q-P)^{1/2}\\
 P^{1/2}&0&0\\
 (Q-P)^{1/2}&0&0
 \end{pmatrix}.
$$

This is a self-adjoint contraction, since the column below the upper left entry has squared modulus $Q$. It commutes with the diagonal action of every common monomial symmetry.

Let $T_n$ retain entries of modulus at least $1/n$ and put all other entries equal to zero. This preserves self-adjointness and the symmetries. There are at most $n^2$ retained entries per row and column and the absolute row and column sums are at most $n$ by Cauchy–Schwarz. Thus $\|T_n\|\le n$, and $T_n z\to Tz$ on finitely supported vectors by square summability.

To restore a uniform norm bound, choose a real continuous function $h$ of compact support with $|h|\le1$, equal to the identity on $[-1,1]$. Then $h(T_n)\to T$ strongly. Indeed for $w=(T\pm iI)z$ with $z$ finitely supported,

$$
\|(T_n\pm iI)^{-1}w-z\|\le\|(T-T_n)z\|\longrightarrow0.
$$

Such $w$ form a dense set, so the resolvents converge strongly everywhere by their uniform bounds. Products and linear combinations converge strongly too; the two scalar resolvent functions generate a uniformly dense algebra in the continuous functions vanishing at infinity, by Stone–Weierstrass. This proves the assertion by functional calculus.

Approximate $h$ by real polynomials on $[-n,n]$ to within $1/n$ and divide each by $1+1/n$. Applying these rescaled polynomials to $T_n$ gives self-adjoint contractions converging strongly to $T$. They have bounded row and column support sizes for each fixed $n$, since each polynomial has finite degree. Let $A_n,B_n$ be their two blocks below the upper left entry. Both blocks and their adjoints converge strongly to the indicated square roots. They commute with the symmetries and $A_n^*A_n+B_n^*B_n\le I$.

For $0<\epsilon<1/2$ put

$$
P_n=\epsilon I+(1-2\epsilon)A_n^*A_n,\qquad
 Q_n=P_n+(1-2\epsilon)B_n^*B_n .
$$

These satisfy the margin and sparsity assumptions with the two blocks rescaled by $\sqrt{1-2\epsilon}$. Let $n\to\infty$ and $\epsilon\to0$ together. The corresponding determinantal laws converge to the desired marginals because every finite inclusion probability is a determinant of converging entries. Taking a weak limit of a subsequence of the invariant monotone couplings proves Theorem 1. □

## 6. The trace-norm inequality

**Theorem 7.** For arbitrary positive contractions $P,Q$ on $\ell^2(E)$ there is a coupling of $\mathbb P^P,\mathbb P^Q$, invariant under all their common monomial symmetries, satisfying simultaneously

$$
\mathbb P(X_i\ne Y_i)\le \langle |P-Q|e_i,e_i\rangle\qquad(i\in E).
$$

*Proof.* First suppose $P,Q\le(1-\delta)I$ for some $\delta>0$. Let $D=Q-P=D_+-D_-$ be the decomposition into positive and negative parts, and $K_t=P+tD$. For an integer $n$ large enough that $h\|D_+\|\le\delta$, $h=1/n$, set

$$
U_t=K_t+hD_+=K_{t+h}+hD_-\le I
 \qquad(t=0,h,\ldots,1-h).
$$

Use Theorem 1 for both comparisons with $U_t$. In a monotone coupling the disagreement probability at a site equals the difference of the diagonal entries. Glue the finitely many couplings along the zigzag of kernels by conditional independence over each shared marginal. This preserves all common symmetries: for each symmetry the transformed disintegration agrees almost surely with the original one by uniqueness. The union bound at any $i$ gives the sum of $n$ copies of $h(D_++D_-)_{ii}$.

In general apply this to $(1-\delta)P,(1-\delta)Q$ and take a weak subsequential limit as $\delta\downarrow0$. All single-site bounds pass to the limit. □

For left-translation invariant kernels on a countable group, write $\tau(T)=\langle Te_1,e_1\rangle$, with $1$ the identity. Taking the infimum of the probability of disagreement there over invariant joinings gives

$$
\bar d(\mathbb P^P,\mathbb P^Q)\le\tau(|P-Q|).
$$

For finite matrices summing gives expected symmetric difference at most $\operatorname{Tr}|P-Q|$, without invariance assumptions. These are the inequalities proposed in [5, p. 597, following Lemma 7.9]. The constant one is sharp already for ordered kernels.

**AI usage.** OpenAI Dot developed the proof and drafted this note.

## References

1. I. Benjamini, R. Lyons, Y. Peres and O. Schramm. [Uniform spanning forests](https://doi.org/10.1214/aop/1008956321). Ann. Probab. 29 (2001), 1–65. [Theorem 7.8](https://rdlyons.pages.iu.edu/pdf/usf.pdf#page=25) and [Question 15.10](https://rdlyons.pages.iu.edu/pdf/usf.pdf#page=66).

2. R. Lyons. [Determinantal probability measures](https://rdlyons.pages.iu.edu/pdf/bases.pdf#page=18). Publ. Math. IHES 98 (2003), 167–212, Theorem 6.2.

3. L. Bowen. [Couplings of uniform spanning forests](https://www.jstor.org/stable/4097192). Proc. Amer. Math. Soc. 132 (2004), 2151–2158.

4. P. Mester. [Invariant monotone coupling need not exist](https://arxiv.org/abs/1011.2283).

5. R. Lyons and A. Thom. [Invariant coupling of determinantal measures on sofic groups](https://doi.org/10.1017/etds.2014.70). Ergodic Theory Dynam. Systems 36 (2016), 574–607. Theorems 2.1, 5.1 and [p. 597](https://rdlyons.pages.iu.edu/pdf/couple-pub.pdf#page=25).

6. OpenAI. [The free uniform spanning forest is a factor of IID](https://github.com/openai/math/blob/main/preprints/The-free-uniform-spanning-forest-is-a-factor-of-IID-September-25-2026/The-free-uniform-spanning-forest-is-a-factor-of-IID-September-25-2026.pdf). Preprint, 25 September 2026, Theorems 1.1 and 1.3.
