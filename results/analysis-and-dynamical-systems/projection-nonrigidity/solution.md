# A Translation-Invariant Projection Determinantal Process Without Number Rigidity

Alexey Kravatskiy · [OpenSmallProblems](https://opensmallproblems.github.io/) · 15 December 2026

[PDF](note.pdf) · [LaTeX](note.tex)

**Abstract.** We answer a question of Ghosh and Krishnapur in the negative. In every dimension there is a bounded spectral set of measure one half whose translation-invariant determinantal process on Euclidean space is not number rigid. Even whether the unit cube is empty cannot be determined from the complete exterior configuration. We first add an oscillation in a new Fourier variable. Its contribution to the squared norm of the multiplier is quadratic in its amplitude, whereas the information it reveals about the original layer is at most quartic. Placing the layers far apart realizes this estimate on the original space. The proof also gives a lattice example.

## 1. Statement and construction

For a locally finite configuration $X$ write $X_A=X\cap A$ and $N_A=|X_A|$. Number rigidity means that for each bounded Borel set $D$ the count $N_D$ is almost surely a measurable function of $X_{D^c}$. In 2015 Ghosh and Krishnapur asked whether a translation-invariant determinantal point process on $\mathbb R^d$ with a projection kernel must be number rigid ([GK, p. 8](https://arxiv.org/pdf/1510.08814v1#page=8)). They proved that a projection is necessary and pointed out that it does not suffice in the hyperbolic plane. Lin, Qiu and Wang ([LQW](https://arxiv.org/pdf/2407.14168)) proved rigidity on the line for certain generalized Cantor spectral sets. Bufetov, Dabrowski and Qiu ([BDQ, Proposition 4.4](https://arxiv.org/pdf/1507.00670#page=13)) showed failure of linear rigidity for a tensor square of the sine kernel. Excluding linear prediction from box counts does not exclude arbitrary measurable prediction from all exterior positions. We address the latter question, with a different spectral set.

Take $G=\mathbb R^d$ or $\mathbb Z^d$, $d\ge1$, with Lebesgue or counting measure. Let $C=[-1/2,1/2)^d$, also used as the fundamental domain of the dual torus in the lattice case. Put $D=[0,1)^d\cap G$. For an integrable multiplier $0\le g\le1$ write $K_g$ for the convolution kernel

$$
 K_g(x,y)=\int e^{2\pi i(x-y)\cdot\xi}g(\xi)\,d\xi .
$$

The associated determinantal process has joint intensities $\det[K_g(x_i,x_j)]$. We also use $G\times\mathbb Z$, with one extra dual variable in $\mathbb T=\mathbb R/\mathbb Z$. These positive contractions are locally trace class: on bounded sets the Fourier restriction weighted by $\sqrt g$ is Hilbert–Schmidt. See ([Sos, Theorem 3](https://arxiv.org/pdf/math/0002099#page=13)) for the existence criterion; local approximation is detailed below.

**Theorem 1.** There exists a Borel set $S\subset C$ of measure $1/2$ such that for the process of the orthogonal projection $K_{\mathbf{1}_S}$,

$$
 \mathbb E\operatorname{Var}(\mathbf{1}_{\{N_D=0\}}\mid X_{D^c})>1/64.
$$

In particular this process is not number rigid.

Set $g_1=\mathbf{1}_C/2$ and $\delta_n=1/(4\sqrt n)$. We will choose integers $m_n$ successively large and put

$$
 g_{n+1}(\xi)=g_n(\xi)+\delta_n g_n(\xi)(1-g_n(\xi))\cos(2\pi m_n\xi_1).
$$

The proof has two parts. First we bound how much a distant part of a configuration can help in predicting a hole. Then we use this localization to compare a high oscillation with a system of weakly coupled layers. Importantly, bounds for localization need only hold at each fixed stage, not uniformly as the multiplier approaches a projection.

## 2. Local laws and finite observations

A window is a bounded finite union of boxes, in finitely many layers when layers are present. In a lattice direction we use finite sets. Denote by $K_A$ the compression to $A$, and by $K_{AB}$ a rectangular block. For disjoint windows $D,J,Q$ set

$$
 \begin{aligned}
 V&=\mathbf{1}_{\{N_D=0\}},&
 R_K(D\mid J)&=\mathbb E\operatorname{Var}(V\mid X_J),\\
 L_K(D,J,Q)&=-\mathbb E\operatorname{Cov}(N_D,N_Q\mid X_J),&
 R_K(D)&=\mathbb E\operatorname{Var}(V\mid X_{D^c}).
 \end{aligned}
$$

The notation applies also to finite matrices and finite sets. As $J$ exhausts the complement, $R_K(D\mid J)$ decreases to $R_K(D)$ by martingale convergence.

**Lemma 2.** On any fixed window, uniform convergence of continuous correlation kernels implies total variation convergence of the configuration laws and uniform bounds on all count moments. The same holds for approximations by kernels averaged on pairs of cells of a partition with mesh tending to zero. Thus $R_K(D\mid J)$ and $L_K(D,J,Q)$ converge under these approximations.

*Proof.* With a common diagonal bound $b$, correlation determinants of order $r$ are at most $b^r$ by positivity. The density of exactly the list $\mathbf x$ of $r$ points in a window $H$, integrated against $d\mathbf x/r!$, is

$$
 \sum_{l\ge0}\frac{(-1)^l}{l!}\int_{H^l}
     \det K[\mathbf x,\mathbf y]\,d\mathbf y ,
$$

where brackets indicate the principal matrix on the concatenated list. This is inclusion-exclusion on the remaining points, absolutely convergent by the determinant bound. The resulting bound $b^r e^{b|H|}$ is summable against $|H|^r/r!$ even with any polynomial factor. This proves the convergence claims for laws and moments.

For a partition, compress $K$ to the normalized cell indicators. The finite determinantal sample of cells, with one point independently uniform in each selected cell, has the averaged kernel by its correlation determinants. In particular the approximations can be used to construct the local laws, consistently by uniqueness of the displayed densities. Conditional variances of bounded random variables averaged over the conditioning data are continuous in total variation: they are infima of squared risks over predictors bounded in the same range. Truncation and the uniform moment bounds give the assertion also for counts, and polarization gives covariances. When the windows are unions of cells the extra uniform positions give no information beyond the observed cells. ∎

Suppose for now that $0\le K\le aI$ with $a<1$. In finite dimensions observing occupation or vacancy at $j$ with $p=K_{jj}$ gives on the remaining sites respectively

$$
 K^{1}=K_{\mathrm{rem}}-ww^*/p,\qquad K^{0}=K_{\mathrm{rem}}+ww^*/(1-p),
 \qquad w=K_{{\mathrm{rem}},j}.
$$

These formulas follow from the determinant inclusion probabilities and Schur complementation; only observations of positive probability are used. Both matrices remain between zero and $aI$. For the second upper bound use the Schur complement in $aI-K$ and $a-p\le1-p$; if $p=a$ then $w=0$. When $p=0$ the observation is deterministic.

**Lemma 3.** Write $O=(D\cup J)^c$ and define

$$
 L_K(D,J)=\lim_{Q\uparrow O}L_K(D,J,Q).
$$

The limit exists, lies in $[0,\mathbb E N_D]$, and tends to zero as $J$ exhausts $D^c$. Moreover

$$
 0\le R_K(D\mid J)-R_K(D)\le(1-a)^{-2} L_K(D,J).
$$

*Proof.* For finite sets, given $X_J$ let $B$ be the remaining kernel. By the two-point formula the negative conditional covariance is $\|B_{DQ}\|_{\mathrm{HS}}^2$, the sum of squared absolute entries. In particular the expected value increases with $Q$ and is at most $\mathbb E\operatorname{Tr}B_D=\mathbb E N_D$.

Reveal a further $j$ outside $D$ with current probability $p=B_{jj}$. For a set $U$ disjoint from $D$ and containing $j$, the expected squared norm from $D$ to $U-j$ after revealing $j$ is

$$
 \|B_{D,U-j}\|_{\mathrm{HS}}^2+
 \frac{\|B_{Dj}\|^2\|B_{j,U-j}\|^2}{p(1-p)}
 \ \le\ \|B_{D,U}\|_{\mathrm{HS}}^2-(1-a)\|B_{Dj}\|^2 .
$$

Indeed $B^2\le aB$ gives $\|B_{j,U-j}\|^2\le p(a-p)$ and $(a-p)/(1-p)\le a$. The correction is zero when $p=0$. Every surviving entry is a martingale under this reveal, so its expected squared modulus cannot decrease.

For disjoint additional windows $Q,W\subset O$, start with $U=Q\cup W$ and reveal $Q$ successively, removing each revealed site from $U$. The sum of the expected $\|B_{Dj}\|^2$ at their reveal times is at least $L_K(D,J,Q)$ by the martingale observation. Thus

$$
 L_K(D,J\cup Q,W)\le L_K(D,J,W)+a L_K(D,J,Q).
$$

For the variance bound, let $v$ be the current conditional probability of $V=1$. Conditioning on $V=1$ increases $p$ by

$$
 t=B_{jD}(I-B_D)^{-1}B_{Dj}\le (1-a)^{-1}\|B_{Dj}\|^2.
$$

The conditional covariance of $V$ with occupation at $j$ is $vt\le p(1-p)$. Hence the expected decrease in conditional variance is $(vt)^2/[p(1-p)]\le t$, with zero decrease for a deterministic observation. Sum the squared-norm estimate with initial $U=Q$: the sum of the expected $\|B_{Dj}\|^2$ at their reveal times is at most $L_K(D,J,Q)/(1-a)$. This proves

$$
 R_K(D\mid J)-R_K(D\mid J\cup Q)\le(1-a)^{-2}L_K(D,J,Q).
$$

All finite-window inequalities pass to continuum windows by Lemma 2. Exhaustion proves the variance bound and existence of the limit in the statement. Letting $W$ exhaust $O\setminus Q$ in the first inequality, using additivity of the covariance in the last set, gives

$$
 L_K(D,J\cup Q)\le L_K(D,J)-(1-a)L_K(D,J,Q).
$$

Along any increasing exhaustion $J_s$ of $D^c$, these total quantities decrease to some $\ell$. Taking $J=J_s$ and $Q=J_t\setminus J_s$, then sending $t$ to infinity, gives $\ell\le a L_K(D,J_s)$. Sending $s$ to infinity proves $\ell=0$. ∎

## 3. Continuity of the total conditional covariance

The previous limit over $Q$ must be controlled under a change of the ambient space. Convergence of the covariance for each fixed $Q$ alone would give the wrong semicontinuity.

**Lemma 4.** For the convolution kernels on the groups considered here, let $H=D\cup J$ be identified measure-preservingly with the same window in each of a sequence of spaces. Suppose all kernels, including the limit, have a common bound $0\le K\le aI$, $a<1$, and that the kernels on $H\times H$ of

$$
 K_H,\qquad (K^2)_H
$$

converge uniformly to the corresponding continuous kernels for the limit space. Then $L_K(D,J)$ converges as well. The square in the hypothesis is taken before compression.

*Proof.* Use the embedding $E_J:L^2(J)\to L^2(H)$, and put

$$
 A=I+K_{HJ}(I-K_J)^{-1}E_J^*,\qquad
 B=A K_H=K_H+K_{HJ}(I-K_J)^{-1} K_{JH}.
$$

For a bounded $Q$ outside $H$, put $G=A K_{HQ}K_{QH} A^*$. Here $G$ is the Gram kernel of the rows of $A K_{HQ}$. For a list $\mathbf x$ in $J$ with $B[\mathbf x]$ nonsingular, subtract from the row at $z\in D$ the linear combination of rows at $\mathbf x$ with coefficients

$$
 \alpha(z)=B_{z,\mathbf x}B[\mathbf x]^{-1}.
$$

Its resulting squared norm is

$$
 b_{\mathbf x}(z)=G(z,z)-2\operatorname{Re}\bigl(\alpha(z)G_{\mathbf x,z}\bigr)
                     +\alpha(z)G[\mathbf x]\alpha(z)^*.
$$

For the empty list no subtraction is made. Then

$$
 L_K(D,J,Q)=\sum_{r\ge0}\frac{1}{r!}\int_{J^r}
  \det(I-K_J)\det B[\mathbf x]\int_D b_{\mathbf x}(z)\,dz\,d\mathbf x ,
$$

with zero integrand on singular lists. The first determinant is Fredholm's determinant.

To verify this, first work with finitely many sites. The probability of exactly $\mathbf x$ in $J$, multiplied by the conditional inclusion probability of a list $\mathbf y$ outside $J$, is

$$
 \det(I-K_J)\det B'[\mathbf x,\mathbf y],\qquad
 B'=K+K_{\cdot J}(I-K_J)^{-1}K_{J\cdot}.
$$

Indeed, with $\mathbf u=(\mathbf x,\mathbf y)$, take the determinant with blocks $I-K_J,-K_{J,\mathbf u},K_{\mathbf u,J},K[\mathbf u]$ in row order. Expanding in identity rows is inclusion-exclusion for extra points of $J$; repeats of $\mathbf x$ contribute zero. Schur complementation gives the formula. Dividing by the probability for $\mathbf y$ empty gives the conditional kernel
$B'_{\cdot,\cdot}-B'_{\cdot,\mathbf x}B[\mathbf x]^{-1}B'_{\mathbf x,\cdot}$ on the exterior. Its block from $D$ to $Q$ is exactly the row subtraction above. By the contraction bound on conditional kernels,

$$
 0\le b_{\mathbf x}(z)\le a B(z,z).
$$

For finite windows use the cell approximation of Lemma 2. Equivalently, in the displayed integrals use the averaged kernels of the cell matrices. Each selected cell contributes its volume in the integration, compensating the normalization of its indicator; repeated cells give zero determinants. More explicitly, for a cell $U\subset D$ and the conditional cell matrix $C$, the squared row norm at $z\in U$ is
$\sum_{V\subset Q}|C_{UV}|^2/|U|\le aC_{UU}/|U|$.
Here $V$ ranges over cells, and $C_{UU}/|U|$ is the conditional intensity on $U$, bounded by the averaged model's $B(z,z)$ because the Schur subtraction is positive semidefinite. All kernels $B,G$ converge uniformly: the inverses on $J$ converge in operator norm by the common gap, and the rows multiplying them converge uniformly in $L^2(J)$. The Fredholm determinant converges by the inclusion-exclusion expansion of the void probability. Thus the integrands converge for nonsingular lists. For singular limit lists they tend to zero by the factor $\det B[\mathbf x]$ and the diagonal bound. Hadamard's inequality bounds this determinant by $(\sup_z B(z,z))^r$, with a uniform finite base, so dominated convergence proves the formula and the bound for nonsingular lists.

Now exhaust the exterior by $Q$. The Gram kernels before row subtraction increase in the positive semidefinite order, with limit

$$
 G=A\bigl((K^2)_H-K_H^2\bigr)A^* .
$$

Indeed the rows of $K$ are in $L^2$ and their Gram kernel is the kernel of $K^2$; for the convolution kernels here this is Plancherel's identity. The same row limit holds after applying $A$, by multiplication of the resulting $L^2$ rows by the increasing exterior indicators. This gives the total formula by monotone convergence. Its diagonal bound persists. Under the hypotheses of the lemma, $G$ in this last display converges uniformly by the same norm estimates, including for the identity terms in $A$. The dominated convergence argument now applies to the total formula. ∎

## 4. An additional Fourier variable

Let $K=K_g$ on $G$, and $0<\delta\le1/2$. On $G\times\mathbb Z$ use the multiplier

$$
 \widetilde g(\xi,\theta)=g(\xi)+\delta g(\xi)(1-g(\xi))\cos(2\pi\theta).
$$

Write $\widetilde K$ for this kernel and $K_0$ for the direct sum of independent layers with kernel $K$. Denote $D\times\{0\}$ simply by $D$ in the enlarged space.

**Lemma 5.** If $0\le g\le a<1$, then

$$
 R_{\widetilde K}(D)\ \ge\ R_K(D)-\tfrac12\delta^4\,\mathbb E_K N_D.
$$

The constant does not depend on $a$.

*Proof.* Consider a window $J$ of the central layer outside $D$ and a finite window $Q$ in other layers. Use finite cell compressions first. Write $A$ for the compressed central kernel on $D\cup J$, $B_0$ for the compression of $K_0$ to the other cells in $Q$. The perturbed matrix and its complement dominate respectively

$$
 (1-\delta)(A\oplus B_0),\qquad
 (1-\delta)((I-A)\oplus(I-B_0)).
$$

This follows pointwise on the Fourier side before compression. Consequently the conditional kernel on $Q$ after any observations in the central layer dominates $(1-\delta)B_0$, and its complement dominates $(1-\delta)(I-B_0)$. In fact, for the first bound, impose occupations first. The Schur complement on $Q$ is a minimum of quadratic forms over the occupied coordinates, so the lower bound on $Q$ survives. Subsequent vacancies increase the kernel. For the complementary bound interchange the two states.

Order the cells of $D$. At a given cell $i$ suppose the statuses on $F$ consisting of $J$ and all earlier cells of $D$ have been given. Let $P$ be the diagonal indicator of the vacant cells in $F$. For a possible pattern put

$$
 r=e_i-E_F(A_F-P)^{-1}A_{Fi},\qquad p=(Ar)_i .
$$

Here $E_F$ embeds these coordinates in the central layer. The signed determinant of $A_F-P$ is the pattern probability by inclusion-exclusion. By the same block determinant with additional unobserved indices, the remaining kernel is the Schur complement of $A_F-P$. Thus $p$ is the conditional probability of occupation and the conditional cross column at $i$ on $Q$ is $w=\widetilde K_{Q,\text{central}}r$, with $r$ regarded as a combination of normalized cell indicators. In particular $(Ar)_F=P r_F$. Since the compression of $Kr$ to the central cells is $Ar$,

$$
 \langle r,K(I-K)r\rangle
 \le p+\|P r_F\|^2-p^2-\|P r_F\|^2=p(1-p).
$$

This uses the uncompressed operator $K(I-K)$, not the product of two separate compressions.

The only cross blocks from layer zero go to layers $\pm1$, each equal to $\delta K(I-K)/2$ before compression. For any test vector $z$ on $Q$, write $z_\pm$ for its components on those layers, extended by zero. Cauchy–Schwarz gives

$$
 |\langle z,w\rangle|^2\le \tfrac12\delta^2 p(1-p)
           \sum_{\pm}\langle z_\pm,K(I-K)z_\pm\rangle .
$$

Thus for $0<p<1$ the two kernels $B^0,B^1$ on $Q$ after observing $i$ have difference

$$
 \Delta=B^0-B^1=\frac{ww^*}{p(1-p)}
 \ \le\ \tfrac12\delta^2 B_0,\quad
 \Delta\ \le\ \tfrac12\delta^2(I-B_0).
$$

The kernel before observing $i$ is $B=(1-p)B^0+pB^1$. Put $c=\delta^2/[2(1-\delta)]\le\delta^2$. Both $B\pm\Delta/c$ are positive contractions by the preceding relative bounds.

Let $P_0,P_1,P_{\ast}$ denote the respective laws on $Q$ for $B^0,B^1,B$. Each pattern probability is affine along $B+t\Delta$, since a rank-one perturbation makes every inclusion determinant affine. Hence $P_{\ast}=(1-p)P_0+pP_1$ and nonnegativity at $t=\pm1/c$ gives

$$
 |P_0(y)-P_1(y)|\le c P_{\ast}(y)
$$

for every pattern $y$. The mutual information between the status of $i$ and $X_Q$, at this fixed history, is at most

$$
 p(1-p)\sum_{y:P_{\ast}(y)>0}\frac{(P_0(y)-P_1(y))^2}{P_{\ast}(y)}
 \ \le\ \delta^4 p(1-p).
$$

Indeed the information is the weighted sum of the two relative entropies against $P_{\ast}$, bounded by their chi-squared divergences by $\log x\le x-1$. A deterministic status contributes zero.

Average over histories and sum over $i$. The entropy chain rule bounds $I(X_D;X_Q\mid X_J)$ by $\delta^4\mathbb E N_D$. The same bound holds with $V$ in place of $X_D$. For binary probabilities $u,v$ the relative entropy is at least $2(u-v)^2$, by the second derivative in $u$. Applying this to the posterior and prior of $V$ gives

$$
 R_{\widetilde K}(D\mid J)-R_{\widetilde K}(D\mid J\cup Q)
 \le\tfrac12\delta^4\mathbb E N_D.
$$

This last inequality passes to the continuum by Lemma 2. The central layer alone has exactly the original law. Exhaust both the rest of this layer and the other layers to conclude. ∎

## 5. Unfolding and the projection limit

**Lemma 6.** Let $g$ and $\delta$ be as in Lemma 5 and let

$$
 g^{(m)}(\xi)=g(\xi)+\delta g(\xi)(1-g(\xi))\cos(2\pi m\xi_1).
$$

Then $R_{K_{g^{(m)}}}(D)\to R_{\widetilde K}(D)$ as the integer $m$ tends to infinity.

*Proof.* Both multipliers have a common upper bound $a'=1-(1-\delta)(1-a)<1$. On each fixed window $H=D\cup J$ in the layered space the map

$$
 (x,j)\longmapsto x+m j e_1
$$

is measure-preserving and injective for large $m$, and fixes $D$. Under this identification the kernels of $K_{g^{(m)}}$ and of its square converge uniformly on $H\times H$ to the kernels of $\widetilde K$ and its square. In fact, expand $\widetilde g^s$, $s=1,2$, in the finitely many harmonics $e^{2\pi i k\theta}$ with coefficients $b_k(\xi)$ in $L^1$. The kernel at the two unfolded sites for $(x,j),(y,l)$ is

$$
 \sum_k \check b_k(x-y+m(j-l+k)e_1).
$$

Only the term $k=l-j$ survives by the Riemann–Lebesgue lemma, uniformly for bounded $x-y$. This is precisely the layered kernel, including when the coefficient is zero.

The risk conditioned on the unfolded $J$ converges by Lemma 2, and its total covariance with the unseen region converges by Lemma 4. By Lemma 3 the difference between the risk with this observation and the full exterior risk is bounded by $(1-a')^{-2}$ times that total covariance. Exhausting the layered exterior by $J$ proves the assertion. Here $g,\delta$ remain fixed until the limit in $m$ has been taken. ∎

*Proof of Theorem 1.* The initial process for $g_1$ can be obtained from the process for $\mathbf{1}_C$ by independent retention with probability $1/2$, as is seen from the correlation determinants. Let $M$ be the unthinned count in $D$. Then $\mathbb E M=1$ and $\mathbb E M^2\le2$ by the two-point formula. Thus $\Pr(M\ge1)\ge1/2$ by Cauchy–Schwarz and $\Pr(M\ge4)\le1/4$. Even if given the whole unthinned configuration and the exterior retention decisions, the conditional probability of a hole in $D$ is $2^{-M}$. Consequently

$$
 R_{K_{g_1}}(D)\ge\mathbb E[2^{-M}(1-2^{-M})]\ge7/256 .
$$

At each stage $g_n$ is a trigonometric polynomial on $C$, zero off $C$, and takes values in $[0,a_n]$ for some $a_n<1$. Choose $m_n$ larger than four times the current maximal absolute first-coordinate frequency, and large enough that Lemmas 5 and 6 give

$$
 R_{K_{g_{n+1}}}(D)\ge R_{K_{g_n}}(D)
           -\tfrac14\delta_n^4-2^{-n-8}.
$$

Indeed the intensity stays $1/2$, since the increment integrates to zero on $C$. The frequency condition also makes each increment orthogonal in $L^2(C)$ to all earlier polynomials and yields

$$
 \|g_{n+1}\|_2^2-\|g_n\|_2^2
 =\tfrac12\delta_n^2\int_C g_n^2(1-g_n)^2 .
$$

These identities follow by expanding the cosine and its square; the frequency bound increases at every step. Since the squared norms are bounded, the orthogonal increments give an $L^2$ limit $g$ in $[0,1]$, supported on $C$. Now $\int_C g_n(1-g_n)=1/2-\|g_n\|_2^2$ decreases to zero: a positive limit would make the sum of the increments of squared norms infinite by Cauchy–Schwarz and $\sum_n\delta_n^2=\infty$. Hence $g=\mathbf{1}_S$ almost everywhere for a Borel set $S$ of measure $1/2$.

Finally the $L^1$ convergence of the multipliers gives uniform convergence of the correlation kernels. For every fixed exterior window $J$, Lemma 2 therefore gives

$$
 R_{K_g}(D\mid J)=\lim_n R_{K_{g_n}}(D\mid J)
 \ge \frac7{256}-\sum_{n\ge1}\left(\frac{\delta_n^4}4+2^{-n-8}\right)
 >\frac1{64},
$$

using $\sum_{n\ge1} n^{-2}<2$. The lower bound is independent of $J$. Exhausting the exterior proves the theorem without a spectral gap at the limit. ∎

**AI usage.** OpenAI Dot developed the argument and drafted this note.

## References

- **GK.** S. Ghosh and M. Krishnapur. [Rigidity hierarchy in random point fields: random polynomials and determinantal processes](https://arxiv.org/pdf/1510.08814v1#page=8). arXiv:1510.08814 (2015), p. 8; see also [the revised version](https://arxiv.org/pdf/1510.08814v2#page=8), p. 8.

- **LQW.** Z. Lin, Y. Qiu and K. Wang. [Number rigid determinantal point processes induced by generalized Cantor sets](https://arxiv.org/pdf/2407.14168). arXiv:2407.14168 (2024).

- **BDQ.** A. I. Bufetov, Y. Dabrowski and Y. Qiu. [Linear rigidity of stationary stochastic processes](https://arxiv.org/pdf/1507.00670#page=13). arXiv:1507.00670, Proposition 4.4.

- **Sos.** A. Soshnikov. [Determinantal random point fields](https://arxiv.org/pdf/math/0002099#page=13). arXiv:math/0002099, Theorem 3.
