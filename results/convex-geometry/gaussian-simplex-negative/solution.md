# Gaussian Simplex Stability at Small Negative Correlations

Alexey Kravatskiy · [OpenSmallProblems](https://opensmallproblems.github.io/) · 14 December 2026

## Abstract

Which partition makes two negatively correlated Gaussian vectors least likely to fall in the same cell? For every fixed $k\ge3$ and all sufficiently small negative correlations, we show that the regular simplex minimizes this probability among all measurable $k$-partitions of $\mathbb{R}^d$ for $d\ge k-1$. We do not prescribe the cell masses. The excess probability controls both their squared deviation from balance and the squared distance to the nearest simplex partition multiplied by the absolute correlation. The constants depend only on $k$. We adapt van Rijn's argument for positive correlations, using a weighted estimate in the Gaussian tails and a dual bound on the interfaces to allow unequal cell masses.

## 1. Statement and background

Write $\gamma_d$ for standard Gaussian measure and $T_\rho f(X)=\mathbb{E}_Y f(\rho X+\sqrt{1-\rho^2}\,Y)$, with $Y$ standard Gaussian independent of $X$. For a measurable $k$-partition $A$ of $\mathbb{R}^d$ put

$$
S_\rho(A)=\sum_i\langle \mathbf{1}_{A_i},T_\rho\mathbf{1}_{A_i}\rangle_{L^2(\gamma_d)},
 \qquad \delta_i=\gamma_d(A_i)-1/k.
$$

Thus $S_\rho(A)$ is the agreement probability for jointly Gaussian vectors with standard Gaussian marginals and cross-covariance $\rho I_d$. We call $A$ balanced if $\delta=0$. Let $E=\mathbf{1}^\perp\subset\mathbb{R}^k$, $n=k-1$, and $P$ be orthogonal projection onto $E$. In $\mathbb{R}^d=E\oplus\mathbb{R}^{d-n}$ write $X=(x,z)$ and $T_i=\{X:x_i=\max_j x_j\}$, ignoring null sets. Use $\mathcal T$ for the orbit of this partition under orthogonal transformations and $D(A)=\inf_{U\in\mathcal T}\sum_i\gamma_d(A_i\triangle U_i)$. Here $\mathbf{1}$ is the all-ones vector. The orbit includes all label permutations. Vector norms are Euclidean, matrix norms Frobenius.

**Theorem 1.** For every fixed $k\ge3$ there exist $c_k,r_k>0$ such that for all $d\ge k-1$, all $0<r\le r_k$, and every measurable $k$-partition $A$,

$$
S_{-r}(A)-S_{-r}(T)\ \ge\ \tfrac12\lVert \delta\rVert^2+c_k r D(A)^2 .
$$

In particular, the minimum is attained only by the simplex orbit modulo null sets.

This proves the near-zero case of the negative branch of the standard simplex conjecture of Isaksson and Mossel [1, Conj. 1.4(ii)]. It gives no explicit value for $r_k$. For $k=3$ Heilman [2, Thm. 7.1] already obtains the qualitative minimum on $[-1/2,0)$. Van Rijn [6, Thm. 1.1] proves dimension-free quantitative stability at small *positive* correlations for equal cell masses. We use his moment alignment, facet covariance bound and separation of active and transverse Hermite degrees. For negative correlation the difference between two conditional cell probabilities can be exponentially small far from the origin, even away from their common interface. Moreover, one cannot impose balance at the outset. In fact the sum of squared first moments over unrestricted partitions is maximized by three $120^\circ$ sectors with any remaining cells empty, not by the $k$-simplex for $k>3$; see Heilman [3, Thm. 1.1 and Rem. 1.2].

We first show that a competing partition must approach a simplex as the correlation tends to zero. Locally, we control the higher Hermite degrees by the exact cost of moving mass between cells. The corresponding first-degree estimate retains a term proportional to $\lVert \delta\rVert$, which the zeroth degree absorbs.

## 2. Localization and alignment

Let $B=B_A$ be the matrix with rows $\int_{A_i}X\,d\gamma_d(X)$. The next lemma combines Zhang's first-moment theorem [7] with the compactness argument of van Rijn [6, Prop. 2.1]. We include the derivation from the Gaussian multi-bubble theorem, so no result from either preprint is needed as an assumption.

**Lemma 2.** Write $F=\lVert B_T\rVert^2$. If $A$ is balanced, $\lVert B\rVert^2\le F$. For balanced partitions in possibly varying dimensions $d\ge n$, $\lVert B\rVert^2\to F$ implies $\min_{U\in\mathcal T}\lVert B-B_U\rVert\to0$.

*Proof.* For $Q\succeq0$ supported on $E$ let $C(Q)=\inf_{\lambda\in E}\mathbb{E}\max_i(Y_i-\lambda_i)$ with $Y\sim N(0,Q)$. This value is continuous by coupling via $Q^{1/2}$, and scales with the square root of $Q$. Let $Q_*=P/n$. By symmetry $\lambda=0$ minimizes at $Q_*$; by symmetry also $B_T=(aP,0)$, $a>0$, in the convention of extending maps on $E$ by zero on $\mathbf{1}$. Taking the expectation of the winning coordinate gives $C(Q_*)=\sqrt n\,a=\sqrt F$.

Suppose first $Q=MM^\top$ is positive on $E$ with $M:E\to E$ invertible. A minimizing $\lambda$ exists since the objective is at least $-\min_i\lambda_i$. Ties have measure zero, so the derivative in $\lambda$ shows that the winners of $(Mx)_i-\lambda_i$ have equal masses. The minimizing $\lambda$ is unique: using either balanced assignment at both price vectors forces agreement almost everywhere by optimality. Every pair can tie strictly above all other labels because $M$ is onto, so a change in any price difference would change the winners on an open set. Coercivity and uniqueness also give continuous dependence on $M$.

Write $a_{ij}$ for the Gaussian surface measure of each winning interface, $l_{ij}$ for the distance between rows $i,j$ of $M$, and $L$ for the Laplacian with edge weights $a_{ij}/l_{ij}$. Gaussian integration by parts on these polyhedral cells gives their moment matrix $LM$. Thus

$$
C(Q)=\operatorname{tr}(LQ)=\sum_{i<j}a_{ij}l_{ij},\qquad
 dC(Q)[V]=\tfrac12\operatorname{tr}(LV).
$$

For the derivative in a symmetric direction $V=PVP$, vary $M$ to $M(I+tM^{-1}VM^{-\top})^{1/2}$ on $E$. Differentiating the maximum at its almost surely unique winner yields the stated derivative, by sandwiching the price minimum between evaluations at the two endpoint prices and using their continuity. Indeed the derivative at fixed prices is $\langle LM,M'(0)\rangle=\operatorname{tr}(LV)/2$ at the minimizing prices, where the matrix inner product is Frobenius.

At $Q_*$ the total interface area is $\sqrt{nF/2}$ since all row distances are $\sqrt{2/n}$. For any centered trace-one $Q$ set $G(s)=C(Q+sQ_*)^2$, $s>0$. Cauchy–Schwarz and the Gaussian multi-bubble theorem [4, Thm. 1.1] applied to the balanced winners give

$$
G'(s)=C(Q+sQ_*)\operatorname{tr}(L)/n
 \ \ge\ 2\Big(\sum_{i<j}a_{ij}\Big)^2/n\ \ge\ F .
$$

The first inequality is strict if $Q\ne Q_*$: all interfaces have positive area, and equal pair distances would force the centered Gram matrix $Q+sQ_*$ to be a multiple of $P$ by double centering. At $Q_*$, symmetry gives $L_*=\sqrt F\,P$, so differentiating there gives $G(s)=sF+F+o(1)$ at infinity. Hence $C(Q)^2\le F$ with equality only at $Q_*$, even for singular $Q$ by comparing from $s=0$.

Finally the balanced labels of $A$ give $\lVert B\rVert^2\le C(BB^\top)$ by evaluating the maximum at those labels. For $B\ne0$ this yields $\lVert B\rVert\le C(BB^\top/\lVert B\rVert^2)$. Compactness in the fixed space $E$ forces $BB^\top\to FQ_*$ near equality. The singular value decomposition now gives the claimed distance: every matrix with Gram matrix $FQ_*$ is a simplex moment matrix, and the $n$ singular values on $E$ tend to $a$. ∎

Choose $T$ with $\lVert B-B_T\rVert$ minimal and rotate coordinates accordingly. Then

$$
B-B_T=(K,0),\qquad K^\top=K,\quad K=PKP . \tag{1}
$$

Indeed differentiation along rotations mixing $E$ with its orthogonal complement gives a zero transverse block. Rotations within $E$ give orthogonality to skew matrices, and the row sum vanishes. Using the standard basis vectors $e_i$ of $\mathbb{R}^k$, define $p_{ij}=e_i-e_j$, $N_{ij}=p_{ij}/\sqrt2$. Write $\ell=\sqrt2a$ for the distance between two simplex moments.

## 3. Weighted scores and the Hermite error

Put $b_i=\mathbf{1}_{A_i}-\mathbf{1}_{T_i}$ and $h_{ij}=\mathbf{1}_{T_i\cap A_j}$ for $i\ne j$. On $T_i$ define

$$
g_{ij}(x)=r^{-1}T_{-r}(\mathbf{1}_{T_j}-\mathbf{1}_{T_i})(x),\qquad
 s^2=\sum_{i\ne j}\int h_{ij}(X)g_{ij}(x)\,d\gamma_d(X).
$$

The scores depend only on $x$. Below $0<r\le r_*=1/16$, and the constants may depend on $k$ but not on $d$.

**Lemma 3.** For $t=N_{ij}\cdot x\ge0$ on $T_i$,

$$
c e^{-|x|^2/16}\min(t,1)\le g_{ij}(x)\le C |x|.
$$

On compact subsets, $g_{ij}(x)/t\to\ell$ uniformly as $r\to0$, with the quotient extended by continuity on $t=0$.

*Proof.* Set $\sigma=\sqrt{1-r^2}$, $m=-rx/\sigma$. Reflect across $N_{ij}^\perp$ and use that $T_i,T_j$ are cones. With $\phi_n$ the Gaussian density in $E$ we get

$$
r g_{ij}(x)=\int_{T_j}\phi_n(y-m)
   \big(1-\exp(-2rt\,(-N_{ij}\cdot y)/\sigma)\big)\,dy .
$$

Here and below $T_j$ in active integrals denotes its section in $E$. On a fixed bounded ball inside $T_j$ with $-N_{ij}\cdot y\ge b>0$, the density is at least $c e^{-|m|^2}$ and the bracket is at least $c\min(rt,1)$. This gives the lower bound. The upper bound follows from the $L^1$ Lipschitz estimate for translations of $\phi_n$ since the two cells have equal mass. Differentiating the translated densities gives $\nabla g_{ij}\to\ell N_{ij}$ uniformly on compact sets. The difference vanishes on the entire tie plane, so integrating the normal derivative proves the quotient limit. ∎

**Lemma 4.** There is a constant $C_k$ with $\sum_i\gamma_d(A_i\triangle T_i)\le C_k s$ and

$$
S_{-r}(A)-S_{-r}(T)
 =\lVert \delta\rVert^2+2rs^2-r\lVert K\rVert^2+R,\qquad |R|\le C_k r^2s^2 . \tag{2}
$$

*Proof.* Use $w(x)=\exp(|x|^2/16)$. In each fixed transverse slice, for $h=h_{ij}(\cdot,z)$ we have

$$
\left(\int_E wh\,d\gamma_n\right)^2\le C\int_E g_{ij}h\,d\gamma_n . \tag{3}
$$

For $t\ge1$ use Cauchy–Schwarz and $w^2/g_{ij}\le C e^{3|x|^2/16}$ on the support. For $0\le t<1$ write $x=y+tN_{ij}$, $y\perp N_{ij}$, and $m(y)=\int_0^1 h(y+tN_{ij})\phi_1(t)\,dt$. A density bounded by $\kappa=\phi_1(0)$ on the positive half-line has first moment at least its mass squared divided by $2\kappa$, by filling the interval nearest zero first. Hence $m(y)^2\le 2\kappa\int_0^1 th(y+tN_{ij})\phi_1(t)\,dt$. The square on the left of (3) restricted to this strip is bounded by

$$
C\Big(\int e^{3|y|^2/16}\,d\gamma_{n-1}(y)\Big)
   \int e^{-|y|^2/16}m(y)^2\,d\gamma_{n-1}(y),
$$

which suffices by Lemma 3. Since $\sum_i|b_i|=2\sum_{i\ne j}h_{ij}$, summing (3) and averaging in $z$ gives $\sum_i\int (\int w|b_i|\,d\gamma_n)^2d\gamma_{d-n}\le Cs^2$, and thus the distance bound.

The cross term in the exact expansion of the agreement probability is $2rs^2$. In the quadratic term $\sum_i\langle b_i,T_{-r}b_i\rangle$, degrees zero and one contribute $\lVert \delta\rVert^2$ and $-r\lVert K\rVert^2$ by (1). Write $\Pi_m$ for projection onto total Hermite degree $m$. Applying $T_\rho$ to $\exp(u\cdot X-|u|^2/2)$ replaces $u$ by $\rho u$ in the same expression. Thus $T_\rho\Pi_m=\rho^m\Pi_m$, and

$$
|R|\le\sum_i\sum_{m\ge2}r^m\lVert \Pi_m b_i\rVert_2^2
 \le(r/r_*)^2\sum_i\langle b_i,T_{r_*}b_i\rangle
 \le(r/r_*)^2\sum_i\langle b_i,(T^{E}_{r_*}\otimes I)b_i\rangle.
$$

The last step replaces each transverse eigenvalue by $1$. The active kernel relative to $\gamma_n$ is

$$
(1-r_*^2)^{-n/2}\exp\!\left(
 \frac{2r_* x\cdot y-r_*^2(|x|^2+|y|^2)}{2(1-r_*^2)}
 \right)\le C_k w(x)w(y).
$$

The slice estimate bounds the last sum by $C_k s^2$, also when there are no transverse coordinates. ∎

## 4. A dual bound at the interfaces

Let $W_{ij}=N_{ij}^\perp\cap E$, $F_{ij}=T_i\cap T_j\cap E$ and $d\nu_{ij}=\kappa\,d\gamma_{W_{ij}}$. The common Gaussian area $v=\nu_{ij}(F_{ij})$ satisfies $kv=\ell$, by applying Gaussian integration by parts on $T_i$ and summing the inward normals $N_{ij}$. By permutation symmetry the conditional mean on $F_{ij}$ is $\alpha P(e_i+e_j)$ for a common $\alpha$.

**Lemma 5.** As $s,r\to0$ with $s>0$,

$$
\lVert K\rVert\le\big(\sqrt{2-2/k}+o(1)\big)s+|\alpha|\lVert \delta\rVert .
$$

All constants and limits are uniform in $d$.

*Proof.* It suffices to consider $K\ne0$. Write $H=K/\lVert K\rVert$ and define

$$
f_{ij}(x)=(e_j-e_i)^\top H x-\alpha(H_{jj}-H_{ii}).
$$

This has zero conditional mean on $F_{ij}$, since $H$ is symmetric. The covariance of a standard Gaussian conditioned to a convex subset of a plane is bounded by the identity on that plane: its log moment generating function differs from $|u|^2/2$ by a concave function, by Prékopa's theorem [5, Thm. 6] applied to the Gaussian measure of the translated subset. Therefore

$$
\sum_{i<j}\int_{F_{ij}} f_{ij}^2\,d\nu_{ij}
 \le v\sum_{i<j}\lVert \operatorname{proj}_{W_{ij}}Hp_{ij}\rVert^2
 \le v(k-1). \tag{4}
$$

Indeed the unprojected sum is $k$ since $\sum_{i<j}p_{ij}p_{ij}^\top=kP$. Twice the loss from projection is

$$
\sum_{i<j}(H_{ii}+H_{jj}-2H_{ij})^2
 = k\sum_i H_{ii}^2+(\operatorname{tr} H)^2+2\lVert H\rVert^2\ge2 ,
$$

by expanding and using $H\mathbf{1}=0$. This is the centered facet estimate behind [6, Lemma 3.1].

We claim that as $r\to0$ and $\lambda\to\infty$ jointly,

$$
\lambda\sum_{i\ne j}\int_{T_i}(f_{ij}-\lambda g_{ij})_+\,d\gamma_n
 =\frac{1}{2\ell}\sum_{i<j}\int_{F_{ij}}f_{ij}^2\,d\nu_{ij}+o(1). \tag{5}
$$

Uniformity in $H$ follows by taking convergent subsequences of unit symmetric matrices on $E$. On $t\ge1$ the integrand including $\lambda$ tends to zero and is bounded by $f_{ij}^2/(4g_{ij})\le C(1+|x|)^2e^{|x|^2/16}$. For $0\le t<1$ put $x=y+(u/\lambda)N_{ij}$, so that $\lambda\,dt=du$. The positive part is at most $C(1+|y|)$ and can be nonzero only for $u\le C(1+|y|)e^{|y|^2/16}$ by Lemma 3. This gives an integrable majorant with respect to $d\gamma_{W_{ij}}(y)\,du$. Except at multiple ties, a null set on the plane, $\mathbf{1}_{T_i}(x)$ tends to $\mathbf{1}_{F_{ij}}(y)$. The normal density tends to $\kappa$ and $\lambda g_{ij}\to\ell u$ on the contributing facet. Integrating $(f_{ij}(y)-\ell u)_+$ over $u\ge0$ gives $(f_{ij}(y)_+)^2/(2\ell)$. The reverse orientation supplies the negative part squared. This proves (5).

The offsets in $f_{ij}$ retain the exact effect of unequal masses:

$$
\sum_{i\ne j}\int h_{ij} f_{ij}\,d\gamma_d
 = \langle H,K\rangle-\alpha\langle \operatorname{diag} H,\delta\rangle
 =\lVert K\rVert-\alpha\langle \operatorname{diag} H,\delta\rangle.
$$

Since $0\le h_{ij}\le1$, (4)–(5) imply $\lVert K\rVert\le|\alpha|\lVert \delta\rVert+\lambda s^2+(C_0+o(1))/\lambda$ with $C_0=(1-1/k)/2$. Taking $\lambda=\sqrt{C_0}/s$ proves the bound. ∎

## 5. Proof of Theorem 1

For sufficiently small $r,s>0$, Lemma 5 and Young's inequality give $\lVert K\rVert^2\le(2-1/k)s^2+C_k\lVert \delta\rVert^2$. Substitution into (2), decreasing the thresholds if needed, gives

$$
S_{-r}(A)-S_{-r}(T)\ge\tfrac34\lVert \delta\rVert^2+\tfrac{r}{2k}s^2 . \tag{6}
$$

If $s=0$, the distance bound in Lemma 4 already gives $A=T$ almost everywhere. In particular no lower bound on the size of the imbalance relative to $r$ or $s$ is needed.

If the theorem were false, there would exist $r_j\downarrow0$, dimensions $d_j\ge n$, and partitions (indices suppressed) with

$$
S_{-r_j}(A)-S_{-r_j}(T)<\tfrac12\lVert \delta\rVert^2+j^{-1} r_j D(A)^2 .
$$

The full Hermite expansion, now using only $\sum_i\lVert \mathbf{1}_{A_i}\rVert_2^2=1$, gives

$$
S_{-r}(A)-S_{-r}(T)=\lVert \delta\rVert^2+r(F-\lVert B\rVert^2)+R',
 \qquad |R'|\le2r^2 .
$$

As $D(A)\le2$ and $\lVert B\rVert^2\le1$, we have $\lVert \delta\rVert=O(\sqrt{r_j})$ and $\lVert B\rVert^2\ge F-o(1)$. Change labels on mass $\tfrac12\sum_i|\delta_i|$ to obtain a balanced $A'$ using nonatomicity. First-degree orthogonal projection gives $\lVert B-B_{A'}\rVert^2\le\sum_i\gamma_d(A_i\triangle A_i')=o(1)$. Thus Lemma 2 applied only to $A'$ yields $\lVert B-B_T\rVert\to0$ for the chosen nearest moment matrix.

To pass to the actual labels, observe that $\sum_{i\ne j}\int h_{ij}(X)N_{ij}\cdot x\,d\gamma_d =\langle B_T,B_T-B\rangle/\ell\to0$. For any $\eta>0$, the mass of changes is at most this quantity divided by $\eta$ plus the probability of some $|N_{ij}\cdot x|\le\eta$, which is $O_k(\eta)$. Thus the mass tends to zero. Lemma 3 and Cauchy–Schwarz give $s\to0$ because $\mathbb{E}|x|^2=k-1$ in every dimension. Equation (6) and Lemma 4 contradict the strict inequality for large $j$. Finally the simplex orbit is compact in label distance in each fixed dimension, by compactness of the orthogonal group and nullity of tie planes. Its distance vanishes exactly on the orbit. ∎

## AI Usage

OpenAI Dot developed the argument and drafted this note as part of OpenSmallProblems, adapting the positive-correlation method of Roy van Rijn.

## References

1. M. Isaksson and E. Mossel. [Maximally stable Gaussian partitions with discrete applications](https://arxiv.org/pdf/0903.3362). Israel J. Math. 189 (2012), 347–396.

2. S. Heilman. [Sharp hardness for MAX-3-CUT and quantum MAX-CUT](https://arxiv.org/abs/2608.00333). arXiv:2608.00333 (2026).

3. S. Heilman. [On the propeller conjecture](https://arxiv.org/abs/2610.32158). arXiv:2610.32158 (2026).

4. E. Milman and J. Neeman. [The Gaussian double-bubble and multi-bubble conjectures](https://annals.math.princeton.edu/2022/195-1/p02). Ann. of Math. 195 (2022), 89–206.

5. A. Prékopa. [On logarithmic concave measures and functions](https://rutcor.rutgers.edu/Prekopa/pdf/SCIENT2.pdf). Acta Sci. Math. (Szeged) 34 (1973), 335–343.

6. R. van Rijn. [Quantitative Gaussian simplex stability at small positive correlations](https://hexagonmath.org/pdf/2611.01281v1). Hexagon 2611.01281v1 (2026).

7. Y. Zhang. [Equal Gaussian cells: the sharp simplex first-moment theorem](https://doi.org/10.5281/zenodo.23250730). Zenodo, v2.0 (2026), cited via [6], Sect. 2 and reference 9.
