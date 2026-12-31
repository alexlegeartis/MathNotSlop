# Invariant measures approximate the Assouad dimension of planar carpets (2022)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract
For a planar diagonal self-affine carpet satisfying the very strong separation of principal projections condition, the infimum of the Assouad dimensions of fully supported ergodic invariant measures equals the Assouad dimension of the carpet. In particular, the strictly positive dimension gap that can occur for Bernoulli measures on the original alphabet disappears upon allowing invariant measures. We construct measures by averaging the phases of Bernoulli laws on blocks of length $k$. The excess in dimension is at most $2\log 5/(k(-\log\lambda_*))$, where $\lambda_*$ is the largest coordinate contraction ratio. The construction uses simultaneous marginal and conditional probability bounds and does not require the infimum to be attained.


## Original question

Fraser and Kolossváry (2023) established that the Assouad dimensions of all Bernoulli measures for a fixed planar Barański system can exceed the Assouad dimension of its attractor by a strictly positive constant. Their Question 2.9 asks whether the sharp variational identity can instead be obtained using invariant measures. This question appears in [the original March 2022 preprint, p. 8](https://arxiv.org/pdf/2203.11247v1#page=8), in the revised August 2022 version, and on [p. 2982 of the published article](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/F46F1322EEC5AF8A663534E50B1B2168/S0143385722000645a.pdf/assouad_dimension_of_selfaffine_measures_on_sponges.pdf#page=9). We answer that question for the full planar separated model in which it was posed.

The defining maps are
$$
 f_i(x,y)=(a_i x+u_i,b_i y+v_i),
 \qquad 0<a_i,b_i<1,
$$
with images in the unit square. We assume the very strong separation of principal projections condition (SPPC) of Definition 2.1 of Fraser–Kolossváry (2023), and the coordinate-distinguishability convention (2.1) there. In particular, distinct full first-level rectangles are disjoint, including their boundaries. The attractor is denoted by $F$, and $\lambda_*=\max_i\{a_i,b_i\}<1$. Write $S$ for the left shift on the original one-sided coding space and $\pi$ for its coding homeomorphism onto $F$. A measure on $F$ is invariant when its pullback by $\pi$ is $S$-invariant. This is dynamical invariance, rather than the Hutchinson equation for a fixed one-step probability vector.

**Theorem.**
Let $F$ be a planar carpet as above, and $D=\dim_{\mathrm A}F$. For every integer $k\geq1$ there is a fully supported ergodic invariant probability $\nu_k$ on $F$ such that
$$
 D\leq\dim_{\mathrm A}\nu_k
 \leq D+\frac{2\log5}{k(-\log\lambda_*)}.
\tag{1}
$$
Consequently the infimum of $\dim_{\mathrm A}\nu$ over fully supported invariant probabilities, and also over fully supported ergodic invariant probabilities, is $D$.


## Dimension formulas and block maps

We use two existing dimension formulas. First, if the coordinate contractions are consistently ordered (all $a_i\ge b_i$, or all $a_i\le b_i$), the coordinatewise natural Bernoulli measure already achieves $D$, by Fraser's set formula (Fraser (2014), Theorem 2.12) and the measure formula in (Fraser–Kolossváry (2023), Theorem 2.5); see also (Howroyd (2019)). The same Bernoulli law can be viewed as an i.i.d. law on blocks of any length. Hence it suffices to treat the mixed case, with both strict inequalities represented among the maps.

Repeating a single map with each strict inequality shows that both coordinate orders occur among the approximate-cube orders of Fraser–Kolossváry (2023). The very strong SPPC therefore implies that the distinct horizontal projected maps have disjoint closed intervals, and similarly for the distinct vertical projected maps. Let $C$ and $R$ index these horizontal and vertical map classes, respectively. Their contraction ratios are $a_c,b_r$, and the original alphabet is identified with a set $E\subseteq C\times R$ of used pairs. There is no repeated pair because the maps themselves are distinct, and every class occurs.

Let $s_x,s_y,t_c,t'_r$ be the similarity exponents determined by
$$
 \sum_{c\in C} a_c^{s_x}=1,\qquad
 \sum_{r\in R} b_r^{s_y}=1,
\tag{2}
$$
$$
 \sum_{r:(c,r)\in E} b_r^{t_c}=1,\qquad
 \sum_{c:(c,r)\in E} a_c^{t'_r}=1.
\tag{3}
$$
An index set consisting of one map has exponent zero. Set $t_x=\max_c t_c$, $t_y=\max_r t'_r$. Fraser's mixed-carpet formula gives
$$
 D=\max\{s_x+t_x, s_y+t_y\}.
\tag{4}
$$
Indeed, the projection dimensions are those in (2), and the vertical slice through the fixed point of $f_{c,r}$ is coded precisely by sequences whose horizontal class is constantly $c$, by separation of the horizontal maps. Its dimension is $t_c$ by vertical separation. The horizontal slice is analogous. Thus the projection-plus-maximal-fixed-point-slice formula of Fraser (2014, Theorem 2.12) has the form (4).

For a positive probability vector $p$ on $E$, denote its marginals by $p_X,p_Y$. Theorem 2.5 and Lemma 3.2 of (Fraser–Kolossváry (2023)), with (2.9)–(2.10) there, give
$$
 \dim_{\mathrm A}\nu_p=\max\{S_x(p),S_y(p)\},
\tag{5}
$$
where
$$
 \begin{split}
 S_x(p)&=\max_c\frac{\log p_X(c)}{\log a_c}
 +\max_{(c,r)\in E}\frac{\log(p(c,r)/p_X(c))}{\log b_r},\\
 S_y(p)&=\max_r\frac{\log p_Y(r)}{\log b_r}
 +\max_{(c,r)\in E}\frac{\log(p(c,r)/p_Y(r))}{\log a_c}.
 \end{split}
\tag{6}
$$
Here $\nu_p$ denotes the Bernoulli self-affine measure for those maps.

Fix $k\geq1$. The IFS of all length-$k$ compositions has the same attractor. Its projected classes and used pairs are
$$
 C_k=C^k,\quad R_k=R^k,\quad
 E_k=\{(c_1\cdots c_k,r_1\cdots r_k):(c_i,r_i)\in E
  \text{for every }i\}.
\tag{7}
$$
For a block $c$, put $a_c=\prod_i a_{c_i}$, and likewise $b_r=\prod_i b_{r_i}$. Words in projected classes that agree give identical projected compositions. Words that differ give disjoint closed intervals, as can be seen at the first differing entry after their common initial composition. The corresponding argument for full rectangles proves their separation. Repetition of the original symbols witnessing each strict inequality proves that the blocked system is still mixed. Thus (5)–(6) apply to the blocked system with its block ratios and block marginals, and no new dimension formula is required.

## Simultaneous probability constraints

Fix $\delta>0$, and put
$$
 u=s_x+\delta,\quad v=s_y+\delta,\quad T=D+2\delta,\quad
 \rho=\lambda_*^\delta.
\tag{8}
$$
By (4), $T-u\ge t_x+\delta$, $T-v\ge t_y+\delta$.
We seek a positive normalized probability $p$ on $E_k$ satisfying
$$
 \begin{split}
 p_X(c)&\ge a_c^u, &p_Y(r)&\ge b_r^v,\\
 p(c,r)&\ge p_X(c)b_r^{T-u},&
 p(c,r)&\ge p_Y(r)a_c^{T-v}.
 \end{split}
\tag{9}
$$
The constraints are simultaneous: an increase in a marginal also increases the corresponding required conditional mass.

From (2) we have
$$
 \sum_{c\in C_k} a_c^u
 =\left(\sum_{c\in C}a_c^{s_x+\delta}\right)^k
 \le\rho^k,\qquad \sum_{r\in R_k}b_r^v\le\rho^k.
\tag{10}
$$
By (3), for each one-letter $c$,
$\sum_{r:(c,r)\in E} b_r^{T-u}
 \le\sum_{r:(c,r)\in E}b_r^{t_c+\delta}\le\rho$.
The product description (7) consequently yields
$$
 \sum_{r:(c,r)\in E_k}b_r^{T-u}\le\rho^k
 \quad(c\in C_k),\qquad
 \sum_{c:(c,r)\in E_k}a_c^{T-v}\le\rho^k
 \quad(r\in R_k).
\tag{11}
$$

On $\mathbb R^{E_k}$ with its $\ell^1$ norm define a positive linear operator
$$
 (Lq)(c,r)=q_X(c)b_r^{T-u}+q_Y(r)a_c^{T-v},
\tag{12}
$$
where the marginals are linear sums, not normalized probabilities. For $q\ge0$, summation and (11) give
$$
 \|Lq\|_1\le 2\rho^k\|q\|_1.
\tag{13}
$$
The same bound for signed vectors follows from $|Lq|\le L|q|$.

For $N_c=\#\{r:(c,r)\in E_k\}$ and $M_r=\#\{c:(c,r)\in E_k\}$, choose
$$
 q_0(c,r)=\frac{a_c^u}{N_c}+\frac{b_r^v}{M_r}.
\tag{14}
$$
Both denominators are positive. The vector is strictly positive,
$(q_0)_X(c)\ge a_c^u$ and $(q_0)_Y(r)\ge b_r^v$, and (10) gives
$\|q_0\|_1\le2\rho^k$.
Assume $4\rho^k<1$. The series
$$
 q=\sum_{m=0}^\infty L^m q_0
\tag{15}
$$
converges and satisfies $q\ge q_0$, $q=q_0+Lq\ge Lq$, and
$$
 0<\|q\|_1\le \frac{2\rho^k}{1-2\rho^k}<1.
\tag{16}
$$
Normalize $p=q/\|q\|_1$. This only increases the entries and marginals and preserves $p\ge Lp$ by linearity. Therefore $p\ge q_0$ gives the first two inequalities in (9), while $p\ge Lp$ implies each of the last two separately. This establishes all four inequalities for one strictly positive normalized law.

Using the negative coordinate logarithms in (6), the inequalities (9) give $S_x(p)\le u+(T-u)=T$ and $S_y(p)\le v+(T-v)=T$. By (5) for the blocked IFS, its Bernoulli measure $\nu_0$ is fully supported on $F$ and satisfies $\dim_{\mathrm A}\nu_0\le D+2\delta$. For any length $k$ choose
$$
 \delta=\frac{\log 5}{k(-\log\lambda_*)}.
\tag{17}
$$
Then $\rho^k=1/5$ and the mass bound (16) is at most $2/3$. This gives our quantitative bound for the block law. It remains to obtain invariance under the original one-step shift.

## Invariance and ergodicity

Let $\mu_0$ be the measure on the original coding space obtained by concatenating independent length-$k$ blocks of law $p$. Then $\pi_*\mu_0=\nu_0$ and $\mu_0$ is invariant and ergodic for $S^k$. Define
$$
 \mu_j=S^j_*\mu_0,\quad \nu_j=\pi_*\mu_j,\qquad
 \bar\mu=\frac1k\sum_{j=0}^{k-1}\mu_j,\quad
 \bar\nu=\pi_*\bar\mu.
\tag{18}
$$
Since $S^k_*\mu_0=\mu_0$, the average is $S$-invariant.

For ergodicity, suppose $A$ is invariant mod $\bar\mu$-null sets, so $\bar\mu(A\triangle S^{-1}A)=0$. By $S$-invariance the same holds with $S^{-j}A$ for every $j$. Since $\mu_0\ll\bar\mu$, the set $A$ is invariant mod $\mu_0$-null sets under $S^k$. Its $\mu_0$-measure is thus zero or one, by the ergodicity of the block Bernoulli shift. Also $\mu_j(A)=\mu_0(S^{-j}A)=\mu_0(A)$ for every $j$, so $\bar\mu(A)$ is zero or one.

To control the dimension, note that when $1\le j<k$, under $\mu_j$ the first $k-j$ symbols form a suffix $w$ of the initial block, followed by independent full blocks of the same law $p$. Hence
$$
 \nu_j=\sum_{w\in I^{k-j}}\theta_w(f_w)_*\nu_0,\qquad
 \theta_w>0,\quad \sum_w\theta_w=1,
\tag{19}
$$
where $I$ is the original alphabet, and $f_w$ is the corresponding composition. All phases have full support on $F$.

Every $f_w$ is bi-Lipschitz, so each measure $(f_w)_*\nu_0$ has Assouad dimension at most $T$. This invariance follows by squeezing pulled-back balls between concentric balls with radii multiplied by the inverse upper and lower metric distortion constants. The resulting fixed factor in the radius ratio is absorbed in the Assouad inequality. Large radii cause no difficulty on a compact support by the uniform positive mass of a fixed-radius ball.

We give explicitly the finite union argument needed in (19).

**Lemma.**
Let $\eta_1,\ldots,\eta_m$ be finite positive measures with compact supports at positive mutual distances. If $\dim_{\mathrm A}\eta_i\le T$ for all $i$, then $\dim_{\mathrm A}(\sum_i\eta_i)\le T$.


*Proof.*
Fix $s>T$. If the outer radius $R$ is below the minimum separation, the balls centered in one support meet no other support and the corresponding $s$-bound applies. Otherwise $R$ is bounded below by the fixed positive separation. Choose a fixed $r_*$ smaller than the separation and all nonzero support diameters. Compactness and full support of each $\eta_i$ on its own support imply
$\inf_{x\in\operatorname{supp}\eta_i}\eta_i(B(x,r_*))>0$.
Indeed, a finite cover by $r_*/2$-balls centered in the support gives a positive minimum of their masses. For $r<r_*$, the $s$-bound at radii $r_*,r$ gives a uniform lower bound $c_i(r/r_*)^s$ for $\eta_i(B(x,r))$. For $r\ge r_*$ the fixed positive bound suffices. Since the total outer mass is bounded, this gives a constant times $(R/r)^s$. Singleton supports are immediate using their positive masses, and the constants are combined over finitely many supports. Letting $s\downarrow T$ proves the claim.
□

For the fixed word length in (19), the compact sets $f_w(F)$ are pairwise positively separated by first-level closed separation and the first differing symbol argument. Thus $\dim_{\mathrm A}\nu_j\le T$ for all phases, using the lemma and the dimension bound for $\nu_0$. The phase measures themselves have the same support $F$. For each $s>T$ their respective inequalities
$$
 \nu_j(B(x,R))\le C_j(R/r)^s\nu_j(B(x,r))
 \quad(x\in F, 0<r<R)
$$
can therefore be summed using $C=\max_j C_j$, giving the same inequality for $\bar\nu$. This yields $\dim_{\mathrm A}\bar\nu\le T$.

Finally, every fully supported measure $\nu$ on $F$ has $\dim_{\mathrm A}\nu\ge\dim_{\mathrm A}F$, as follows from the classical measure characterization of Assouad dimension (Luukkainen–Saksman (1998); Fraser (2014)). Taking $\nu_k=\bar\nu$ with (17) proves (1) and the two infimum equalities. There is no passage to a limiting measure with a uniform Assouad constant at $D$, and no exact attainment is asserted.

## Related Work

The unrestricted variational identity over all fully supported measures is classical (Luukkainen–Saksman (1998); Fraser (2014)). In the consistently ordered case, the coordinatewise natural measure already realizes the set dimension (Howroyd (2019); Fraser–Kolossváry (2023)). Fraser–Kolossváry (2023) established the Bernoulli measure formula used above, and the positive fixed-alphabet gap that motivates Question 2.9. The contribution here is the simultaneous control of the two orders on long blocks and the transfer of that bound to ergodic invariant measures for the original system.

Kolossváry (2023) studies the $L^q$ spectrum and the Frostman and box dimensions of self-affine measures on sponges. Anttila (2023) studies pointwise Assouad dimension and invariant measures on self-conformal systems. Barral and Brunet (2025) establish Hausdorff and packing dimension variational principles in statistically self-affine percolation models. These do not supply the global Assouad variational identity for invariant measures proved here. The result is confined to the planar very strongly separated model of Question 2.9, and does not address the fixed-alphabet gap classification in Question 2.8, the higher-dimensional ordering question, or overlapping systems.

## AI Usage
OpenAI Dot developed the simultaneous probability construction, derived the block approximation and invariance argument, and checked the relevant literature.

## AI Reviewers
A separate OpenAI Dot researcher checked the original formulation, the complete argument, and the relevant prior work.

## References

- Jonathan M. Fraser and István Kolossváry, *The Assouad dimension of self-affine measures on sponges*, Ergodic Theory and Dynamical Systems 43 (2023), 2974–2996. [DOI](https://doi.org/10.1017/etds.2022.64); [original 2022 preprint](https://arxiv.org/abs/2203.11247v1).
- Jonathan M. Fraser, *Assouad type dimensions and homogeneity of fractals*, Transactions of the American Mathematical Society 366 (2014), 6687–6733. [DOI](https://doi.org/10.1090/S0002-9947-2014-06202-8); [arXiv](https://arxiv.org/abs/1301.2934).
- Douglas C. Howroyd, *Assouad type dimensions for self-affine sponges with a weak coordinate ordering condition*, Journal of Fractal Geometry 6 (2019), 67–88. [arXiv](https://arxiv.org/abs/1610.04031).
- Jouni Luukkainen and Eero Saksman, *Every complete doubling metric space carries a doubling measure*, Proceedings of the American Mathematical Society 126 (1998), 531–534. [DOI](https://doi.org/10.1090/S0002-9939-98-04201-4).
- István Kolossváry, *The $L^q$ spectrum of self-affine measures on sponges*, Journal of the London Mathematical Society 108 (2023), 666–701. [DOI](https://doi.org/10.1112/jlms.12767); [arXiv](https://arxiv.org/abs/2205.01043v3).
- Roope Anttila, *Pointwise Assouad dimension for measures*, Proceedings of the Royal Society of Edinburgh Section A: Mathematics 153 (2023), 2053–2078. [DOI](https://doi.org/10.1017/prm.2022.83); [arXiv](https://arxiv.org/abs/2203.15301).
- Julien Barral and Guilhem Brunet, *Variational principles for Hausdorff and packing dimensions of fractal percolation on self-affine sponges*, Advances in Mathematics (2025). [DOI](https://doi.org/10.1016/j.aim.2025.110549); [arXiv](https://arxiv.org/abs/2505.11721v3).
