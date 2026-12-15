# Rigidity and Reduced Palm Laws for Band-Limited Determinantal Processes (2015 Question)

Alexey Kravatskiy · [OpenSmallProblems](https://opensmallproblems.github.io/) · 15 December 2026

[PDF](note.pdf) · [LaTeX](note.tex)

**Abstract.** Consider a stationary determinantal point process on Euclidean space whose Fourier multiplier is compactly supported. Either the number of points in each bounded region is determined by its exterior, or the conditional law in each such region is almost surely equivalent to the law of a Poisson process. In the rigid case the positions, conditionally on their prescribed number, are equivalent in law to independent uniform positions. This follows from analyticity of conditional densities and a nesting argument for the endpoints of the conditional count support. In the rigid case the canonical reduced Palm laws are equivalent exactly at equal orders. Otherwise they are all equivalent to the original law. These comparisons hold at every tuple of distinct points.

## 1. The dichotomy

Let $0\le f\le1$ be a compactly supported measurable function on $\mathbb R^d$, $d\ge1$, with positive integral. Let $X$ be the determinantal process with correlation kernel

$$
 K(x,y)=\int_{\mathbb R^d}e^{2\pi i(x-y)\cdot\xi}f(\xi)\,d\xi
$$

with respect to Lebesgue measure. Write $X_D=X\cap D$, $N_D=|X_D|$. All conditional assertions below hold for each fixed bounded Borel set $D$ of positive measure, almost surely in the exterior $X_{D^c}$. Equivalence means mutual absolute continuity.

**Theorem 1.** Exactly one of the following alternatives holds.

1. The process is number rigid: $N_D$ is determined by $X_{D^c}$. The conditional law of $X_D$ is equivalent to that of $N_D$ independent uniform points of $D$, unordered.
2. The conditional law of $X_D$ is equivalent to that of a unit intensity Poisson process in $D$.

Bufetov, Qiu and Shamov ([BQS, Lemma 1.9](https://ems.press/journals/jems/articles/17429)) proved that conditioning a Hermitian determinantal process on a configuration in a Borel subset again gives a determinantal process. Here we need more: after conditioning on the entire exterior, each nonzero density for a fixed number of points must be positive almost everywhere. We prove this using complex extensions of the finite-observation kernels. The second step, excluding intermediate conditional supports, only needs stationarity, ergodicity, contiguous count supports and the positivity of the densities. For the relation to tolerance subject to prescribed statistics see Ghosh ([Gho, Definition 3](https://arxiv.org/pdf/1509.00898#page=4)).

## 2. Conditional densities

Use inner products linear in the second variable on $\mathcal H=L^2(\operatorname{supp} f)$. Put

$$
 k_z(\xi)=\sqrt{f(\xi)}e^{-2\pi i\overline z\cdot\xi},\quad z\in\mathbb C^d,\qquad
 T_A u(x)=\langle k_x,u\rangle,\quad x\in A .
$$

Thus $K_A=T_AT_A^*$ is the compression to $A$. For bounded $A$, $T_A$ is Hilbert–Schmidt and $\|T_A\|<1$. Indeed, equality would give a norm-attaining nonzero vector by compactness. By Plancherel its Fourier integral would then vanish off $A$, impossible for a nonzero entire function restricted to real space.

**Lemma 2.** For a bounded observation window $J$ disjoint from $D$, there is a random bounded positive operator $M_J$ on $\mathcal H$, measurable in $X_J$, such that the conditional process in $D$ has kernel

$$
 K^{J}(x,y)=\langle k_x,M_J k_y\rangle ,
 \qquad \mathbb E\langle v,M_Jv\rangle=\|v\|^2\quad(v\in\mathcal H).
$$

*Proof.* Let $B=(I-T_J^*T_J)^{-1}$. If the observed list is $\mathbf x$, let $W$ have columns $k_{x_i}$ and set

$$
 M_J=B-BW(W^*BW)^{-1}W^*B .
$$

For the empty list omit the subtracted term. Singular lists have probability zero; there one can set $M_J=0$.

Here are the conditioning details. The density for exactly $\mathbf x$ in $J$, together with factorial intensities at a list $\mathbf y$ outside $J$, is

$$
 \det(I-K_J)\det[\langle k_u,B k_v\rangle]_{u,v\in(\mathbf x,\mathbf y)} .
$$

Lists of $r$ observed points are integrated against $d\mathbf x/r!$. Indeed inclusion-exclusion, with $\mathbf u=(\mathbf x,\mathbf y)$, gives the Fredholm expansion over extra points in $J$ with signs $(-1)^l$. It is the determinant of the block matrix with blocks $I-K_J,-T_J W_{\mathbf u},W_{\mathbf u}^*T_J^*,W_{\mathbf u}^*W_{\mathbf u}$, in row order, where $W_{\mathbf u}$ has columns $k_u$. For a finite space expand the identity rows; the same formula on $J$ follows by compressing to normalized cell indicators on finer partitions. The averaged kernels converge uniformly, and the series is dominated by $\sum_l b^{|\mathbf u|+l}|J|^l/l!$ for a common diagonal bound $b$, by the Gram determinant inequality. Schur complementation and $I+T_J^*(I-K_J)^{-1}T_J=B$ give the formula. Dividing by the density for empty $\mathbf y$ and taking another Schur complement gives the stated conditional intensities. They specify the conditional law by the same absolutely convergent inclusion-exclusion formula. The operator is valid because $0\le M_J\le B$ and $T_D^*T_D\le I-T_J^*T_J$.

To check the mean identity, append one atom with vector $\epsilon v$ to $J$ only. For sufficiently small $\epsilon>0$ this is a determinantal model, since $\|T_J\|^2+\epsilon^2\|v\|^2<1$. The marginal on $J$ is unchanged. The conditional probability of the atom, by the formula just proved, is $\epsilon^2\langle v,M_Jv\rangle$, whereas its unconditional probability is $\epsilon^2\|v\|^2$. ∎

**Lemma 3.** Given $X_{D^c}$, the support of the conditional count distribution is an integer interval, possibly unbounded. For each supported $r$ the positions given $N_D=r$ have a law equivalent to $r$ independent uniform points of $D$, unordered.

*Proof.* Take bounded $J_n\uparrow D^c$. On a complex ball containing $\overline D$ in its interior, Lemma 2 gives a uniform bound in $n$ on

$$
 \mathbb E\int\|M_{J_n}^{1/2}k_z\|^2\,dz=\int\|k_z\|^2\,dz<\infty .
$$

By Fatou, almost surely there is a subsequence with the integrals on the left, before expectation, bounded. The mean-value inequality for squared norms of antiholomorphic vectors gives a uniform bound on a slightly smaller ball still containing $\overline D$. Thus the holomorphic kernels $(z,w)\mapsto\langle k_z,M_{J_n} k_{\bar w}\rangle$ are locally bounded there along this subsequence. By Montel's theorem pass to a further subsequence converging uniformly on compact sets. The subsequence may depend on the observation.

On $D$ the resulting kernel $L$ is a positive contraction, by operator norm convergence, and trace class by positivity and the bounded continuous diagonal. For the latter assertion one can factor through the Hilbert space of its Gram vectors: the integral of their squared norms is finite. The configuration laws converge in total variation by inclusion-exclusion and the uniform bound on the diagonal. On a countable generating algebra of configuration events the conditional probabilities already converge almost surely to those given the entire exterior, by martingale convergence. Thus the limiting law just obtained is the desired conditional law, with no measurable choice of subsequence needed.

For fixed $r$, the density of exactly $r$ points at a list $\mathbf x$ in $D$ is

$$
 j_r(\mathbf x)=\sum_{l\ge0}\frac{(-1)^l}{l!}\int_{D^l}
                       \det L[\mathbf x,\mathbf y]\,d\mathbf y .
$$

It extends holomorphically in the $r$ positions on a product of complex balls containing $\overline D^r$, using the two-variable extension of $L$ above in both arguments of each entry. On compact subsets Hadamard's inequality bounds the determinant by $b^{r+l}(r+l)^{(r+l)/2}$ for a common entry bound $b$, giving local uniform convergence. Consequently if $r$ has positive probability the nonzero real-analytic density is positive almost everywhere in $D^r$, even if $D$ is disconnected.

Finally the generating function of $N_D$ is $\det(I+(s-1)L)$ by expanding in factorial moments. Thus $N_D$ is a sum of independent Bernoulli variables with parameters the eigenvalues of $L$. Their sum of means is finite. After the finitely many unit parameters, every finite feasible number of further successes has positive probability, since the product of the remaining failure probabilities is positive. This proves the interval assertion. ∎

## 3. Nesting the support

*Proof of Theorem 1.* The process is mixing under integer translations going to infinity. Indeed the cross kernels of two bounded windows tend uniformly to zero by the Riemann–Lebesgue lemma. The determinant intensities then factor in the limit, and the dominated inclusion-exclusion expansion gives total variation convergence to the product of the two window laws. Local approximation extends mixing to all events.

First work simultaneously on the countable family of half-open cubes with rational data. Denote the endpoints of the conditional count support by $m_D,M_D$, allowing $M_D=\infty$. For nested cubes $D\subset E$, put $r=N_{E\setminus D}$. Then almost surely

$$
 m_D=\max(0,m_E-r),\qquad M_D=M_E-r .
$$

Indeed, first condition on $X_{E^c}$. For each supported $s\ge r$, the component with $s$ points in $E$ gives an almost everywhere positive density for the $r$ observed positions in $E\setminus D$ and $s-r$ further points in $D$, by Lemma 3. Integrating over the latter positions gives a positive density for almost every list of $r$ observed positions. The marginal of those positions is absolutely continuous, being a countable sum of such components. Hence every feasible $s\ge r$ retains positive probability under the additional observation, and no other total is possible. For $r=0$ the same argument uses the empty list.

Set $U_D=M_D-N_D$ and $V_D=N_D-m_D$. The identities become

$$
 U_D=U_E,\qquad V_D=\min(N_D,V_E).
$$

Any two cubes lie in a third one. Hence $U=U_D$ is independent of the choice of cube and $V=\sup_E V_E$ satisfies $V_D=\min(N_D,V)$. By stationarity and uniqueness of conditional probabilities, the endpoint variables transform covariantly almost surely under all integer translations simultaneously. Thus $U,V$ are invariant and by ergodicity are deterministic elements of $\{0,1,\dots,\infty\}$.

If $U$ is finite then $N_D=M_D-U$ is determined by the exterior of every cube. If $V=c<\infty$, then $m_D=\max(0,N_D-c)$. Take a cube with $\mathbb E N_D>c$, so that $m_D>0$ has positive probability. On this exterior event $N_D=m_D+c$ is determined; its conditional minimum must equal this value, forcing $c=0$. Again the process is rigid on every cube. The rigid conclusion extends to any bounded Borel $D$ by subtracting the visible count in the rest of a containing cube. Lemma 3 gives the position statement.

Otherwise $U=V=\infty$, so every nonnegative count is possible on each cube. Lemma 3 gives equivalence to the Poisson law there. For any bounded Borel $D$ inside such a cube, disintegrate this equivalence over the configuration in the rest of the cube. The Poisson restrictions are independent, and a positive almost everywhere density stays positive after normalization on almost every fibre. This gives equivalence in $D$ given the whole exterior. The alternatives are mutually exclusive. ∎

**Corollary 4.** Every nonprojection multiplier as above satisfies the second alternative. If $f=\mathbf{1}_S$ and number rigidity fails, almost surely the exponentials indexed by $X$ are complete in $L^2(S)$ even after deletion of an arbitrary finite subcollection.

*Proof.* The first claim follows from Ghosh and Krishnapur ([GK, Theorem 2.2](https://arxiv.org/pdf/1510.08814#page=8)). In the second case the projection completeness theorem of Bufetov, Qiu and Shamov ([BQS, Theorem 1.4](https://ems.press/journals/jems/articles/17429)), under Fourier transformation, gives completeness for the original sample. By Theorem 1, emptying any given cube produces a law absolutely continuous with respect to the original law: condition on the exterior and use the positive probability of the empty interior. Thus completeness holds almost surely after clearing each of a countable exhaustion of cubes simultaneously. Every finite subcollection lies in one of the cubes. ∎

## 4. Reduced Palm laws at every distinct tuple

For a tuple $\mathbf p=(p_1,\ldots,p_k)$ of distinct points of $\mathbb R^d$, write $\mu^{\mathbf p}$ for the process with kernel

$$
 K^{\mathbf p}(x,y)
 =K(x,y)-K_{x,\mathbf p}K[\mathbf p]^{-1}K_{\mathbf p,y}.
$$

Here $\mu=\mu^\varnothing$ is the original process. The matrix is invertible: a linear combination of the exponentials at distinct points that vanishes on the positive-measure set $\{f>0\}$ vanishes identically by analyticity, and restriction to a generic line gives linear independence. Thus these kernels define a specific version of the reduced Palm laws everywhere off the collision diagonals. In fact they are obtained by replacing each $k_z$ by $(I-P_{\mathbf p})k_z$, where $P_{\mathbf p}$ projects onto the span of the $k_{p_i}$. The reduced Campbell identity

$$
 \mathbb E_\mu\!\!\sum_{\mathbf p\in X^k_{\ne}} 
      h(\mathbf p,X\setminus\{p_1,\ldots,p_k\})
 =\int \det K[\mathbf p]\,\mathbb E_{\mu^{\mathbf p}}h(\mathbf p,Y)\,d\mathbf p
$$

for nonnegative measurable $h$ follows by factoring joint intensity determinants by a Schur complement, then using inclusion-exclusion on bounded windows and a monotone class argument. See also ([BQS, Sections 2.3–2.4](https://arxiv.org/pdf/1612.06751#page=6)). The sum is over ordered lists of distinct points.

**Theorem 5.** Under the hypotheses of Theorem 1, in the number-rigid case two such reduced Palm laws are equivalent if the tuples have equal length and mutually singular otherwise. In the nonrigid case every such law is equivalent to $\mu$.

For rigidity and tolerance subject to fixed statistics, Ghosh ([Gho, Theorem 2.1](https://arxiv.org/pdf/1509.00898#page=4)) gives a comparison for almost every pair of tuples. Here we address every pair for the specified determinantal version, including tuples which share some points. Earlier results for particular analytic kernels include [Bufetov–Shirai, Proposition 4](https://arxiv.org/abs/1606.01564) for de Branges kernels and [Bufetov–Fan–Qiu, Theorem 1.1](https://arxiv.org/abs/1703.08978) for Bergman kernels; the latter also establish positivity of conditional densities for fixed counts in that setting.

**Lemma 6.** For continuous positive contraction kernels $A,B$ with trace-class difference,

$$
 d_{\mathrm{TV}}(\mathbb P_A,\mathbb P_B)\le\|A-B\|_1
$$

on Euclidean space and its Borel subsets, where the right side denotes trace norm and total variation is the supremum over events. The statement assumes locally trace-class kernels continuous on the ambient Euclidean space before restriction.

*Proof.* First take finite matrices. Each event probability is a linear combination of principal minors. In the direction $P=uu^*$ with $\|u\|=1$ its derivative at $C$ is exactly the event probability for $(I-P)C(I-P)+P$ minus that for $(I-P)C(I-P)$. Indeed each determinant is affine in $t$ along $C+tP$. The coefficient of $t$ does not change upon removing terms of the form $uz^*+zu^*$: a determinant term using the direction and one of these terms has a repeated column direction or a repeated row direction. This applies also after restricting the vectors to a principal submatrix. Both endpoint matrices are positive contractions, so the derivative has modulus at most one. Spectrally decompose the direction $B-A$ and integrate the resulting trace-norm bound along the segment.

Compress on a bounded window to normalized indicators of cells of vanishing mesh. Trace norm does not increase under compression. Independently sampling one uniform point in every selected cell gives the law for the kernel averaged on cell pairs by the correlation determinants. The same randomization on both sides cannot increase total variation. Uniform convergence of the kernels and the dominated inclusion-exclusion expansion give total variation convergence on the window. Finally exhaust the space by windows: their cylinder events form a generating algebra and approximate each event in the sum of the two probabilities. ∎

*Proof of Theorem 5.* Write $T=T_{\mathbb R^d}$. Since $K-K^{\mathbf p}=TP_{\mathbf p}T^*$ and $P_{\mathbf p}$ varies continuously in trace norm off collisions, Lemma 6 gives total variation continuity of the full laws at fixed order. Also for cubes $E\uparrow\mathbb R^d$,

$$
 d_{\mathrm{TV}}\bigl(\mu^{\mathbf p}|_{E^c},\mu|_{E^c}\bigr)
 \le\operatorname{Tr}(T_{E^c}P_{\mathbf p}T_{E^c}^*)\longrightarrow0,
$$

by summing the $L^2$ tails of the images of an orthonormal basis of the finite-dimensional range.

Fix a bounded open cube $E$ containing $\mathbf p$. On the exterior its Palm marginal is absolutely continuous with respect to the original marginal. For almost every tuple this follows from Campbell disintegration: given the exterior, the factorial intensity measure of the interior has a density by Lemma 3. The joint law in the Campbell identity of tuple and exterior thus has a density with respect to Lebesgue measure times the original exterior law. Disintegrating in the tuple proves the assertion for almost every tuple; the kernel determinant is strictly positive. Total variation continuity extends absolute continuity to every distinct tuple in $E$, since limits in total variation preserve absolute continuity with respect to a fixed measure.

In the rigid case write $n_E(Y_{E^c})$ for the count determined under $\mu$. Campbell's identity gives, under $\mu^{\mathbf p}$,

$$
 N_E(Y)=n_E(Y_{E^c})-k
$$

for almost every tuple in $E$, hence for every such tuple by the same continuity. This already proves singularity at different orders. For each fixed tuple the conditional positions of the remaining points are equivalent to uniform sampling at this count. Indeed Lemmas 2 and 3 use neither stationarity nor unprojected vectors: they apply to the projected vectors $(I-P_{\mathbf p})k_z$, still antiholomorphic, with restriction norm no larger than the original one.

In the nonrigid case the conditional interior under $\mu^{\mathbf p}$ is equivalent to Poisson sampling. To see this fix an exterior configuration typical for the Palm law and also for the original exterior marginal, as permitted by absolute continuity. At a bounded exterior observation $J$, the conditional original and Palm kernels on $E$, denoted by $L_J,L'_J$, satisfy

$$
 0\le L'_J\le L_J,\qquad \operatorname{rank}(L_J-L'_J)\le k.
$$

In fact one may first observe $J$ and then take the Schur complement at $\mathbf p$ in $L_J$. The two orders agree: in the mixed determinant in Lemma 2, include $\mathbf p$ as additional intensity points. Eliminating $\mathbf p$ first yields the mixed determinant for $K^{\mathbf p}$ times $\det K[\mathbf p]$; eliminating the observation first gives the original conditional kernel. All these are identities for the fixed tuple: the determinant formula holds for any finite list by continuity, and the Gram matrix after eliminating the observation is invertible at $\mathbf p$ because the vectors at the combined distinct list of observed and specified points are independent and $B$ in Lemma 2 is strictly positive.

Along an exterior exhaustion take the subsequence of Lemma 3 for the original kernels. The same uniform complex bound holds for the Palm kernels since eliminating the fixed points only decreases the positive form on the feature vectors, including complex arguments. Thus a further subsequence gives conditional limits $L,L'$ for the same observation, preserving the order and the rank bound by norm convergence. By the nonrigid alternative the original conditional law has unbounded count support and positive probability of a hole, so $L$ has infinite rank and no eigenvalue one. Both statements pass to $L'$ by finite rank difference and domination. Lemma 3 therefore gives the asserted equivalence.

Finally compare two measures in one of the asserted equivalence classes. Relative to their common exterior reference $\mu|_{E^c}$ write $u,v$ for the exterior densities. On the set $uv>0$ their conditional interior laws are equivalent: they have the same prescribed count in the rigid case or are both equivalent to Poisson sampling otherwise. A null event for the first law consequently has probability under the second at most

$$
 \int_{\{u=0\}} v\,d(\mu|_{E^c})
 \le d_{\mathrm{TV}}\bigl(\mu^{\mathbf p}|_{E^c},\mu^{\mathbf q}|_{E^c}\bigr).
$$

This bound tends to zero by the exterior estimate at the start of the proof. Interchanging the measures concludes the proof. ∎

**AI usage.** OpenAI Dot developed the argument and drafted this note.

## References

- **BQS.** A. I. Bufetov, Y. Qiu and A. Shamov. [Kernels of conditional determinantal measures and the proof of the Lyons–Peres conjecture](https://arxiv.org/pdf/1612.06751#page=6). J. Eur. Math. Soc. 23 (2021), 1477–1519, Theorem 1.4 and Lemma 1.9 (Theorem 1.5 and Lemma 1.11 in arXiv v3).

- **Gho.** S. Ghosh. [Palm measures and rigidity phenomena in point processes](https://arxiv.org/pdf/1509.00898#page=4). arXiv:1509.00898, Definition 3.

- **GK.** S. Ghosh and M. Krishnapur. [Rigidity hierarchy in random point fields: random polynomials and determinantal processes](https://arxiv.org/pdf/1510.08814#page=8). arXiv:1510.08814, Theorem 2.2.
