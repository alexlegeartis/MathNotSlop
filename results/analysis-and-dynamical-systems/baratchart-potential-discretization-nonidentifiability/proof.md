# Nonidentifiability in optimal atomic potential discretization (2004)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 2573

Alexey Kravatskiy  
Research led by OpenAI Dot  
First published 30 December 2026; revised 1 January 2027

## Abstract

We prove that optimal positive atomic approximations to boundary potentials need not recover the Green equilibrium of the generating support. In every $n\ge2$, a continuum of smooth sources has identical exterior potentials but distinct Green equilibria, with attained positive fitting errors tending to zero and growing node counts. Another source has a unique exact optimizer at every positive budget, which cannot recover its Green equilibrium. Our disconnected supports with boundary answer Baratchart's Tech-04 question.

For the open unit ball $B\subset\mathbb R^n$, $n\ge2$, use $e_2(x)=-\log|x|$ and $e_n(x)=|x|^{2-n}$ for $n>2$. Write $p_\mu(x)=\int e_n(x-y)\,d\mu(y)$.
Let $\mathcal A_N$ denote probabilities supported on at most $N\ge1$ points in $B$. For $F\in C(\partial B)$, define the fitting error and unweighted count (zero weights are discarded):
$$
 E_N(F)=\inf_{\nu\in\mathcal A_N}\|p_\nu-F\|_{C(\partial B)},\qquad
 \xi_\nu=\frac{1}{|\operatorname{supp}\nu|}\sum_{y\in\operatorname{supp}\nu}\delta_y.
$$
At the Tech-04 workshop in 2004, Laurent Baratchart asked whether, for a probability $\mu$ with smooth positive density on a compact smooth $(n-1)$-submanifold with boundary in $B$, and optimizers $\nu_N$ for $F=p_\mu|_{\partial B}$, the count $\xi_{\nu_N}$

> converges weak-* as $N\to\infty$ to the Green equilibrium distribution of $\operatorname{supp}\mu$ in $B$?
> *[Baratchart, §2, p. 511 in [2] (2006)](https://emis.de/ft/18860#page=1), paraphrased.*

Density refers to intrinsic surface area. Neither connectedness nor nonseparation is required, and fitting nodes need not lie on the source. A Green equilibrium on $K\subset B$ minimizes $I_G(\lambda)=\iint G(x,y)\,d\lambda(x)d\lambda(y)$ over probabilities carried by $K$, with $G$ the Dirichlet Green kernel of $B$.

**Theorem 1.**
For every $n\ge2$, a continuum of admissible sources has identical exterior potentials and pairwise distinct Green equilibria for every choice of an equilibrium on each support. Their common $E_N(F)$ is attained and positive for each $N\ge1$, tends to zero, and forces the actual support size of every exact minimizing sequence to diverge. For any one such sequence, convergence of its counting measures to the generating Green equilibrium can hold for at most one source in the continuum.

There is also an admissible source with unique optimizer $\delta_0$ at each positive budget; the counting measures do not converge to any Green equilibrium of its support. Both constructions have disconnected smooth supports with nonempty manifold boundary.

**Proof.**
*Classical potential facts.*

We use standard normalized surface area, the mean-value property and Poisson representation in all dimensions under consideration [1, Theorem 1.4, equation (1.15), Theorem 1.17]. The fundamental solution has $-\Delta e_n=c_n\delta_0$ with $c_n>0$. For any finite compactly supported measure, its potential is locally integrable in ambient Lebesgue measure, continuous and harmonic off its compact support. Local integrability follows by Fubini from the locally integrable kernel (bounded displacement on a compact domain); derivatives off the support are taken under the integral, with the denominator bounded away from zero uniformly locally. The distributional identity follows by testing the fundamental-solution identity against translated compactly supported smooth functions and integrating over the measure. See [12, §§2.6–2.7] and [15, §2.2].

In particular, suppose two probabilities are carried by a common compact $C\subset B$ of Lebesgue measure zero and with connected complement. If their potentials agree on $\partial B$, they agree as measures. Indeed, their difference is harmonic on $\{|x|>1\}$, continuous up to its boundary, zero on $\partial B$, and tends to zero at infinity because the Newtonian kernel decays for $n>2$. For $n=2$, subtract $-\log|x|$ from each probability potential: the residual integrands are $-\log(|x-y|/|x|)$, tending uniformly to zero for $y\in C$. The bounded-domain maximum principle applied to annuli and then the limit of their outer radii gives zero throughout the exterior. Real analyticity and connectedness extend the identity to $C^c$ [1, Theorems 1.9, 1.27–1.28]. The nullity of $C$ and local integrability give equality as distributions, and applying $-\Delta$ gives equality of the two measures. 

The Dirichlet Green kernel of $B$, in the normalization of $e_n$, is
$$
G(x,y)= e_n(x-y)-H_y(x),\qquad H_y(x)=e_n(q(x,y)),\quad
q(x,y)=\sqrt{1-2\langle x,y\rangle+|x|^2|y|^2},
$$
where the notation $e_n(q)$ uses the radial scalar kernel. Give $G(x,x)$ the value $+\infty$. The formula is Kelvin inversion: for $y\ne0$, $q=|y|\,|x-y/|y|^2|$; for $y=0$, $q=1$. This verifies both the harmonic correction and its prescribed boundary values [15, §2.2.3, Definition 2.5, p. 33]. On $B\times B$ the correction is continuous; $G\ge0$, since $q^2-|x-y|^2=(1-|x|^2)(1-|y|^2)>0$ and the radial kernel decreases strictly. Thus $G$ is symmetric and lower semicontinuous, including the diagonal.

The area measure on either a positive-radius sphere or a positive-radius flat closed disk is a finite positive multiple of the corresponding $(n-1)$-Hausdorff measure, and has full support. To see the required small-ball estimate, cover a sphere by finitely many graph charts on which the coordinate projection and its inverse are Lipschitz; for a disk, use the affine Euclidean isometry. Each chart bounds the area of its intersection with a radius-$s$ ball by $O(s^{n-1})$; positive area in every relative neighborhood follows from the same charts, including half-ball neighborhoods at the disk boundary. These standard chart estimates give the probability normalization and finite Green energy of the normalized surface measure when the surface is compactly contained in $B$: the Newtonian singular energy is finite by the layer-cake estimate
$\int |x-y|^{-t}d\lambda(y)=t\int_0^\infty \lambda(B(x,s))s^{-t-1}ds$ with $t=n-2<n-1$; for $n=2$, the logarithmic singularity is bounded above locally by a constant times $|x-y|^{-1/2}$. The correction is bounded on each compact subset of $B\times B$. See [13, §4.3, §§8.1–8.2]. The normalization is independent of the conventional Hausdorff factor.

For a compact $C\subset B$ carrying a finite-energy probability, the probabilities carried by $C$ are weakly compact, and the nonnegative lower-semicontinuous kernel yields lower semicontinuity of the energy. Indeed, on $C\times C$ take the increasing continuous truncations $\min(G,M)$, approximate arbitrary continuous functions on $C\times C$ by finite sums of products of continuous functions, and apply monotone convergence. Consequently a minimum is attained with finite energy. The same compactness and truncation argument appears for logarithmic energy with an external field in [14, Lemma 15, §5.2.2]. Here we have applied it to the Green kernel in every dimension.

*A continuum of indistinguishable sources.*

For $1/4<r<1/2$, let $S_r$ be the sphere of radius $r$ centered at 0, and let
$$
A=\{(3/4,z):|z|\le1/128\},\quad K_r=S_r\cup A,\qquad
\mu_r=\tfrac12\sigma_r+\tfrac12\rho,
$$
where $\sigma_r,\rho$ are normalized surface areas on $S_r,A$, respectively. The two components are disjoint, compactly contained in $B$, with positive constant densities relative to their areas; the manifold boundary of their union is the disk boundary. The spherical mean-value property gives, for $|x|\ge1$,
$$
p_{\mu_r}(x)=\tfrac12 e_n(x)+\tfrac12p_\rho(x)=F(x),
$$
independent of $r$. In particular $F$ is continuous on $\partial B$.

We first verify that the infimum in the fitting problem is attained for every $N\ge1$, in fact for any continuous $F$. A feasible error bound exists by using the atom at 0 and continuity on the compact boundary. Pad the weights of a minimizing sequence to length $N$ by inserting zero weights,
$\nu_j=\sum_{i=1}^N a_{ij}\delta_{y_{ij}}$, and choose a convergent subsequence of weight vectors and positions in the compact simplex times $\overline B^N$. Write $a_i,y_i$ for the limits. No $y_i\in\partial B$ can have $a_i>0$: at the fixed point $y_i$ that term tends to $+\infty$ whereas all terms have kernel at least $-\log2$, so the uniform errors would be unbounded. Adding $\log2$ to each kernel makes every summand nonnegative, and the added sum is exactly $\log2$. This uses the probability normalization.

Discard zero weights (equivalently, move their nodes to 0) and merge coincident nodes, obtaining an admissible atom measure $\nu$. At every boundary point except the finitely many limiting locations, all kernels are continuous in their arguments and all weighted sums converge pointwise. There $|p_\nu-F|\le E_N(F)$. The excluded finite set has dense complement in the sphere since $n\ge2$; continuity gives the inequality on the whole boundary. This proves attainment in the open ball.

Now put $\eta=\tfrac12\delta_0+\tfrac12\rho$. Its boundary potential is $F$. A finite atomic fit of zero error would therefore have the same boundary potential as $\eta$. Let $C=A\cup\{0\}\cup\operatorname{supp}\nu$. This compact union lies in $B$ and is Lebesgue-null. Its complement is connected: the two open halfspaces bounded by $x_1=3/4$, with the finitely many forbidden points deleted, are connected. One precise way to see this is to apply a homeomorphism $(t,z)\mapsto(3/4\pm\exp(t),z)$ from Euclidean space to each halfspace. Euclidean space of dimension at least two remains path connected after deleting finitely many points. Add a common point of the hyperplane outside the disk and the finite forbidden set to both halfspaces; this point is in both closures. Their union is connected and its closure contains the whole complement, which is therefore connected. The previously established classical exterior uniqueness statement implies $\nu=\eta$. But the normalized disk area assigns zero mass to every finite set. This contradicts finite support. Hence $E_N(F)>0$.

To show $E_N(F)\to0$, fix $r=3/8$ and $\varepsilon>0$. The kernel $(x,y)\mapsto e_n(x-y)$ is uniformly continuous on $\partial B\times K_r$, where the two sets are separated. Choose a finite $\delta/2$-net $y_1,\ldots,y_M$ in $K_r$ for a sufficiently small $\delta>0$. Put $b_i(y)=(\delta-|y-y_i|)_+$, $s(y)=\sum_i b_i(y)$. The weights $\phi_i(y)=b_i(y)/s(y)$ are continuous on a neighborhood of $K_r$, nonnegative and sum to one on $K_r$. Outside this neighborhood the weights may be assigned the totalized quotient value. The atomic probability $\sum_i(\int\phi_i\,d\mu_r)\delta_{y_i}$ then has error at most $\varepsilon$, since whenever $\phi_i(y)>0$, the kernels at $y_i$ and $y$ differ by at most $\varepsilon$, uniformly for $x\in\partial B$. Integrating the finite sum proves the assertion. Monotonicity in the budget now gives $E_N(F)\to0$. The actual support counts of *any* sequence of exact minimizers diverge: if some arbitrarily large budgets used at most $M\ge1$ points, their errors would be at least $E_M(F)>0$.

It remains to distinguish the Green equilibrium distributions on the different source supports. The choice of a small disk at distance $3/4$ makes its internal Green interaction uniformly stronger than its interaction with the spheres. For $x\in B,\ y\in A$, the Cauchy–Schwarz inequality gives
$$
1-|y|\ \le q(x,y)\le 1+|y|.
$$
As $|y|<4/5$, this lies between $1/5$ and $2$. Meanwhile $|x-y|\le1/64$ on $A\times A$, and $|u-y|\ge1/4$ for $u\in S_r,\ y\in A$. By monotonicity of the scalar kernels,
$$
\begin{array}{ll}
G(x,y)\ge\log(64/5)>\log8\ge G(u,y), & n=2,\\
G(x,y)\ge64^{n-2}-5^{n-2}>4^{n-2}\ge G(u,y), & n>2 .
\end{array}
\tag{1}
$$
The lower bound also holds on the diagonal, where $G=+\infty$. For $n>2$, the strict gap follows from $64^k>5^k+4^k$ for integers $k\ge1$; for example $64^k\ge 2\cdot 5^k>5^k+4^k$.

Let $\lambda_r$ be any Green equilibrium probability on $K_r$. Existence and finite energy follow by taking $\sigma_r$ as trial probability. Suppose $\lambda_r(S_r)=0$, so $\lambda_r$ is carried by $A$. With $I=I_G(\lambda_r)$, $S=I_G(\sigma_r)$ and $J=\iint G\,d\sigma_r\,d\lambda_r$, the uniform strict gap (1) gives $0\le J<I<\infty$, while $S<\infty$. For $0<t<1$, the admissible trial probability $(1-t)\lambda_r+t\sigma_r$ has energy $I+2t(J-I)+t^2(S-2J+I)$, by bilinearity and symmetry. It is smaller than $I$ for sufficiently small $t>0$; explicitly $t=(I-J)/(I-J+|S-2J+I|+1)$ works. This contradicts minimality. Thus every such equilibrium gives $S_r$ positive mass. If $s\ne r$, then $S_r\cap K_s=\varnothing$, so every equilibrium on $K_s$ assigns $S_r$ zero mass. They are pairwise distinct.

All radii have the same fitting problem, with positive errors at every finite budget and growing actual support counts. Fix any common sequence of exact minimizers. Its unweighted counting measures cannot converge weak-* to two different probability measures: continuous compactly supported test functions distinguish finite Radon measures. Therefore at most one radius in the continuum can have the asserted equilibrium limit for this sequence. In particular every rule choosing optimizers solely from the observed boundary function fails for some admissible source. The argument does not assert existence of a limit for the sequence.

*A source having a unique optimizer.*

The preceding construction leaves open whether every source might admit *some* favorable optimizer selection. To exclude even this interpretation, put $r=1/2$, let $D=\{(0,z):|z|\le1/4\}$ and write $\rho_D$ for its normalized area. For $y\in D,\ z\in S_r$, the Poisson density relative to $\sigma_r$ is
$$
k_y(z)=\frac{(r^2-|y|^2)r^{n-2}}{|z-y|^n}.
$$
It integrates to one and $0\le k_y(z)\le2^n$, since $|z-y|\ge r/2$. Its average $Q(z)=\int_Dk_y(z)d\rho_D(y)$ has integral one against $\sigma_r$ by Fubini. It is smooth on $D^c$: on each compact subset the derivatives of all orders in $z$ are uniformly bounded on the product with $D$, so differentiation under the integral applies. Set $\epsilon=2^{-(n+1)}$ and define the measure using two nonnegative densities,
$$
d\mu_0=(1-\epsilon Q)\,d\sigma_r+\epsilon\,d\rho_D.
$$
Since $0\le Q\le2^n$ on $S_r$, the sphere density is at least $1/2$, and on the disk the density is the strictly positive constant $\epsilon$. The total mass equals $(1-\epsilon)+\epsilon=1$. The measure has full support $S_r\cup D$, a smooth compact manifold with nonempty boundary. For $x\in\partial B$ the function $y\mapsto e_n(x-y)$ is harmonic throughout a neighborhood of $\overline{B(0,r)}$. Its Poisson integral and Fubini (the integrands are continuous on the compact $D\times S_r$) give
$$
\int_{S_r}Q(z)e_n(x-z)d\sigma_r(z)=\int_D e_n(x-y)d\rho_D(y).
$$
The spherical mean-value identity then yields $p_{\mu_0}(x)=e_n(x)$.

The atom $\delta_0$ is admissible and fits exactly at every positive budget. Any optimizer therefore has zero error. Apply the same exterior uniqueness statement to it and $\delta_0$, this time on the compact null union $D\cup\{0\}\cup\operatorname{supp}\nu$. Including the disk is harmless; its complement is connected by the previous halfspace argument. Thus every optimizer equals $\delta_0$, and its counting measure equals $\delta_0$. But this atom has infinite Green energy by the diagonal convention, whereas the trial measure $\sigma_r$ has finite energy. There is a finite-energy equilibrium on $S_r\cup D$, and none is $\delta_0$. Uniqueness of weak-* limits gives the claimed failure for every selection of optimizers, even if a sequence is allowed an arbitrary initial term at budget zero.

Both examples satisfy the published hypotheses. Neither addresses the additional requirement that the support be connected or nonseparating.

$\square$

## Related work and scope

The ambiguity of inverse potential data is classical; the first example makes the ambiguity persist when exact fits at finite order are impossible, while the second shows that choosing optimizers differently cannot answer the question positively. Baratchart, Leblond, Mandréa and Saff [5] study meromorphic approximants of planar crack data; Baratchart, Mandréa, Saff and Wielonsky [7, pp. 1–2, Theorems 6.4 and 7.4] relate their poles to Green equilibrium on a hyperbolic geodesic arc for suitably restricted cracks, and formulate the broader question of optimal discretization of a potential. The method uses overdetermined boundary data and meromorphic approximation of the complexified Dirichlet–Neumann solution. Baratchart, Leblond and Marmorat [6, Theorem 4.3] use two-dimensional meromorphic approximation to locate branch points from point sources in a ball. These are different fitting problems.

Baratchart and Yattselev [11, Theorem 2.1] establish Green-equilibrium limits of poles for certain complex Cauchy transforms; Baratchart, Stahl and Yattselev [8, 9] study rational pole distributions on minimal-capacity analytic-continuation cuts. Such cuts are not arbitrary generating positive supports. Baratchart, Villalobos Guillén and Hardin [10] study vector-valued inverse sources in divergence form, and later work [3, 4] treats total-variation-regularized problems with prescribed supports. The latter uniqueness theorem uses slender supports, which for compact sets have zero ambient volume and connected complement; this does not apply to our separating spheres. None of these distinct results implies the convergence of unweighted optimal scalar node counts to a generating support's equilibrium.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/4585f04e45274c615f4d9f1e82e599bf5616828d/results/analysis-and-dynamical-systems/baratchart-potential-discretization-nonidentifiability/lean) verifies both counterexamples in every $n\ge2$, with the actual Euclidean potential and Green kernel, normalized Hausdorff area on the sphere and disk, positive finite atomic probabilities and literal uniform error, and normalized counts of distinct positive-weight nodes. It checks minimizer attainment in the open ball, positive errors tending to zero, divergence of support counts, positive sphere mass for every equilibrium, the distinctness and weak-limit obstruction, and uniqueness of the exact optimizer. It uses four explicit established classical inputs: surface-area mass, support and finite-energy bounds [13]; potential continuity and integrability, exterior harmonic continuation, distributional injectivity and the shell formula [1, 12]; finite-energy equilibrium existence by the compactness and truncation argument above (cf. [14]); and the Poisson formula and smoothness of its averaged kernel [1]. The general uniqueness reduction from nullity and connectedness is proved, not assumed for the optimizers. The generic theory does not assume the new pair constructions. All 23 modules were independently replayed successfully; nine main axiom reports list only standard Lean axioms, with the classical inputs explicit.
Earlier Tau Ceti developments already formalize the [harmonic mean-value identity](https://github.com/TauCetiProject/TauCeti/blob/bffd1073b45b05a8e858ecf92550e72089305f6d/TauCeti/Analysis/InnerProductSpace/Harmonic/MeanValue/Basic.lean#L278), the [distributional identity for compactly supported finite-measure potentials](https://github.com/TauCetiProject/TauCeti/blob/1767590b65755555f36f41565b777a04c37ce41f/TauCeti/Analysis/PDE/FundamentalSolution/Euclidean/KernelDistributionalLaplacian.lean#L86), and [Poisson representation on the unit ball](https://github.com/TauCetiProject/TauCeti/blob/3e429535558ac9ddb0767c2b108f32911fa3b564/TauCeti/Analysis/PDE/PoissonIntegral/Ball.lean#L483). They also treat the off-diagonal [Newtonian](https://github.com/TauCetiProject/TauCeti/blob/3e429535558ac9ddb0767c2b108f32911fa3b564/TauCeti/Analysis/PDE/GreenFunction/Ball.lean#L335) and [planar Green kernels](https://github.com/TauCetiProject/TauCeti/blob/ba689b6d650534046830d3ee113efe7f4c77dcae/TauCeti/Analysis/PDE/GreenFunction/Planar.lean#L58). These generic results, up to normalization, are not imported here and do not supply the counterexamples.

## AI Usage

OpenAI Dot developed the constructions, formalized the arguments and checked the sources. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematics, literature and formal correspondence, and independently replayed Lean. This is AI verification, not human peer review.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis-and-dynamical-systems/baratchart-potential-discretization-nonidentifiability/note.pdf) gave these two counterexamples. The revised argument uses the Kelvin formula, continuous finite-net weights, explicit uniqueness and energy estimates, and positive Poisson densities to match Lean. Both conclusions and the source scope are unchanged.

## References

[1] Sheldon Axler, Paul Bourdon, and Wade Ramey. *Harmonic Function Theory*, volume 137 of *Graduate Texts in Mathematics*. Springer, 2nd edition, 2001.  
[doi:10.1007/978-1-4757-8137-3](https://doi.org/10.1007/978-1-4757-8137-3)

[2] L. Baratchart, A. Martínez-Finkelshtein, D. Jimenez, D. S. Lubinsky, H. N. Mhaskar, I. Pritsker, M. Putinar, N. Stylianopoulos, V. Totik, P. Varju, and Y. Xu. [Open problems in constructive function theory](https://emis.de/ft/18860). *Electronic Transactions on Numerical Analysis*, 25:511–525, 2006.

[3] Laurent Baratchart, Douglas P. Hardin, and Cristóbal Villalobos Guillén. Notes on the discretization of TV-norm regularized inverse potential problems, 2026.  
[arXiv:2505.00710v2](https://arxiv.org/abs/2505.00710v2)

[4] Laurent Baratchart, Douglas P. Hardin, and Cristóbal Villalobos Guillén. Uniqueness for TV-regularized inverse problems with source in divergence form, 2026.  
[arXiv:2610.11719v2](https://arxiv.org/abs/2610.11719v2)

[5] Laurent Baratchart, Juliette Leblond, F. Mandréa, and Edward B. Saff. How can the meromorphic approximation help to solve some 2D inverse problems for the Laplacian? *Inverse Problems*, 15(1):79–90, 1999.  
[doi:10.1088/0266-5611/15/1/012](https://doi.org/10.1088/0266-5611/15/1/012)

[6] Laurent Baratchart, Juliette Leblond, and J.-P. Marmorat. [Inverse source problem in a 3D ball from best meromorphic approximation on 2D slices](https://www-sop.inria.fr/members/Juliette.Leblond/Papiers/pp41-53.pdf). *Electronic Transactions on Numerical Analysis*, 25:41–53, 2006.

[7] Laurent Baratchart, F. Mandréa, Edward B. Saff, and Franck Wielonsky. 2-D inverse problems for the Laplacian: a meromorphic approximation approach. *Journal de Mathématiques Pures et Appliquées*, 86(1):1–41, 2006.  
[doi:10.1016/j.matpur.2005.12.001](https://doi.org/10.1016/j.matpur.2005.12.001)

[8] Laurent Baratchart, Herbert Stahl, and Maxim Yattselev. Weighted extremal domains and best rational approximation. *Advances in Mathematics*, 229(1):357–407, 2012.  
[doi:10.1016/j.aim.2011.09.005](https://doi.org/10.1016/j.aim.2011.09.005) · [arXiv:1108.4363v1](https://arxiv.org/abs/1108.4363v1)

[9] Laurent Baratchart, Herbert Stahl, and Maxim Yattselev. $n$-th root optimal rational approximants to functions with polar singular set, 2024.  
[arXiv:2405.16308v1](https://arxiv.org/abs/2405.16308v1)

[10] Laurent Baratchart, Cristóbal Villalobos Guillén, and Douglas P. Hardin. Inverse potential problems in divergence form for measures in the plane. *ESAIM: Control, Optimisation and Calculus of Variations*, 27:87, 2021.  
[doi:10.1051/cocv/2021082](https://doi.org/10.1051/cocv/2021082) · [arXiv:2006.09072v2](https://arxiv.org/abs/2006.09072v2)

[11] Laurent Baratchart and Maxim L. Yattselev. Meromorphic approximants to complex Cauchy transforms with polar singularities. *Sbornik: Mathematics*, 200(9):1261–1297, 2009.  
[doi:10.1070/SM2009v200n09ABEH004037](https://doi.org/10.1070/SM2009v200n09ABEH004037) · [arXiv:0806.4681v1](https://arxiv.org/abs/0806.4681v1)

[12] John K. Hunter. [Notes on Partial Differential Equations](https://math.ucdavis.edu/~hunter/pdes/pde_notes.pdf). University of California, Davis, 2014.

[13] Pertti Mattila. *Geometry of Sets and Measures in Euclidean Spaces: Fractals and Rectifiability*, volume 44 of *Cambridge Studies in Advanced Mathematics*. Cambridge University Press, 1995.  
[doi:10.1017/CBO9780511623813](https://doi.org/10.1017/CBO9780511623813)

[14] Govind Menon. [Lectures on Random Matrix Theory](https://www.dam.brown.edu/people/menon/publications/notes/rmt-notes.pdf), 2015.

[15] Baisheng Yan. [MTH 849 – Partial Differential Equations](https://users.math.msu.edu/users/yanb/849-full-note.pdf). Michigan State University, course notes.
