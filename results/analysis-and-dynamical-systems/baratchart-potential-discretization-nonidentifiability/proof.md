# Nonidentifiability in Optimal Atomic Potential Discretization (2004)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

Optimal atomic approximation of a Newtonian potential on the unit sphere does not identify the Green equilibrium distribution of the source support. In every dimension $n\geq2$, a continuum of positive measures supported on smooth surfaces with nonempty boundary has identical exterior potentials but pairwise distinct Green equilibrium distributions. Their optimal errors with at most $N$ positive atoms are attained, remain strictly positive for every finite $N$, and tend to zero; the actual numbers of atoms in optimal measures tend to infinity. A second construction has the unique optimizer $\delta_0$ for every $N$, although its source is a smooth surface measure with nonempty boundary. This refutes Baratchart's question from 2004 in its published generality. Both constructions use disconnected supports.

## Original question

Let $B=\{x\in\mathbb R^n:|x|<1\}$, where $n\geq2$. We use the fundamental kernels
$$
 e_n(z)=
 \begin{cases}
  \log(1/|z|),& n=2,\\
  |z|^{2-n},&n\geq3,
 \end{cases}
 \qquad
 p_\mu(x)=\int e_n(x-y)\,d\mu(y).
$$
Changing the positive normalization of the kernel does not change the minimizers. In a distributional sense, $-\Delta e_n=c_n\delta_0$ for a constant $c_n>0$.

For a compactly supported probability measure $\mu$ in $B$, let $\mathcal A_N$ be the set of probability measures in $B$ carried by at most $N$ points. For a continuous boundary function $F$ define
$$
 E_N(F)=\inf_{\nu\in\mathcal A_N}
              \|p_\nu-F\|_{C(\partial B)}.
$$
At the Constructive Functions Tech-04 workshop in 2004, Laurent Baratchart posed the following question, published in 2006 in [Baratchart et al. (2006)](https://emis.de/ft/18860#page=1) (Section 2, p. 511). The source $\mu$ is required to have smooth, nonvanishing density relative to surface area on a smooth compact $(n-1)$-dimensional submanifold with boundary in $B$. For an optimal atomic probability $\mu_N$ fitting $F=p_\mu|_{\partial B}$, write its unweighted counting measure as
$$
 \xi_N=\frac{1}{m_N}\sum_{y\in\operatorname{supp}\mu_N}\delta_y,
 \qquad m_N=|\operatorname{supp}\mu_N|\leq N .
$$
The question asks whether this measure

> "converges weak-* as $N$ goes to infinity, to the Green equilibrium distribution of $\operatorname{supp}\mu$ with respect to the unit ball of $\mathbb R^n$?"
>
> [Baratchart, Section 2, p. 511 (2006)](https://emis.de/ft/18860#page=1)

The fitting points need not belong to $\operatorname{supp}\mu$. Neither connectedness of the source support nor connectedness of its complement is imposed. We will use a sphere and a disjoint disk; the sphere is a closed component, and the disk gives the full source manifold a nonempty boundary.

For a compact set $K\subset B$ of positive Green capacity, its Green equilibrium distribution is the probability measure on $K$ minimizing
$$
 I_G(\lambda)=\iint G_B(x,y)\,d\lambda(x)\,d\lambda(y),
$$
where $G_B$ is the Dirichlet Green kernel of $B$ with the normalization of $e_n$.

## A continuum of indistinguishable sources

**Theorem 1.**
For every $n\geq2$ there is a family $(\mu_r)_{1/4<r<1/2}$ of source probabilities satisfying Baratchart's hypotheses, with supports $K_r$, such that:

- All $p_{\mu_r}$ have the same continuous boundary values $F$.
- $E_N(F)$ is attained and is strictly positive for every $N$, and $E_N(F)\to0$. For every sequence of minimizers $\nu_N$, the cardinalities $|\operatorname{supp}\nu_N|$ tend to infinity.
- The Green equilibrium distributions of the sets $K_r$ are pairwise distinct.

Consequently, for any fixed sequence of optimal atomic probabilities for $F$, at most one member of the family can have the Green equilibrium limit asserted in the question.

*Proof.*

*Identical boundary potentials.*
Let
$$
 A=\{(3/4,z):z\in\mathbb R^{n-1},\ |z|\leq 1/128\}
$$
and let $\rho$ be normalized surface area on this flat disk. Write $S_r=\{x:|x|=r\}$ and let $\sigma_r$ be normalized surface area on $S_r$. Set
$$
 K_r=S_r\cup A,\qquad
 \mu_r=\tfrac12\sigma_r+\tfrac12\rho.
$$
For $1/4<r<1/2$, the union is disjoint and compact in $B$. Its two smooth components have strictly positive constant densities, and its manifold boundary is $\partial A$.

For $|x|\geq1$, the function $y\mapsto e_n(x-y)$ is harmonic on a neighborhood of the closed ball of radius $r$. The mean-value property gives $p_{\sigma_r}(x)=e_n(x)$. Hence the exterior potentials all equal
$$
 F(x)=\tfrac12e_n(x)+\tfrac12p_\rho(x),\qquad |x|\geq1.
$$
We also use $F$ for the restriction of this function to $\partial B$.

*Attainment in the open ball.*
Consider a minimizing sequence
$$
 \nu_k=\sum_{i=1}^{N}a_{i,k}\delta_{y_{i,k}},
 \quad a_{i,k}\geq0,\quad\sum_{i=1}^Na_{i,k}=1,\quad y_{i,k}\in B.
$$
Zero weights may be inserted if there are fewer than $N$ atoms. Taking a subsequence, assume that all $a_{i,k}\to a_i$ and $y_{i,k}\to y_i\in\overline B$. If $a_i>0$ and $y_i\in\partial B$, then $a_{i,k}e_n(y_i-y_{i,k})\to+\infty$. The other terms cannot cancel this divergence: the kernels at boundary points are bounded below by $0$ for $n\geq3$ and by $-\log2$ for $n=2$. This contradicts the bounded errors of the minimizing sequence.

Thus every location with positive limiting weight belongs to $B$. Discard zero limiting weights and merge coincident locations to obtain $\nu\in\mathcal A_N$. Away from the finite set of discarded limiting boundary locations, $p_{\nu_k}$ converges pointwise on $\partial B$ to $p_\nu$. Consequently $|p_\nu-F|\leq E_N(F)$ there. Both functions are continuous and this set is dense in $\partial B$, so the inequality holds everywhere. The infimum is attained.

*Strictly positive errors.*
Suppose that a finite atomic probability $\nu\in\mathcal A_N$ gave zero error. By the common-potential identity, its boundary potential agrees with that of
$$
 \eta=\tfrac12\delta_0+\tfrac12\rho.
$$
The difference $p_\nu-p_\eta$ is harmonic in the exterior of $\overline B$, continuous up to its boundary, zero on $\partial B$, and tends to zero at infinity. For $n=2$, the last property follows because both measures have mass one, so the common leading logarithmic term cancels. The exterior maximum principle gives equality of the potentials throughout the exterior.

A flat compact $(n-1)$-disk does not disconnect $\mathbb R^n$: paths between the two sides of its hyperplane can cross that hyperplane outside the disk. In dimension $n\geq2$, removing finitely many additional points from a connected open subset preserves path connectedness, by local detours around those points. Thus
$$
 \Omega=\mathbb R^n\setminus
    \bigl(A\cup\{0\}\cup\operatorname{supp}\nu\bigr)
$$
is connected. Both potentials are harmonic on $\Omega$; unique continuation makes them equal throughout $\Omega$. The excluded set has Lebesgue measure zero and both potentials are locally integrable, since the fundamental kernels are locally integrable and the measures are finite with compact support. They are therefore equal as distributions. Applying $-\Delta$ gives $\nu=\eta$, which is impossible since $\rho$ is nonatomic. This proves $E_N(F)>0$.

For each fixed $r$, partition $K_r$ into finitely many measurable cells of diameter at most $\delta$ and replace the measure on each positive-mass cell by an atom of the same mass at a point of the cell. The kernel is uniformly continuous on $\partial B\times K_r$, so these finite atomic potentials converge uniformly to $F$ as $\delta\to0$. Since $\mathcal A_N\subset\mathcal A_{N+1}$, it follows that $E_N(F)\to0$. If some subsequence of exact minimizers used at most $M$ distinct points, its errors would be at least $E_M(F)>0$. Hence the number of atoms tends to infinity.

*Distinct Green equilibrium distributions.*
Write
$$
 G_B(x,y)=e_n(x-y)-H_y(x),
$$
where $H_y$ is the harmonic function in $B$ with boundary values $e_n(\zeta-y)$ for $\zeta\in\partial B$. The Green kernel is nonnegative, symmetric, and lower semicontinuous (with value $+\infty$ on the diagonal). Its singularity is integrable against surface area on a smooth $(n-1)$-dimensional compact manifold: near each point the surface area of a radius-$s$ ball is $O(s^{n-1})$. In particular, $\sigma_r$ has finite Green energy. Weak compactness of the probabilities on $K_r$ and lower semicontinuity of the kernel give a minimum-energy probability $\lambda_r$, of finite energy.

For $y\in A$ we have $|y|<4/5$, so $1/5<|\zeta-y|<2$ on the unit sphere. The maximum principle yields, for $x\in B$,
$$
 \begin{cases}
 -\log2\leq H_y(x)\leq\log5,&n=2,\\
 0\leq H_y(x)\leq 5^{n-2},&n\geq3.
 \end{cases}
$$
The disk $A$ has diameter $1/64$, whereas $|u-y|\geq1/4$ whenever $u\in S_r$ and $y\in A$. Therefore for $x,y\in A$ and $u\in S_r$,
$$
\begin{aligned}
 G_B(x,y)&\geq\log(64/5)>\log8\geq G_B(u,y)
       &&(n=2),\\
 G_B(x,y)&\geq64^{n-2}-5^{n-2}>4^{n-2}\geq G_B(u,y)
       &&(n\geq3).
\end{aligned}
$$
These bounds are uniform on the indicated sets. The strict lower-to-upper gap shows that a minimum-energy probability on $K_r$ cannot be supported entirely on $A$. Indeed, if $\lambda_r(S_r)=0$, then
$$
 J=\iint G_B(u,y)\,d\sigma_r(u)\,d\lambda_r(y)
      < I_G(\lambda_r).
$$
For $0<t<1$, the probability $(1-t)\lambda_r+t\sigma_r$ has energy
$$
\begin{aligned}
 I_G(\lambda_r)&+2t\bigl(J-I_G(\lambda_r)\bigr)\\
 &+t^2\bigl(I_G(\sigma_r)-2J+I_G(\lambda_r)\bigr).
\end{aligned}
$$
Both energies and $J$ are finite, and the linear coefficient is negative. Sufficiently small $t>0$ decreases the energy, a contradiction. Thus $\lambda_r(S_r)>0$.

If $s\ne r$, then $S_r\cap K_s=\varnothing$, so $\lambda_s(S_r)=0$. This proves that the Green equilibrium distributions are pairwise distinct.

*Failure of the limit.*
The minimization problem depends only on the common function $F$, rather than on $r$. Fix any sequence of exact minimizers $\nu_N$ of that problem. Its normalized counting measures cannot converge weak-* to two distinct probabilities. Therefore at most one radius can have the asserted Green equilibrium limit for this sequence. All other radii refute the universal assertion, despite strictly positive finite-order errors and the unbounded number of distinct fitting points.

∎

In particular, no rule that chooses optimal discretizations solely from the observed boundary function can guarantee the asserted limit for every source satisfying the published hypotheses. The theorem does not determine the actual limit, if any, of the common optimal counting measures.

## An explicit unique optimizer

The next example refutes even the interpretation that each source might admit *some* sequence of optimizers with the asserted limit.

**Theorem 2.**
For every $n\geq2$, there is a probability $\mu$ satisfying Baratchart's smoothness and nonempty-boundary assumptions such that $\delta_0$ is the unique optimizer in $\mathcal A_N$ for every $N\geq1$, but $\delta_0$ is not the Green equilibrium distribution of $\operatorname{supp}\mu$.

*Proof.*

Let $r=1/2$ and let $D$ be the centered closed $(n-1)$-disk of radius $r/2$ in the hyperplane $x_1=0$. Denote its normalized area by $\rho_D$. This disk is disjoint from $S_r$.

For $y\in D$, let $\omega_y^r$ be harmonic measure of the radius-$r$ ball at $y$. Its Poisson density relative to normalized surface area $\sigma_r$ on $S_r$ is
$$
 k_y(\zeta)=\frac{(r^2-|y|^2)r^{n-2}}{|\zeta-y|^n},
 \qquad \zeta\in S_r.
$$
It integrates to one and is bounded by $2^n$, because $|\zeta-y|\geq r/2$. Let $\theta=\int_D\omega_y^r\,d\rho_D(y)$. The measure $\theta$ has smooth positive density on $S_r$, bounded by $2^n$; smoothness follows by differentiating the kernel, whose denominator stays uniformly away from zero.

Put $\varepsilon=2^{-n-1}$ and define
$$
 \mu=\sigma_r-\varepsilon\theta+\varepsilon\rho_D .
$$
This is a probability, with density at least $1/2$ relative to $\sigma_r$ on the sphere and strictly positive constant density on the disk. Its support $S_r\cup D$ is a smooth compact manifold with nonempty boundary.

For $x\in\partial B$, the function $y\mapsto e_n(x-y)$ is harmonic throughout the radius-$r$ ball. The harmonic-measure representation gives $p_\theta(x)=p_{\rho_D}(x)$, while the mean-value property gives $p_{\sigma_r}(x)=e_n(x)$. Consequently $p_\mu=p_{\delta_0}$ on $\partial B$, and $\delta_0$ gives optimal error zero for every $N$.

If a finite atomic probability $\nu$ had the same boundary potential, the exterior maximum principle followed by unique continuation off the finitely many source points would again give equality of locally integrable potentials as distributions. Taking $-\Delta$ yields $\nu=\delta_0$. This proves uniqueness. The Green equilibrium on $S_r\cup D$ has finite energy by the trial probability $\sigma_r$, whereas $\delta_0$ has infinite Green energy. Therefore the counting measures, all equal to $\delta_0$, do not converge to that equilibrium.

∎

Theorem 1 is the nondegenerate obstruction; Theorem 2 shows that ambiguity in selecting minimizers cannot repair the original assertion. Neither theorem addresses an additional requirement of connected or nonseparating source support.

## Related Work

The mean-value identity for spherical shells, Poisson balayage, uniqueness for finite atomic sources, and the energy-variation principle are classical potential theory. General nonuniqueness of inverse potential problems is also classical. The specific issue here is whether the unweighted counting measures of optimal positive atomic probabilities must recover the Green equilibrium of the generating smooth surface. The two constructions distinguish that question from mere nonuniqueness of inverse data: one has no exact fit at any finite order and its equilibrium target varies over a continuum, while the other has a unique optimizer and nonempty manifold boundary.

[Baratchart, Leblond, Mandréa and Saff (1999)](https://doi.org/10.1088/0266-5611/15/1/012) studied meromorphic approximation for planar cracks. [Baratchart, Mandréa, Saff and Wielonsky (2006)](https://doi.org/10.1016/j.matpur.2005.12.001) (Section 6) relate poles of meromorphic approximants of complexified crack data to Green equilibrium on a hyperbolic geodesic arc. [Baratchart, Leblond and Marmorat (2006)](https://www-sop.inria.fr/members/Juliette.Leblond/Papiers/pp41-53.pdf) (Theorem 4.3) use two-dimensional meromorphic approximation to locate branch points arising from finite point sources in a three-dimensional ball. Those problems use analytic continuation and derivative or overdetermined data, rather than the positive scalar boundary-potential fitting problem considered here.

[Baratchart and Yattselev (2009)](https://arxiv.org/abs/0806.4681v1) (Theorem 2.1) prove Green-equilibrium convergence of the poles for meromorphic approximation of certain complex Cauchy transforms supported on a real segment. [Baratchart, Stahl and Yattselev (2012)](https://arxiv.org/abs/1108.4363v1) identify the limiting pole distribution of best rational approximants using a compact cut of minimum Green capacity. Their later result [Baratchart–Stahl–Yattselev (2024)](https://arxiv.org/abs/2405.16308v1) (Theorems 2.1 and 2.3) treats $n$th-root optimal rational approximation to functions with finitely branching or polar singularities. The minimal analytic-continuation cut in those problems is not an arbitrary generating positive measure's support.

[Baratchart, Villalobos Guillén and Hardin (2021)](https://arxiv.org/abs/2006.09072v2), p. 4, already emphasize noninjectivity and geometric restrictions for the inverse problem in divergence form. Recent work of Baratchart, Hardin and Villalobos Guillén ([2025/2026](https://arxiv.org/abs/2505.00710v2), [2026](https://arxiv.org/abs/2610.11719v2)) treats total-variation-regularized inverse problems for vector-valued measures with prescribed supports. Their 2026 uniqueness result uses, among other conditions, slenderness of the support, which for compact sets means Lebesgue-null with connected complement. This explicitly excludes the separating sphere components used here, and concerns a different forward operator and objective. These works do not assert the scalar node-count convergence of Baratchart's original question.

## AI Usage
OpenAI Dot developed the constructions, searched the related literature, and prepared this note.

## AI Reviewers
A separate OpenAI Dot reviewer independently checked the original formulation, the existence of exact minimizers, the potential-theoretic and Green-energy arguments, and the related literature. This is AI review, not human peer review or formal verification.

## References

1. L. Baratchart, A. Martínez-Finkelshtein, D. Jimenez, D. S. Lubinsky, H. N. Mhaskar, I. Pritsker, M. Putinar, N. Stylianopoulos, V. Totik, P. Varju, and Y. Xu. [Open problems in constructive function theory](https://emis.de/ft/18860). *Electronic Transactions on Numerical Analysis* 25 (2006), 511–525.
2. L. Baratchart, J. Leblond, F. Mandréa, and E. B. Saff. How can the meromorphic approximation help to solve some 2D inverse problems for the Laplacian? *Inverse Problems* 15 (1999), 79–90. [DOI:10.1088/0266-5611/15/1/012](https://doi.org/10.1088/0266-5611/15/1/012).
3. L. Baratchart, F. Mandréa, E. B. Saff, and F. Wielonsky. 2-D inverse problems for the Laplacian: a meromorphic approximation approach. *Journal de Mathématiques Pures et Appliquées* 86 (2006), 1–41. [DOI:10.1016/j.matpur.2005.12.001](https://doi.org/10.1016/j.matpur.2005.12.001).
4. L. Baratchart, J. Leblond, and J.-P. Marmorat. [Inverse source problem in a 3D ball from best meromorphic approximation on 2D slices](https://www-sop.inria.fr/members/Juliette.Leblond/Papiers/pp41-53.pdf). *Electronic Transactions on Numerical Analysis* 25 (2006), 41–53.
5. L. Baratchart and M. L. Yattselev. Meromorphic approximants to complex Cauchy transforms with polar singularities. *Sbornik: Mathematics* 200 (2009), 1261–1297. [DOI:10.1070/SM2009v200n09ABEH004037](https://doi.org/10.1070/SM2009v200n09ABEH004037), [arXiv:0806.4681v1](https://arxiv.org/abs/0806.4681v1).
6. L. Baratchart, H. Stahl, and M. Yattselev. Weighted extremal domains and best rational approximation. *Advances in Mathematics* 229 (2012), 357–407. [DOI:10.1016/j.aim.2011.09.005](https://doi.org/10.1016/j.aim.2011.09.005), [arXiv:1108.4363v1](https://arxiv.org/abs/1108.4363v1).
7. L. Baratchart, H. Stahl, and M. Yattselev. $n$-th root optimal rational approximants to functions with polar singular set (2024). [arXiv:2405.16308v1](https://arxiv.org/abs/2405.16308v1).
8. L. Baratchart, C. Villalobos Guillén, and D. P. Hardin. Divergence-free measures in the plane and inverse potential problems in divergence form (2021). [arXiv:2006.09072v2](https://arxiv.org/abs/2006.09072v2).
9. L. Baratchart, D. P. Hardin, and C. Villalobos Guillén. Notes on the discretization of TV-norm regularized inverse potential problems (2026). [arXiv:2505.00710v2](https://arxiv.org/abs/2505.00710v2).
10. L. Baratchart, D. P. Hardin, and C. Villalobos Guillén. Uniqueness for TV-regularized inverse problems with source in divergence form (2026). [arXiv:2610.11719v2](https://arxiv.org/abs/2610.11719v2).
