# The question

In (Ramm 2006, Problem 2, p. 2), Ramm asks whether the system $$Lu+av=0,\qquad Mv-bu=0,\qquad u|_{\partial D}=v|_{\partial D}=0$$ has only the zero solution when $D\subset\mathbb R^n$ is bounded with smooth connected boundary, $n>1$, $L,M$ are strictly positive selfadjoint real second-order elliptic Dirichlet operators and $a,b$ are smooth strictly positive functions. The same problem appears in (Ramm 2009, 2). In (Ramm 2025, sec. 2), Ramm proves uniqueness for constant positive couplings and asks about variable nonnegative couplings in dimension three.



**Theorem 1**. *For every $n\ge2$ there is a counterexample on the unit ball with $C^\infty$ coefficients and strictly positive $C^\infty$ couplings on its closure.*



# Proof

Let $H=-\Delta$ with Dirichlet boundary condition and write $G$ for its Green kernel. At distinct interior points it is continuous, symmetric and positive. As one argument approaches the other fixed interior point, $G$ tends to $+\infty$, by the fundamental-solution singularity and smooth correction.

If $\Phi$ is a smooth diffeomorphism of the ball equal to the identity near the boundary, let $w=|\det D\Phi|^{1/2}$ and $U_\Phi h=w(h\circ\Phi)$. This is unitary on $L^2$. The conjugate $U_\Phi H U_\Phi^{-1}$ is real, smooth, uniformly elliptic and strictly positive selfadjoint, with domain $H^2\cap H^1_0$. Formal selfadjointness writes it in symmetric divergence form plus a real smooth zeroth-order coefficient. Its Green kernel is $w(x)w(y)G(\Phi x,\Phi y)$, by change of variables.

Choose distinct interior sites $A_1,A_2,B_1,B_2$. A diffeomorphism as above can map these onto any ordered list of four distinct interior targets: move the points successively by compactly supported time-dependent vector fields along smooth paths avoiding the other occupied sites, using intermediate locations if necessary. The punctured interior is path connected since $n\ge2$.

Use two separated interior anchors. For $L$, place the image of $A_i$ at anchor $i$ and that of $B_i$ arbitrarily close to it. For $M$, instead place $A_i,B_{3-i}$ together near anchor $i$, with $A_i$ at the anchor. Set $$D_L=(G_L(B_i,A_j))_{i,j=1}^2,\qquad
 D_M=(G_M(A_i,B_j))_{i,j=1}^2 .$$ Before the positive row and column multipliers from $w$, the two paired entries tend to infinity and the other entries stay bounded. Thus we can arrange $\det D_L>0>\det D_M$. The product $D_MD_L$ has two distinct real eigenvalues of opposite signs.

Take smooth nonnegative bumps of integral one in $\epsilon$-balls about each site, all disjoint. Let $a_0$ be the sum of the two $A$-bumps and $b_0$ the sum of the two $B$-bumps. Write $X=L^2(a_0\,dx)$ and $Y=L^2(b_0\,dx)$. Let $C_L:X\to Y$ and $C_M:Y\to X$ be the corresponding Green integral maps against the indicated domain measures. On each cross pair of supports their kernels tend uniformly to the corresponding entries of $D_L,D_M$ as $\epsilon\to0$. The total mass of either measure is two, so the operator norm errors relative to the block-constant kernels tend to zero by the Hilbert–Schmidt bound. Each block-constant map takes values in the span of the two target indicators and vanishes on the orthogonal complement of the source indicators. The indicators are orthonormal, so their product on $X$ is represented by $D_MD_L$ on this span and is zero on its orthogonal complement.

Choose a small disk centered at the negative eigenvalue of $D_MD_L$, contained in the open left half-plane and disjoint from zero and the other eigenvalue. The resolvent bound on its boundary for the block-constant product is independent of $\epsilon$. For all sufficiently small $\epsilon$, the resolvents of $C_MC_L$ exist there by the Neumann series and the Riesz projections converge in norm to their rank-one comparison projections. Two projections at norm distance less than one have the same finite rank, so the disk encloses precisely one simple eigenvalue. It is real by conjugation symmetry.

Fix one such $\epsilon$. On unweighted $L^2$ write $K_0=M^{-1}b_0L^{-1}a_0=S J$, where $J:L^2\to X$ restricts and $Sh=M^{-1}(b_0 C_Lh)$. These maps are bounded; for example $\|b_0 g\|_2^2\le\|b_0\|_\infty\|g\|_Y^2$. The reversed product $JS$ is $C_MC_L$. At every nonzero eigenvalue the intertwining factors inject each generalized eigenspace into the other, since the product is invertible there. Hence the simple negative eigenvalue is also an eigenvalue of $K_0$.

Now set $a=a_0+\delta$, $b=b_0+\delta$ with $\delta>0$. The compact operator $K=M^{-1}bL^{-1}a$ converges in norm to $K_0$ as $\delta\to0$. The same Riesz projection argument gives a simple negative eigenvalue $\lambda$ with a nonzero real eigenvector $v$. Put $\widetilde a=-a/\lambda$ and $u=-L^{-1}\widetilde a\,v$. Then $Lu+\widetilde a\,v=0$ and $Mv=bu$. The couplings are strictly positive on the closure, $u,v$ satisfy the Dirichlet conditions, and elliptic bootstrapping yields smoothness up to the boundary. Since $v\ne0$, this proves the theorem.

# Scope and related work

The construction uses the independence of the two elliptic operators and does not change Ramm’s positive result for constant couplings. It does not concern the one-dimensional setting discussed in (Ramm 2006). The targeted literature search found the explicit 2025 reprise but no earlier counterexample under these hypotheses; no claim of absolute priority is made.

# AI Usage

A research agent located the original and revised questions and developed the Green-kernel pairing, finite-rank approximation and elliptic reconstruction. AI prepared this exposition.

# AI Reviewers

A separate reviewing agent checked the original hypotheses, unitary kernel formula, signs of the pairing determinants, norm perturbations, product reversal and elliptic regularity.





Ramm, Alexander G. 2006. “Three Open Problems in Analysis.” <https://arxiv.org/abs/math/0603631>.





———. 2009. “Some Open Problems in Analysis.” *Australian Journal of Mathematical Analysis and Applications* 6 (1): Article 15. <https://ajmaa.org/searchroot/files/pdf/v6n1/v6i1p15.pdf>.





———. 2025. “A Uniqueness Result for a Coupled System of Elliptic PDEs.” *Annals of Mathematics and Physics* 8: 71–72. <https://doi.org/10.17352/amp.000148>.




