## Question

Gardner's 2013 lecture slide 9 (Gardner 2013) explicitly asks:

> Are there finite sets of directions in $\mathbb R^3$ such that a convex body is determined by its 2-dimensional X-rays orthogonal to these directions?

The question is repeated in a 2021 lecture mirror (Gardner 2021). We use this exact formulation, not the distinct problem of determination by five parallel *line* X-rays in $\mathbb R^3$. For a proper linear subspace $S\subset\mathbb R^d$, write $$X_SK(z)=\mathcal H^{\dim S}(K\cap(z+S)),\qquad z\in S^\perp.$$ We prove pointwise equality of the full functions, not merely equality almost everywhere.

## Proof

::: theorem
**Theorem 1**. *Let $S_1,\ldots,S_m\subsetneq\mathbb R^d$ be a nonempty finite family of linear subspaces, each of dimension at least $2$, with $S_i\cap S_j\ne\{0\}$ for $i\ne j$. There are distinct origin-symmetric compact full-dimensional convex bodies $K^+,K^-$ with $C^\infty$ boundaries and everywhere positive Gauss curvature such that $X_{S_i}K^+=X_{S_i}K^-$ for all $i$.*
:::

In particular the hypotheses always hold for hyperplanes when $d\ge3$, or for $k$-planes when $2k>d$ and $2\le k<d$.

::: proof
*Proof.* Choose orthonormal vectors $e_1,e_3$ such that the two coordinate forms $e_1\cdot,e_3\cdot$ are independent on every $S_i$ and $e_3$ is nonorthogonal to every nonzero $S_i\cap S_j$. Indeed, first choose $e_3$ outside the finitely many orthogonal complements of these subspaces and of the $S_i$; then choose $e_1\in e_3^\perp$ nonorthogonal to each $S_i\cap e_3^\perp$, which has positive dimension.

Put $t_i=3^{i-1}$, and choose vectors $$\begin{array}{lll}
v_i\in S_i,&e_1\cdot v_i=t_i,&e_3\cdot v_i=0,\\
w_i\in S_i,&e_1\cdot w_i=0,&e_3\cdot w_i=2\delta t_i,\\
b_{ij}\in S_i\cap S_j,&&e_3\cdot b_{ij}=2t_it_j\quad(i<j),
\end{array}$$ where $\delta>0$ will be small and the $w_i$ are $\delta$ times fixed vectors. For $s\in\{-1,1\}^m$, set $$\begin{split}
p_s&=\sum_i s_iv_i,\qquad a_s=\sum_i s_it_i,\qquad
q_s=\Big(\sum_i t_i^2\Big)e_3+\sum_{i<j}s_is_jb_{ij},\\
x_s&=\delta p_s+\delta^2q_s,\quad
n_s=2\delta a_se_1-e_3,\quad
T_s=I+\Big(\sum_i s_iw_i\Big)e_1^T .
\end{split}$$ The scalars $a_s$ are distinct by the base-three choice. Since $e_3\cdot q_s=a_s^2$, for $r\ne s$ $$n_s\cdot(x_r-x_s)
=-\delta^2(a_r-a_s)^2
 +2\delta^3a_s e_1\cdot(q_r-q_s)<0$$ for a sufficiently small common $\delta$. Thus all labeled points are strictly exposed in their convex hull.

Write $s^i$ for the label obtained by flipping $s_i$, $\pi_i$ for the orthogonal projection onto $S_i^\perp$, and $w_s=\sum_i s_iw_i$. The construction gives $$\pi_i x_s=\pi_i x_{s^i},\qquad \pi_iT_s=\pi_iT_{s^i},
\qquad \det T_s=1,\qquad T_s^{-T}(-e_3)=n_s. \tag{1}$$ Indeed, every changed term of $p_s,q_s,w_s$ lies in $S_i$, and $e_1\cdot w_s=0$ gives $T_s^{-1}=I-w_se_1^T$.

Translate all points by $-Re_3$ to obtain $x'_s$; take $R$ large enough that their heights are below $-1$ and $$n_s\cdot(-x'_r-x'_s)=-n_s\cdot(x_r+x_s)-2R<0$$ for all $r,s$. Hence the doubled set $\{x'_s,-x'_s\}_s$ consists of distinct points, each strictly exposed by $n_s$ or $-n_s$. In particular $n_s\cdot(-x'_s)<0$.

For a common sufficiently small $\kappa>0$, put $$Q_*(y)=-e_3\cdot y+\kappa |y|^2,\qquad
Q_s(x)=Q_*(T_s^{-1}(x-x'_s)).$$ At $x'_s$, $Q_s=0$ and all other members of the family $\{Q_r(x),Q_r(-x)\}_r$ are strictly negative: the linear terms have just-proved strict gaps, and there are only finitely many points. At $0$ every function is strictly negative. The analogous assertions hold at $-x'_s$.

For a finite vector $z$ of real arguments define a smooth maximum $$M_\eta(z)=\int\max_j(z_j+u_j)\,\rho_\eta(u)\,du$$ with $\rho_\eta$ a nonnegative smooth permutation-invariant probability density supported on $[-\eta,\eta]^N$ and of mean zero (take a product of identical even smooth densities). This convolution is smooth, convex, coordinatewise nondecreasing, and translation equivariant: $M_\eta(z+c\mathbf1)=M_\eta(z)+c$. It lies between $\max z$ and $\max z+\eta$, and is exactly $z_j$ whenever $z_j> \max_{k\ne j}z_k+2\eta$. With sufficiently small $\eta$, the function $$F(x)=M_\eta\big((Q_s(x),Q_s(-x))_s\big)$$ is even, agrees with the designated quadratic in a neighborhood of each labeled point, and satisfies $F(0)<0$. Moreover $D^2F\ge\lambda I$ for some $\lambda>0$: all quadratics have this common lower Hessian bound and subtracting $\lambda |x|^2/2$ inside $M_\eta$ preserves convexity by monotonicity and translation equivariance. The function is coercive.

Choose $r>0$ small enough that the sets $x'_s+T_s\overline B_r$ and their negatives are pairwise disjoint, avoid zero, and lie in the designated exact-quadratic neighborhoods. Let $b\ge0$ be a smooth bump supported in $B_r$, with $b(0)>0$, and put $b_s(x)=b(T_s^{-1}(x-x'_s))$. Scale its amplitude so the Hessian norm of each transported bump is at most $\lambda/2$. For parity $\chi(s)=\prod_i s_i$, set $$F_\pm=F+\sum_{\chi(s)=\pm1}(b_s(x)+b_s(-x)),
\qquad K^\pm=\{F_\pm\le0\},\quad K^0=\{F\le0\}.$$ Both perturbed functions are even, coercive, smooth, and have Hessian at least $\lambda I/2$ by disjointness. They are negative at zero. Therefore their zero sublevels are origin-symmetric full-dimensional compact convex bodies. Their boundary gradients are nonzero (a critical point of a differentiable convex function minimizes it), and the Hessian restricted to the tangent spaces gives positive second fundamental forms. This proves all regularity assertions.

The exact removed set is $$K^0\setminus K^\pm=
\bigsqcup_{\chi(s)=\pm1}
\big[(x'_s+T_sD)\sqcup -(x'_s+T_sD)\big],
\quad
D=\{y:Q_*(y)\le0<Q_*(y)+b(y)\}.                     \tag{2}$$ Indeed, on each support the original $F$ is exactly the corresponding quadratic, and outside the support nothing changes. The strict inequality in $D$ includes the correct boundary convention for every affine fiber. At each labeled point, just one parity body removes it, so the two bodies are distinct.

For each $i$, flipping $s_i$ bijects the two parity classes. The affine map $$x\longmapsto x'_{s^i}+T_{s^i}T_s^{-1}(x-x'_s)$$ takes one cap in (2) to its paired cap. By (1) (unchanged under common translation), it preserves $\pi_i x$ and has determinant one. In orthogonal coordinates $S_i\oplus S_i^\perp$ its linear part has block form $\left(\begin{smallmatrix}A&*\\0&I\end{smallmatrix}\right)$ with $\det A=1$, hence preserves $\dim S_i$-volume on *every* affine fiber. Central conjugation does the same for the reflected caps. Subtract the matched disjoint cap volumes from $X_{S_i}K^0$ to conclude. ◻
:::

## Related work and scope

Classical discrete tomography switching components (Gardner and Gritzmann 1997) preserve prescribed projections of finite point sets; an ordinary affine switching cube need not have all its points exposed. The quadratic lift and the simultaneous determinant-one affine cap matches are needed here to preserve both convexity and exact continuous fiber volumes. Gardner--McMullen's finite determination results (Gardner and McMullen 1980) concern line X-rays; there is no contradiction. The original book's numbered Problem 2.2 refers to the distinct five-line-X-ray question (Disser and Skiena 2018), so we cite the exact author lecture formulation. We do not make a claim about adaptive direction selection, analytic boundaries, or arbitrary families of lower-dimensional subspaces lacking pairwise intersections. The targeted modern literature and solved-problem corpus searches found no direct match; no absolute priority claim is made.

## AI Usage {#ai-usage .unnumbered}

OpenAI Dot (Astra 6.2 Ultra) independently developed the switching lift, affine-cap construction and smooth symmetric version, checked the exact source and conducted the priority screen. The note was prepared within the SLOP project. No formal proof-assistant verification is claimed.

## AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot root reviewer independently checked the strict support construction, smooth maximum, Hessian estimates, symmetry, and exact fiber-volume matching for the full pairwise-intersection theorem, and checked the author's exact lecture question. This is AI review, not external human peer review.

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-disser2018 .csl-entry}
Disser, Yann, and Steven S. Skiena. 2018. "Geometric Reconstruction Problems." In *Handbook of Discrete and Computational Geometry*, 3rd ed. <https://www2.mathematik.tu-darmstadt.de/~disser/pdfs/DisserSkiena18.pdf#page=5>.
:::

::: {#ref-gardner2013 .csl-entry}
Gardner, Richard J. 2013. "Unsolved Problems i." <https://aimath.org/pastworkshops/talks/gardner_richard.pdf#page=9>.
:::

::: {#ref-gardner2021 .csl-entry}
---------. 2021. "Geometric Tomography." <https://slidetodoc.com/geometric-tomography-richard-gardner-5252021-1-the-xray/>.
:::

::: {#ref-gg1997 .csl-entry}
Gardner, Richard J., and Peter Gritzmann. 1997. "Discrete Tomography: Determination of Finite Sets by x-Rays." *Transactions of the American Mathematical Society* 349 (6): 2271--95. <https://doi.org/10.1090/S0002-9947-97-01741-8>.
:::

::: {#ref-gm1980 .csl-entry}
Gardner, Richard J., and Peter McMullen. 1980. "On Hammer's x-Ray Problem." *Journal of the London Mathematical Society* 21: 171--75.
:::

::: {#ref-kravatskiy2026slop .csl-entry}
Kravatskiy, Alexey, and Ivan Oseledets. 2026. "SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale." <https://mathnotslop.github.io/overview/>.
:::
:::
