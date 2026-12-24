# The questions

For a convex body $K\subset\mathbb R^n$, $n\ge2$, and $E\in G_{n,k}$ (the Grassmannian of linear $k$-planes), define $$A_E(x)=|K\cap(x+E)|_k,\quad M_E=\max_{y\in K}A_E(y),\qquad
 f_{m,k}(K)=\max_{x\in K}\min_{E\in G_{n,k}}\frac{A_E(x)}{M_E}.$$ Fradelizi established the sharp lower bound $f_{m,k}(K)\ge((k+1)/(n+1))^k$, attained by simplices. His 1998 thesis [@fradelizi98 p. 67], followed by Remark 1 in [@fradelizi00 p. 2738], conjectures that simplices are the only minimizers.

His 2000 paper also defines $$K_j(t)=\{x\in K:|K\cap(x+E)|_j\ge t\ \text{for every }E\in G_{n,j}\}.$$ For $C^2$ boundary and positive curvature, Remark 3 on p. 2739 conjectures $$\lim_{t\downarrow0}\frac{|K|-|K_j(t)|}{t^{2/j}}
 =\frac{1}{2v_j^{2/j}}\int_{\partial K}
 \left(\prod_{i=1}^{j}\kappa_i(x)\right)^{1/j}\,dA(x), \tag{1}$$ where $v_j$ is the Euclidean unit $j$-ball volume and $\kappa_1\ge\cdots\ge\kappa_{n-1}>0$ are the principal curvatures. The author proved the endpoints $j=1,n-1$. We answer both questions.

# All extremizers

Put $N=n+1$, $s=k+1$, $p=s/N$. Homogenize $K$ to the closed pointed full-dimensional cone $$C=\{(\lambda x,\lambda):x\in K,\ \lambda\ge0\}.$$ Let $C=C_1\oplus\cdots\oplus C_m$ be its finest linear direct-sum decomposition into nonzero indecomposable cones, with $U_i=\operatorname{span}C_i$ and $r_i=\dim U_i$. In particular $\sum r_i=N$. Set $$\mathcal H=\{S\subseteq\{1,\dots,m\}:\textstyle\sum_{i\in S}r_i=s\}.$$

::: theorem
**Theorem 1**. *Equality $f_{m,k}(K)=p^k$ holds if and only if $\mathcal H$ admits a probability distribution under which every index has inclusion probability $p$. In particular, simplex uniqueness holds exactly for $k=1$ or $k\ge n-2$.*
:::

::: proof
*Proof.* Existence of the decomposition follows by recursively splitting decomposable factors, as dimensions decrease. Each $C_i=C\cap U_i$ is a face: projecting a sum of two elements of $C$ lying in $C_i$ onto any other pointed factor gives two elements summing to zero, hence both zero. For any other binary direct split $C=D\oplus D'$, the face property gives $C_i=(C_i\cap D)\oplus(C_i\cap D')$. Indecomposability forces $C_i$ wholly into one summand. Every binary split thus groups the finest factors, and mutual refinement proves uniqueness up to order.

Write $h(z)=z_N$. The height-one bases $K_i$ of $C_i$ have dimension $r_i-1$, and $K$ is their affine join (identifying height one with $\mathbb R^n$). Decompose $(x,1)=\sum z_i$, $z_i\in C_i$, and set $\lambda_i(x)=h(z_i)$. These unique nonnegative affine weights sum to one. Positive weights combined with relative interior points of all bases give interior points of $K$, since the direct sum of the relative interiors is the interior of $C$.

For $S\in\mathcal H$ let $K_S$ be the join of its bases, of dimension $s-1=k$, with direction $E_S$. A parallel section through $x$ fixes the complementary homogeneous component and the total weight $\lambda_S=\sum_{i\in S}\lambda_i$. It is a translate of $\lambda_S(x)K_S$, including a singleton at zero scale, and maximum scale one is attained on $K_S$. Therefore $$F_{E_S}(x)=\lambda_S(x),\qquad F_E(x)=(A_E(x)/M_E)^{1/k}. \tag{2}$$ For the centroid $g$, Fradelizi's 1997 theorem [@fradelizi97 Theorem 1] gives $F_E(g)\ge p$, with equality if and only if $K$ is the affine join of a $k$-dimensional base in direction $E$ and an $(n-k-1)$-dimensional body in a complementary skew affine space. Such a genuine join gives a binary direct-sum split of $C$. Hence the directions active at $g$, satisfying $F_E(g)=p$, are precisely the $E_S$ for $S\in\mathcal H$.

If the required distribution exists, (2) gives $\mathbb E_S F_{E_S}(x)=p\sum_i\lambda_i(x)=p$ for every $x$, proving extremality by the prior centroid lower bound.

Conversely, $F_E(x)$ is jointly continuous for interior $x$ and varying $E$: identify nearby planes by rotations tending to the identity; compactness gives the upper Hausdorff limit, while shrinking a section toward its interior center gives the lower limit. Section volumes converge. Maximum $M_E$ is upper semicontinuous by compactness of maximizing centers and the upper limit, also at boundary centers. It is lower semicontinuous because moving a maximal section at $x$ toward $g$ to $(1-\delta)x+\delta g$ retains volume at least $(1-\delta)^k M_E$, and such interior sections vary continuously. Thus the positive $M_E$ is continuous.

If $\mathcal H$ is empty, compactness gives $\min_E F_E(g)>p$. Otherwise, if the asserted distribution does not exist, the convex hull of its indicator vectors contains no constant vector: dotting with $(r_i)$ forces that constant to be $p$. Strict separation after projecting onto the hyperplane $\{\sum d_i=0\}$ yields $d$ in this hyperplane with $\sum_{i\in S}d_i>0$ for every $S\in\mathcal H$. All weights at $g$ are positive. Choose interior $x'$ with weights $\lambda_i(g)+\varepsilon d_i$ for small $\varepsilon>0$. Equation (2) gives $F_E(x')>p$ on all active directions and continuity extends this to their neighborhood. On the compact complement, $F_E(g)\ge p+\eta$ for some $\eta>0$. By Brunn--Minkowski each $F_E$ is concave in $x$. At $(1-\tau)g+\tau x'$ for small $\tau>0$, this gives improvement strictly over $p$ in every direction: use both endpoints on the neighborhood and $(1-\tau)(p+\eta)>p$ on its complement. Compactness gives strict improvement of the minimum. This proves the criterion.

Rank-two indecomposable factors are impossible: their base is a segment, so their cone is the direct sum of the two endpoint rays. A simplex has only rank-one factors, balanced by uniform $s$-element subsets. A nonsimplex has a factor of rank $r_i\ge3$. Balance must include and exclude that index with positive probability, so $r_i\le\min(s,N-s)$; this requires $2\le k\le n-3$.

For every such pair, take the affine join of a planar disk and $N-3$ point factors in independent homogeneous subspaces. The disk is an indecomposable rank-three factor, as a decomposable rank-three cone is simplicial. Include it with probability $p$, filling out the subset by uniformly choosing $s-3$ point factors if included and $s$ otherwise. These counts are feasible, and the inclusion probability of each point is $(p(s-3)+(1-p)s)/(N-3)=p$. Hence this nonsimplex is extremal. The disk can also be replaced by any nonsimplicial planar polygon. ◻
:::

A particularly simple five-dimensional counterexample at $k=2$ is the join of two skew planar disks. Their respective normalized section areas are $\lambda^2$ and $(1-\lambda)^2$, whose minimum is at most $1/4$ at every point, exactly the known lower bound.

# The sectional-body asymptotic

::: theorem
**Theorem 2**. *Equation (1) holds for every $1\le j\le n-1$ under the stated $C^2$ positive-curvature hypothesis.*
:::

::: proof
*Proof.* Let $m_j(z)=\min_E|K\cap(z+E)|_j$. We prove uniformly for $x\in\partial K$ and $\delta\downarrow0$, $$m_j(x-\delta\nu(x))
 =\frac{v_j(2\delta)^{j/2}}{\sqrt{\prod_{i=1}^j\kappa_i(x)}}(1+o(1)), \tag{3}$$ where $\nu$ is the outer normal. The principal curvatures have uniform positive upper and lower bounds. In local orthonormal coordinates $(y,a)$ at $x$ pointing inward vertically, the boundary is a graph $\varphi_x(y)$ with Hessian $B_x$ at zero, of eigenvalues $\kappa_i(x)$. For fixed sufficiently small $\eta>0$, in uniformly small charts, $$\tfrac12 y^\top(B_x-\eta I)y\le\varphi_x(y)
 \le\tfrac12y^\top(B_x+\eta I)y.$$ This follows from $C^2$ regularity and compactness. Strict convexity ensures that the entire cap of sufficiently small normal depth lies in the chart, uniformly; otherwise compactness would yield a distinct point in a supporting plane at a limiting boundary point. A horizontal $j$-plane along the top $j$ principal directions through $(0,\delta)$ gives $$m_j(x-\delta\nu)\le
 v_j(2\delta)^{j/2}/\sqrt{\prod_{i=1}^j(\kappa_i(x)-\eta)}. \tag{4}$$ For the lower bound inscribe the ellipsoid $$y^\top(B_x+\eta I)y/r+(a-r)^2/r^2\le1$$ with uniformly small fixed $r>0$. It fits within the local chart and its lower graph is at least $\tfrac12y^\top(B_x+\eta I)y$ by $1-\sqrt{1-u}\ge u/2$, hence it lies in $K$. Put $D_x=\operatorname{diag}((B_x+\eta I)/r,1/r^2)$. For any orthonormal frame $U$ of a $j$-section through $(0,\delta)$, put $M=U^\top D_xU$ and $w=U^\top e_n$. Completing the square gives its ellipsoid volume as $$\frac{v_j}{\sqrt{\det M}}\left(\frac{2\delta}{r}
 -\frac{\delta^2}{r^2}+\frac{(r-\delta)^2}{r^4}w^\top M^{-1}w\right)^{j/2}. \tag{5}$$ On minimizing sections of $K$, (4) forces their volumes and hence (5) uniformly to zero. The matrix eigenvalue bounds for fixed $r,\eta$ are uniform, so (5) implies $|w|\to0$ uniformly. Such frames approach horizontal frames: orthonormalize their horizontal projections by $(I-ww^\top)^{-1/2}$. By eigenvalue interlacing the determinant for a horizontal frame is at most the product of the top $j$ horizontal eigenvalues of $D_x$; the perturbation is uniformly $o(1)$. Therefore, along minimizing sections, $$\det M\le r^{-j}\prod_{i=1}^j(\kappa_i(x)+\eta)+o(1).$$ Dropping the nonnegative last term of (5) gives a uniform lower asymptotic bound with $\kappa_i+\eta$ instead of $\kappa_i-\eta$ in (4). Letting $\eta\downarrow0$ establishes (3).

Finally $m_j(z)\ge v_j\operatorname{dist}(z,\partial K)^j$ by the centered ball contained in $K$. The removed region $K\setminus K_j(t)$ is thus in an arbitrarily thin inward collar for small $t$. Compact embedded $C^2$ boundary has unique normal coordinates $x-\delta\nu(x)$ in a uniform collar, with Jacobian $\prod_{i=1}^{n-1}(1-\delta\kappa_i)=1+o(1)$ uniformly. Put $b_j(x)=v_j2^{j/2}/\sqrt{\prod_{i=1}^j\kappa_i(x)}$. For every small $\epsilon>0$, (3) squeezes the removed region between normal collars of depths $$(t/((1+\epsilon)b_j(x)))^{2/j},\qquad
 (t/((1-\epsilon)b_j(x)))^{2/j}.$$ No monotonicity of the minimizing plane is needed. Integrate the Jacobian, divide by $t^{2/j}$, and take $t\downarrow0$ followed by $\epsilon\downarrow0$. This gives $\int_{\partial K}b_j(x)^{-2/j}\,dA(x)$, precisely (1). ◻
:::

For $j=1$ the coefficient is $1/8$ and for $j=n-1$ the product is Gaussian curvature, agreeing with the known endpoints. No nonsmooth or direction-dependent normalization is asserted.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the join-factor balance criterion and the uniform inscribed-ellipsoid argument.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent OpenAI reviewer verified both original questions, the prior directional equality theorem, the cone decomposition and strict separation, continuity and dimension split, and the uniform ellipsoid and collar calculations.
