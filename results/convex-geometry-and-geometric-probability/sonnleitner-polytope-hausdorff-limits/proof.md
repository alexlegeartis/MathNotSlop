# Higher-dimensional Hausdorff laws for random polytopes at vertices

24 December 2026. Extended proof (dimension d≥2). Independent AI review passed.

## Exact original, result and close prior

Mathias Sonnleitner, *A limit theorem for Hausdorff approximation by random inscribed polytopes*, arXiv:2508.16442 v1 (22 August 2025), [introduction immediately after Theorem 2](https://arxiv.org/html/2508.16442v1#S1), explicitly discusses one limit factor per vertex in dimension 2 for both points drawn inside and points drawn on the boundary, then says “It remains open to obtain analogous results in higher dimensions.” The preceding smooth-body sampling-density problem is distinct and is not addressed here.

For every full-dimensional convex polytope $Q\subset\mathbb R^d$ and iid uniform samples $X_i$ either in $Q$ (put $m=d$) or on $\partial Q$ (put $m=d-1$), let $Q_n=\operatorname{conv}(X_1,\dots,X_n)$. For vertex $v$ let $C_v=\operatorname{pos}(Q-v)$, and $S_v=C_v$ in the interior model, $S_v=\partial C_v$ in the boundary model. Put $\mu_v=\mathcal H^m|_{S_v}/\mathcal H^m(S)$, where $S=Q$ or $\partial Q$ is the corresponding sampling support. Let $\Pi_v$ be independent Poisson point processes with intensity $\mu_v$. Then
\[
n^{1/m}\delta_H(Q,Q_n)\Longrightarrow \max_v R_v,\quad
R_v=d(0,\overline{\operatorname{conv}}\Pi_v).
\]
All positive moments converge. Each $R_v$ is finite, strictly positive, nondegenerate and continuous in law; its tail is the explicit sum of integrals (4) below over at most $d$ distinct points in the known tangent cone. Thus the limit CDF is the product of one explicit factor per vertex. In addition $R_v^m$ is a mixture of gamma laws whose integer shapes lie in $\{1,\ldots,d\}$; rates are truncation measures of the dual cap at unit level. The same proof applies to a density with a finite positive limit at each vertex, replacing the constant $1/\mathcal H^m(S)$ in $\mu_v$ by that limit. No positive lower bound away from the vertices is needed.

Planar laws: H. Bräker, T. Hsing and N. H. Bingham (1998), Theorem 3, [DOI 10.1239/aap/1035228070](https://doi.org/10.1239/aap/1035228070), for uniform interior samples; J. Prochno, C. Schütt, M. Sonnleitner and E. M. Werner (2025), Theorems 1–2 and Proposition 2, [DOI 10.1007/s00208-025-03186-7](https://doi.org/10.1007/s00208-025-03186-7), planar boundary law and expected asymptotic, with the all-dimensional order in Proposition 2. They explicitly use Poisson processes in the planar proof; the mechanism here is their higher-dimensional analogue, with strict-dual localization and a general finite cap integral. Calka and Yukich (2016), [arXiv:1601.08025](https://arxiv.org/abs/1601.08025), study local limits near vertices of simple polytopes under a nonlinear logarithmic transformation, with interior Poisson samples and variance asymptotics for other statistics. Do not claim first use of vertex tangent processes. Exact English keyword, title, ID, MathDB/Clopen/GitHub and modern-publication check found no exact later result covering these laws, including the original primary and catalogue check.

## 1. Joint Poisson limits under the correct scale

A polytope agrees exactly with $v+C_v$ in a sufficiently small ball about $v$: all facet inequalities not active at $v$ remain strict there. Boundaries also agree locally. The cone is full-dimensional and pointed. Let $\Pi_{n,v}=\sum_{i=1}^n\delta_{n^{1/m}(X_i-v)}$, supported on $C_v$ (in the boundary model it need not globally lie on $\partial C_v$; local equality is enough). The finitely many vertex windows corresponding to fixed compactly supported continuous nonnegative functions $\varphi_v$ separate for all large $n$. The joint Laplace functional then has the form
\[
\left(1-\frac1n\sum_v I_{n,v}\right)^n,\qquad
I_{n,v}=\int_{S_v}(1-e^{-\varphi_v(x)})h(v+n^{-1/m}x)\,d\mathcal H^m(x),
\tag{1}
\]
where $h$ is the chosen sampling density. This follows by homogeneity $\mathcal H^m(sA)=s^m\mathcal H^m(A)$ and exact local cone equality. Here $I_{n,v}\to\int(1-e^{-\varphi_v})d\mu_v$ by the positive finite limit of $h$ at $v$, so the joint laws converge vaguely to the independent Poisson processes. One can apply the usual Skorokhod representation on the product of spaces of locally finite measures on $\mathbb R^d$ with the vague topology, making this convergence almost sure simultaneously.

## 2. Strict-dual localization, including nonsimple cones and boundary sampling

Fix $C=C_v$, $\mu=\mu_v$, $\Pi=\Pi_v$; suppress $v$. Write $C^*=\{u:u\cdot x\ge0\text{ for all }x\in C\}$. For each unit generator $e$ of an extreme ray and each $\epsilon>0$, the tube consisting of possible $x$ within $\epsilon$ of the positive ray has infinite $\mu$-measure. To see this for interior sampling, choose a small $(d-1)$-dimensional disk $D\subset\operatorname{int} C$ in a hyperplane perpendicular to $e$ with $\|x\|<\epsilon$ there. Its extrusion $D+\mathbb R_+ e$ stays inside $C$ and has infinite $d$-measure. For boundary sampling choose any facet cone $F$ containing $e$, use relative interior of $F$ and a perpendicular $(d-2)$-disk there, or a point if $d=2$. The extruded set stays in $F$ and has infinite $(d-1)$-measure. Existence of the disk follows by scaling a relative interior point and then taking a sufficiently small neighborhood in the perpendicular affine section of $\operatorname{span}F$ (or $\mathbb R^d$). Every resulting $x$ can be written $w+te$ with $\|w\|<\epsilon$ and $t\ge0$. Almost surely every one of these tubes over all finitely many rays and all rational $\epsilon>0$ contains a Poisson point. Therefore simultaneously for every unit $u\notin\operatorname{int}C^*$, choose a ray $e$ with $u\cdot e\le0$ to get
\[
\inf_{x\in\Pi}u\cdot x\le0.
\tag{2}
\]
The set $F_\Pi=\overline{\operatorname{conv}}\Pi$ is closed nonempty and has a unique nearest point $y$ to zero. Its distance $R$ is positive: choose a fixed strict-dual unit $u_0$, then $u_0\cdot x\ge c\|x\|$ on $C$; there is almost surely a positive random radius with no Poisson point (the intensity of balls shrinks to zero). It is finite because the Poisson process is nonempty. Put $u=y/R$; the projection inequality gives $u\cdot x\ge R$ for every $x\in F_\Pi$. By (2), $u\in\operatorname{int}C^*$. Thus $u\cdot x\ge c_u\|x\|$ on $C$ for a positive $c_u$.

Under the local coupling of §1, any finite subset of $\Pi$ can be approximated pointwise by corresponding sample atoms: use disjoint small balls around each point with boundaries of zero limiting measure and shrink them. Finite combinations approximate $y$ by definition, so $\limsup_n d(0,\operatorname{conv}\Pi_{n,v})\le R$. For $0<t<R$ choose $t'<R$ larger than $t$. The set $\{x\in C:u\cdot x\le t'\}$ is compact, and contains no limit atoms; the smaller level set at $t$ then contains no $\Pi_{n,v}$ atoms for all sufficiently large $n$ by vague convergence (for example apply portmanteau to the smaller compact set). This argument is allowed with random $u$ because the almost sure coupling gives vague convergence as a samplewise statement. Every sample atom belongs to $C$, so $d(0,\operatorname{conv}\Pi_{n,v})\ge t$. This yields convergence for all vertices. Convexity of $x\mapsto d(x,Q_n)$ gives $\delta_H(Q,Q_n)=\max_v d(v,Q_n)$, proving the claimed limit.

## 3. Explicit local law by Poisson tuples

For $1\le k\le d$ and tuple $(x_1,\ldots,x_k)$, require affine independence and let $y$ be the nearest point of its affine hull to 0. Let $\mathcal A_k$ be the tuples with $r=\|y\|>0$, $y$ in the relative interior of the simplex $\operatorname{conv}\{x_i\}$, and $u=y/r\in\operatorname{int}C^*$. Then the common candidate support plane is $u\cdot x=r$. Define
\[
D(u,r)=\{x\in S_v:u\cdot x<r\},\qquad \mu(D(u,r))=r^m\mu(D(u,1)).
\tag{3}
\]
The cap is bounded and its measure finite positive. For $t\ge0$ the tail is
\[
\mathbb P(R_v>t)
=\sum_{k=1}^d\frac{1}{k!}\int_{\mathcal A_k}
\mathbf1_{\{r>t\}}\exp[-\mu(D(u,r))]\;d\mu^{\otimes k}(x_1,\ldots,x_k).
\tag{4}
\]

Here is the almost sure uniqueness needed for (4). The limiting projection plane of §2 has compact cap at level $R+1$. There must be atoms on the plane: $\inf_\Pi u\cdot x=R$ (use density of convex combinations for the reverse inequality), and this infimum is attained among the finite atoms in that cap. There is a positive gap $\eta$ in $u\cdot x-R$ above 0 for every nonactive atom, by local finiteness and the $R+1$ threshold. If convex combinations $z_j$ of atoms approach $y$, their weight $w_j$ on nonactive atoms satisfies $w_j\eta\le u\cdot z_j-R$, hence tends to zero. The norm of the weighted contribution from the nonactive atoms is at most $(u\cdot z_j-R+Rw_j)/c_u$, which also tends to zero. The remaining points are the finite active set, so $y$ lies in the convex hull of the active atoms.

Almost surely every finite tuple on a hyperplane at positive distance from 0 is linearly independent. Indeed restrict to an integer-radius ball and condition on the (finite) point counts and the individual spherical directions there. By radial homogeneity of $\mu$, the reciprocals of the radii have a joint density. For a tuple of dependent directions $\theta_i$, the equations $w\cdot \theta_i=1/|x_i|$ for an affine hyperplane normalized to $w\cdot x=1$ require the right-hand vector to lie in a proper linear subspace, a null event. Take all finite subsets and all integer windows. In particular at most $d$ atoms meet the active plane, and they are affinely independent. Their face containing $y$ in its relative interior gives a tuple of some $k\le d$, whose affine foot is $y$ because $y=Ru$ is perpendicular to all directions within the active plane.

No other atom lies on the support plane determined by that tuple almost surely: for each fixed admissible tuple, the $(d-1)$-dimensional Lebesgue case or full-dimensional case gives $\mu(\{x:u\cdot x=r\})=0$. More explicitly, no plane through level $r>0$ can coincide with any supporting facet-hyperplane of $\partial C$ through 0; the finite hyperplane intersections have smaller dimension. Apply the multivariate Mecke formula to the nonnegative count of ordered tuples in $\mathcal A_k$ with one additional point on their plane (restricted to finite windows if desired), to get expectation zero. Thus the active atoms are exactly the admissible tuple, uniquely as an unordered set. Conversely an admissible tuple with no additional atom in its open cap is a global closest face, by projection separation and the presence of its foot in the convex hull. Slivnyak–Mecke and the Poisson void probability give (4); the $k!$ removes order.

Each finite integral in (4) is absolutely continuous in the radial variable $r>0$: use radial disintegration of the homogeneous product intensity under simultaneous scaling $x_i=s\theta_i$ with $s=(\sum_i\|x_i\|^2)^{1/2}$. On each choice of facet supports (one choice in the interior case), its measure has the polar form $s^{mk-1}\,ds\,d\nu(\theta)$ in the product linear space, with the intensities included in $\nu$. On admissible directions $r=s\,r(\theta)$ and $u$ is invariant. With $z=r^m$ the conditional integration is proportional to $z^{k-1}e^{-z\mu(D(u,1))}\,dz$. Formula (4) at $t=0$ normalizes the mixture to mass one. This proves both continuity and the gamma mixture with rate $\mu(D(u,1))$. Nondegeneracy also follows directly: $\mathbb P(R>t)>0$ from requiring a bounded cap $\{u_0\cdot x\le t+\eta\}$ empty; $\mathbb P(R<t)>0$ from at least one atom of norm $<t$. Here both measures are positive finite, for each $t>0$ and any $\eta>0$.

## 4. Uniform tail bounds and positive moments

The distance from a vertex to the sample convex hull is at most its distance to the nearest sample. For each vertex and small $\delta>0$, exact cone equality and the positive lower density near the vertex imply $\mathbb P(|X-v|\le s)\ge c_v s^m$ for $0<s\le\delta$. For $\delta<s\le B=\operatorname{diam}Q$, the same probability is bounded below by its value at $\delta$, hence by $c'_v s^m$ with a smaller $c'_v>0$. Therefore for all $t\ge0$,
\[
\mathbb P\{n^{1/m}d(v,Q_n)>t\}\le e^{-c'_v t^m}
\]
when $t\le Bn^{1/m}$, and the probability is zero above it. A finite union gives the same type of bound for the Hausdorff distance, uniformly in $n$. The convergence in distribution then extends to all positive moments. For example its expectation constant equals $\int_0^\infty [1-\prod_v(1-\mathbb P(R_v>t))]\,dt$ with (4).

## 5. Explicit rates and completed scope checks

In a simplicial triangulation of $S_v$ into $m$-dimensional cones (triangulate the whole tangent cone for interior sampling, each tangent facet for boundary sampling), let an individual constituent have generators $w_1,\ldots,w_m$ and column matrix $W$. Its contribution to $\mu_v(D(u,1))$ is exactly
\[
\frac{h(v)\sqrt{\det(W^\top W)}}{m!\prod_{j=1}^m (u\cdot w_j)}.
\]
Indeed use coordinates $x=\sum_j s_jw_j$ with $s_j\ge0$ and rescale $\sum_j (u\cdot w_j)s_j<1$ to the unit simplex; boundaries of constituent cones are null. Thus the mixture rate in the law is directly calculable from a finite decomposition of the tangent cone. The Mecke theorem citation is Last–Penrose (2017), [Theorem 4.4](https://stoch.math.kit.edu/img/Last/lastpenrose2017.pdf#page=42), [DOI chapter 10.1017/9781316104477.005](https://doi.org/10.1017/9781316104477.005).

Direct staged and live main README shows no exact author/source/subject match. The official Left to Solve Parquet export was read in full (48,107,323 bytes, 62,767 rows). Two matches for author substring were unrelated 2021 approximation work (2109.14504 and 2109.04106); none matches the primary arXiv ID, 2025 DOI, polytope statement or result. This is the live public export matching snapshot row count and bytes, not a claim of immutable generated URL.


Independent AI review checked the exact source question, local tangent cones, strict-dual localization, radial general position on facet supports, Mecke formula, moment bound and gamma mixture. No external or formal verification.

