# Original questions

For a full-dimensional $d$-polytope $K$, let $S_m(K)$ be the finite set of face vectors of its generic orthogonal projections along $m$-planes, and let $C_m(K)=\operatorname{conv}S_m(K)$. Write $R_m(K)$ for the angle-sum vectors $\gamma^m(AK)$ over all invertible affine maps $A$. With the convention in Grünbaum’s equation (3.1), $\gamma^m(K)$ is precisely the expected projection face vector for a uniform random $m$-plane kernel.

> “It may be conjectured that (i) For $m=1$ and each $d$-polytope $K^d$,” $$\gamma^1(\mathcal K^d)
>  =\operatorname{relint}\operatorname{conv}\{f(K_i^{d-1}):i=1,\ldots,n\}.$$ *Grünbaum (1968), [Remark 4(d)(i), p. 301](https://faculty.washington.edu/moishe/branko/BG64%20Grassmann%20angles.pdf#page=9) (Grünbaum 1968).*

In the notation above, (i) asks whether $R_1(K)=\operatorname{relint}C_1(K)$ for all $K$. For $2\le m\le d-2$, (ii) asks whether the affine dimensions of $R_m(K)$ and $S_m(K)$ agree, and (iii) whether for each such $m$ some $K$ has $\operatorname{conv}R_m(K)\ne\operatorname{relint}C_m(K)$. The displayed superscript $d-1$ on the projection representatives in (ii) and (iii) is a carryover from (i): §3 and Theorem 3.6 give their dimension as $d-m$. We address that codimension-$m$ formulation and comment on the printed mismatch below.

# The convexified range

For every $1\le m\le d-1$ and every $K$, $$\operatorname{conv}R_m(K)=\operatorname{relint}C_m(K), \qquad
 \operatorname{aff}R_m(K)=\operatorname{aff}S_m(K).                                      \tag{1}$$ To see this, write $\pi_M$ for the projection with kernel $M$. The image $\pi_M(AK)$ is affinely isomorphic to $\pi_{A^{-1}M}K$ for $A$ invertible and linear, as the underlying maps have the same kernel. Translations do not affect face vectors. All stable, generic projection types occur on nonempty open sets of kernels (Grünbaum 1968, Theorem 3.6), and the exceptional kernels are null. A linear change acts by a smooth diffeomorphism on the Grassmannian, so the expected face vector of $AK$ is always a positive combination of every vector in $S_m(K)$. It lies in $\operatorname{relint}C_m(K)$.

Now fix a generic $m$-plane $L$ and set $A_\varepsilon$ to be multiplication by $\varepsilon>0$ on $L$ and the identity on $L^\perp$. Almost every $M$ is a graph over $L$; the graph map of $A_\varepsilon^{-1}M$ is that of $M$ multiplied by $\varepsilon$. Thus the random kernel converges to $L$, and, by stability and boundedness of the face vector, the mean converges to $f(\pi_L K)$. Every element of $S_m(K)$ is therefore in $\overline{R_m(K)}$. In particular $\overline{\operatorname{conv}R_m(K)}=C_m(K)$. A nonempty convex set and its closure have the same relative interior, proving (1). This answers (ii) affirmatively and (iii) negatively across their stated range.

# A nine-vertex counterexample

Let $H$ be a regular hexagon in $\mathbb R^2$, with unit outward normals $\pm h_1,\pm h_2,\pm h_3$ and support values $1$, where $h_1=(1,0)$, $h_2=(1/2,\sqrt3/2)$, and $h_3=h_2-h_1$. Let $T$ be a regular triangle, also with unit normals and support values $1$. In $\mathbb R^2\times\mathbb R^2\times\mathbb R$, put $$K=\operatorname{conv}\big((H,0,0)\cup(0,T,1)\big).$$ Its height-$\tau$ slice is $(1-\tau)H\times\tau T$ for $0\le\tau\le1$, so this is a $5$-dimensional join. Its six hexagon-family facets have normals $(h,0,1)$ with $h$ a normal of $H$; its three triangle-family facets have normals $(0,k,-1)$ with $k$ a normal of $T$.

For a generic kernel line take a direction $u=(x,y,t)$ with $t>0$, choosing its sign. Let $a$ count the negative hexagon-family facet evaluations on $u$, and $b$ the positive triangle-family evaluations. Then $0\le a\le3$, $0\le b\le2$; the first bound uses opposite pairs and the second uses the zero sum of triangle normals. In each family the counted signs form one possibly empty cyclic block, since the equally spaced normals are tested against a positive threshold for a dot product.

A proper face survives in the projection if and only if its incident facet evaluations include both signs: exactly then a positive combination of their normals is perpendicular to $u$, exposing that face in the quotient. A generic $u$ is not parallel to any face (otherwise an incident facet evaluation would vanish), so projection is injective on the face. Conversely a projected supporting functional pulls back to one exposing its unique preimage face.

Write $f_i$ for the projected face counts. A hexagon vertex is incident with all three triangle-family facets and two adjacent hexagon-family facets. If $b>0$ all hexagon vertices survive; if $b=0$ exactly the $(a-1)_+$ vertices between two negative facets disappear. The same count for the triangle gives $$f_0=9-\mathbf 1_{b=0}(a-1)_+-\mathbf 1_{a=0}(b-1)_+ .$$ Each mixed ridge is the join of an edge from each polygon. Its two facets have opposite signs in $(6-a)(3-b)+ab$ cases. The other ridges are joins of a vertex from one polygon with the entire other polygon; each nonempty block contributes two transitions. Hence $$f_3=(6-a)(3-b)+ab+2\mathbf 1_{a>0}+2\mathbf 1_{b>0}.$$ The linear functional $J=2f_3-7f_0$ thus has the table $$\begin{array}{c|rrrr}
  & a=0&a=1&a=2&a=3\\ \hline
 b=0&-27&-29&-28&-27\\
 b=1&-35&-33&-35&-37\\
 b=2&-40&-41&-39&-37
\end{array}.$$ Its two maximizing cases are $(0,0)$ and $(3,0)$. Both occur on open sets: take $t=1,y=0$, and $x=0$ or $x$ large and not perpendicular to any $h_i$. Their $(f_0,f_3)$ coordinates are $(9,18)$ and $(7,11)$. Let $z$ be the midpoint of two full face vectors from these cases. It belongs to $C_1(K)$ and has $J(z)=-27$ and $f_0(z)=8$.

# The midpoint is outside the closure

Suppose mean face vectors from transforms $A_nK$ converged to $z$. The kernel in the original coordinates is the line of $A_n^{-1}g$, where $g$ is a standard Gaussian in $\mathbb R^5$. The table forces the two maximizing sign cases together to have probability tending to $1$, because all other cases have $J\le-28$. Their $f_0$ values are $9$ and $7$, so convergence of its mean to $8$ forces each probability to tend to $1/2$. In particular $a=0$ and $a=3$ each approach probability $1/2$.

Now take the $(x,t)$ marginal of the Gaussian $A_n^{-1}g$. The case $a=0$ lies in the closed subset $E_0$ of $\mathbb{RP}^2$ defined by all $|h_i\cdot x|\le |t|$. The case $a=3$ lies in the closed subset $E_3$ defined by all $|h_i\cdot x|\ge |t|$. These sets are disjoint: equality for all three cannot hold for a nonzero $(x,t)$. For $t=0$ it forces $x=0$; for $t\ne0$ it would make $h_3\cdot x=h_2\cdot x-h_1\cdot x$ have absolute value $|t|$, which is impossible when the other two values are $\pm |t|$.

Scale each marginal covariance to trace $1$, preserving its line distribution, and take a converging subsequence of covariances. The limiting covariance $D$ is positive semidefinite of trace $1$. Couple the marginals by their matrix square roots applied to a single standard Gaussian in $\mathbb R^3$. The vectors converge almost surely to a nonzero vector, so their lines converge in law to the direction distribution of covariance $D$. Its support is exactly the projective space of $\operatorname{range}D$: every nonempty relatively open cone in the range has positive mass. In particular that support is connected, including at rank one. But the closed-set probability inequality puts limiting mass $1$ on $E_0\cup E_3$ and at least $1/2$ on each component, a contradiction.

Thus $z\notin\overline{R_1(K)}$. Both endpoints of its defining segment belong to $\overline{R_1(K)}$ by the squeezing argument, so the closure is nonconvex. Since $\operatorname{relint}C_1(K)$ is dense in $C_1(K)$, it has points outside $\overline{R_1(K)}$ near $z$. This disproves (i) in its relative-interior formulation.

If the superscript $d-1$ in (ii) is instead read as referring to codimension-one projections on the right, the dimension equality is false: our example has $\dim\operatorname{aff}S_1(K)\ge2$ from $(f_0,f_3)=(9,18),(7,11),(9,14)$, but $\dim\operatorname{aff}R_3(K)\le1$, since the latter comes from polygons. The third pair of counts occurs with $a=0,b=1$, using $x=0$ and a large $y$ pointing along one triangle normal. In (iii) the literal comparison uses different ambient vector lengths.

# Related Work

Perles and Shephard (Perles and Shephard 1967, Theorem (10)) give the $m=1$ convexified equality in ordinary-angle coordinates and already use a squeeze along one kernel line. The proof of (1) extends that idea to every kernel dimension. Grünbaum and Shephard (Grünbaum and Shephard 1969, Theorems 24–25) restate the ordinary-angle result with a convex hull, not the raw range. Grünbaum’s Theorem 3.6 gives the one-sided inclusion for each affine image in every codimension. McMullen (McMullen 1975) studies bilinear angle-sum relations, and Hinman (Hinman 2025, sec. 4) uses Grassmann angles to bound face numbers; neither is a characterization of the affine-orbit range.

# AI Usage

OpenAI Dot developed the hexagon–triangle join construction, the face counts and limiting Gaussian separation, and the extension of kernel squeezing to higher codimension. The proof is analytic.

# AI Reviewers

Independent OpenAI reviewers checked the original formulas and their dimensional convention, the projection counts, and the convexification and singular Gaussian limit arguments.





Grünbaum, Branko. 1968. “Grassmann Angles of Convex Polytopes.” *Acta Mathematica* 121: 293–302. <https://doi.org/10.1007/BF02391916>.





Grünbaum, Branko, and G. C. Shephard. 1969. “Convex Polytopes.” *Bulletin of the London Mathematical Society* 1: 257–300.





Hinman, Joshua. 2025. “Lower Bounds on Face Numbers of Polytopes with $m$ Facets.” *The Electronic Journal of Combinatorics* 32 (1): P1.28. <https://doi.org/10.37236/12797>.





McMullen, Peter. 1975. “Non-Linear Angle-Sum Relations for Polyhedral Cones and Polytopes.” *Mathematical Proceedings of the Cambridge Philosophical Society* 78: 247–61. <https://doi.org/10.1017/S0305004100051665>.





Perles, M. A., and G. C. Shephard. 1967. “Angle Sums of Convex Polytopes.” *Mathematica Scandinavica* 21: 199–218. <https://doi.org/10.7146/math.scand.a-10860>.




