::: slopquestion
For $1<k<d-1$, does Dalla's minimum satisfy the conjectured formula $\gamma(d,k)=d-k+1$? Here an admissible convex body has a measure-zero set of boundary-segment directions perpendicular to the fixed projection plane, and the continuous sections of its $k$-skeleton must be pairwise disjoint over the relative interior of the projection.
:::

# Statement and construction

Fix the plane $E\subset\mathbb R^d$ and let $\pi$ be the orthogonal projection onto it. Write $\operatorname{skel}_k K$ for the points of $K$ that are not centers of $(k+1)$-dimensional balls contained in $K$. An $E$-area is the image of a continuous map $g:\pi(K)\to\operatorname{skel}_k K$ satisfying $\pi\circ g=\mathrm{id}$, which in particular is injective. For a convex body $K$, let $\gamma(K,d,k)$ be the largest number of such sections whose images over $\operatorname{relint}\pi(K)$ are pairwise disjoint. Dalla takes the minimum $\gamma(d,k)$ over bodies for which the set of directions of segments in $\partial K$ perpendicular to $E$ has zero $(d-k-1)$-dimensional Hausdorff measure [@dalla1989]. The cases $k=1$ and $k=d-1$ were already affirmative in the original discussion.

::: theorem
**Theorem 1**. *For every $d\ge4$, there is an admissible $d$-simplex $P$ with $$\gamma(P,d,2)=\left\lfloor \frac{d+1}{2}\right\rfloor.$$ In particular $\gamma(d,2)\le\lfloor(d+1)/2\rfloor<d-1$, so Dalla's conjecture is false.*
:::

Set $N=d+1$, and split the ambient space as $\mathbb R^2\times\mathbb R^{N-3}$ with $E=\mathbb R^2\times\{0\}$. Choose $N$ planar points $p_0,\dots,p_{N-1}$ in strictly convex position, in cyclic order, with no three collinear. One explicit choice is $p_i=(i,i^2)$: every point has a tangent supporting line to the parabola with all other points strictly above it. Set $$q_0=q_1=q_2=0,\qquad q_i=e_{i-2}\quad (3\le i\le N-1),
 \qquad v_i=(p_i,q_i),$$ where $e_j$ are the standard coordinate vectors of $\mathbb R^{N-3}$. The simplex $P=\operatorname{conv}\{v_i\}$ is full dimensional. Indeed an affine dependence has its coefficients at $i\ge3$ zero by the last coordinates; the remaining three are zero by affine independence of $p_0,p_1,p_2$. Projection onto $E$ gives the polygon $Q=\operatorname{conv}\{p_i\}$.

Every segment in $\partial P$ lies in one of the finitely many facets: a supporting facet at its midpoint contains both endpoints by affinity. The direction space $U$ of each facet has dimension $d-1$, and $\pi(U)=E$ because at least three noncollinear projected vertices belong to the facet. Thus $\dim(U\cap\ker\pi)=d-3$. The possible unit directions of boundary segments orthogonal to $E$ lie in a finite union of spheres of dimension $d-4$ inside the $(d-3)$-dimensional unit sphere of $\ker\pi$. Their $\mathcal H^{d-3}$ measure is zero. This verifies Dalla's precise admissibility condition at $k=2$.

# Every continuous section is a triangulation

Each $x\in P$ has unique continuous affine barycentric coordinates $\lambda_i(x)\ge0$ summing to one. It lies in $\operatorname{skel}_2 P$ if and only if at most three coordinates are positive. Indeed the smallest face containing $x$ has dimension one less than the number of positive coordinates, and a centered ball in $P$ must lie in this face (every active supporting affine equality at its center holds throughout the ball).

For a triple $I$ of indices let $T_I=\operatorname{conv}\{p_i:i\in I\}$. On it define the affine barycentric lift $$h_I(t)=\sum_{i\in I}\lambda_i^I(t)v_i,$$ where $\lambda_i^I(t)$ are the barycentric coordinates in the planar triangle $T_I$. They are all strictly positive on $\operatorname{int}T_I$.

Let $g:Q\to\operatorname{skel}_2 P$ be a continuous section. The locus $$A_I=\{t\in\operatorname{int}T_I:g(t)=h_I(t)\}$$ is relatively closed by continuity. It is also relatively open: at any such point, the three relevant simplex barycentric coordinates of $g(t)$ are positive and remain positive nearby. All other coordinates must stay zero because $g$ takes values in the $2$-skeleton. Projection and affine independence of the three $p_i$ then force the same lift nearby. By connectedness of the triangle interior, $A_I$ is either empty or the whole interior.

Call a triangle selected if its $A_I$ is its whole interior. The selected closed triangles have pairwise disjoint interiors, since an overlap would force two distinct sets of three positive coordinates at the same point. They cover $Q$: away from the finite union of segments joining pairs of projected vertices, the positive support of $g(t)$ must have size three, so $t$ belongs to the interior of a selected triangle. These points are dense in $Q$ and the union of selected closed triangles is closed. Their intersections are common faces: no three projected vertices are collinear, and transversal crossing of triangle edges forces overlap of interiors. Therefore they form a triangulation of $Q$ using its original vertices. Continuity extends $g=h_I$ to each selected closed triangle.

Conversely, from any such triangulation we obtain a section by using $h_I$ on each triangle. The lifts agree on shared faces by vanishing barycentric coordinates, so the finite closed cover glues continuously. The sections are injective by $\pi\circ g=\mathrm{id}$. This proves the claimed bijection, without assuming piecewise linearity of the continuous section.

# Exact number of interior-disjoint sections

If two triangulations share an interior diagonal $p_ip_j$, both sections lift all its points to the same segment $[v_i,v_j]$; the relative interior of the diagonal lies in $\operatorname{int}Q$. Conversely suppose two sections agree at some $t\in\operatorname{int}Q$. The common lift has a unique positive support of size at most three. It cannot have size one because its projection would be a boundary vertex. If its support has size two, both triangulations contain the corresponding edge, necessarily an interior diagonal. If the support has size three, both triangulations contain the same triangle, which necessarily has an interior diagonal because $N\ge4$. Hence two sections are interior-disjoint exactly when their triangulations have no common interior diagonal.

A triangulation uses $N-3$ diagonals, and the polygon has $N(N-3)/2$ diagonals altogether. Therefore any family of mutually interior-disjoint sections has size at most $\lfloor N/2\rfloor$. For completeness the following explicit triangulations attain this bound, with indices understood cyclically:

#### Even $N=2m$.

Split along $(0,m)$, fan the half-polygon $0,1,\dots,m$ from $0$, and fan the other half $m,m+1,\dots,2m-1,0$ from $m$. The shorter diagonals are $(0,\ell)$ and $(m,m+\ell)$ for $\ell=2,\dots,m-1$, together with the single diameter $(0,m)$. Rotate the labels by $r=0,\dots,m-1$. For a fixed cyclic length $\ell<m$, every undirected diagonal of that length has a unique starting vertex in the positive cyclic direction. The pairs of starts $r,r+m$ are distinct for all rotations, and the diameters $(r,r+m)$ are distinct too.

#### Odd $N=2m+1$.

Use the central triangle $(0,m,2m)$, whose third side $(2m,0)$ is a boundary edge. Fan the two remaining half-polygons along the arcs $0,\dots,m$ and $m,\dots,2m$ from their respective first vertices. The diagonals are $(0,\ell)$ and $(m,m+\ell)$ for $\ell=2,\dots,m$. Rotate the labels by $r=0,\dots,m-1$. Since every such $\ell<N/2$, its positive cyclic start is unique, and the two starts $r,r+m$ are never repeated for fixed $\ell$. Thus no diagonal is shared. Cyclic relabeling preserves noncrossing in every strictly convex polygon.

In both parities, the triangulations give $\lfloor N/2\rfloor$ mutually interior-disjoint sections. For the pentagon ($d=4$), the two diagonal sets can be taken as $\{(0,2),(2,4)\}$ and $\{(1,3),(3,0)\}$.

# Scope and related work

The construction proves the exact section-packing number of this family of projected simplices and contradicts Dalla's proposed minimum in every dimension $d\ge4$ at $k=2$. It does not claim that this family attains the minimum over all admissible bodies, nor determine $\gamma(d,k)$ for $k>2$. Projection-induced subdivisions are classical and are studied in the later general framework of fiber polytopes by Billera and Sturmfels [@billera1992]. The contribution here is their application to Dalla's precise continuous-section disjointness question and the resulting counterexamples, not a novelty claim for polygon triangulation or subdivision theory. Targeted searches of later publications and public problem-answer archives did not locate an earlier direct answer to the original conjecture.

# AI Usage {#ai-usage .unnumbered}

The independent proof development, exact primary-source crosswalk, priority screening, and manuscript were carried out by OpenAI Dot (Astra research agent). No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot agent independently checked the original source scope, affine independence and exceptional-direction condition, section--triangulation correspondence, shared-diagonal equivalence, and the even/odd packing constructions.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
