# Fair Tilings by Incongruent Hexagons (2022)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

## Original question

> Can the plane be tiled by pairwise incongruent convex hexagons of equal area and perimeter, with every corresponding vertex arbitrarily close to its location in the regular honeycomb? *Paraphrase of [Frettlöh and Richter (2022), p. 2](https://arxiv.org/pdf/2202.01674v1#page=2); published in 2025, p. 13.*

Frettlöh and Richter ask whether fair tilings by incongruent convex hexagons exist, and whether such tilings can be made arbitrarily close to the regular hexagonal tiling (Frettlöh and Richter 2025, 2). Here *fair* means that all tiles have a common area and a common perimeter; closeness means absolute displacement of corresponding vertices, with no tilewise alignment. The manuscript dates to 2022 and the journal article appeared in 2025.



**Theorem 1**. *For every $\varepsilon>0$, there is a vertex-to-vertex tiling of $\mathbb R^2$ by convex hexagons, all pairwise incongruent and having identical area and identical perimeter, with the combinatorics of the unit-side regular honeycomb and every matched vertex displaced by less than $\varepsilon$. The common area is $3\sqrt3/2$.*



## A periodic base

Take the successive directed sides of the regular hexagon to be $x,y,z,-x,-y,-z$, where $x=(1,0)$, $z=(-1/2,\sqrt3/2)$ and $y=x+z$. Color the honeycomb vertices black and white alternately. Move every black vertex by $u$ and every white vertex by $-u$. Every tile remains a translate of one centrally symmetric hexagon, with sides $X=x-2u$, $Y=y+2u$, $Z=z-2u$ and their negatives. The original translation lattice is unchanged. Its two basis vectors may be taken to be the differences of the three cell centers meeting at a black vertex, because these centers form an elementary triangle of the triangular lattice. Write this lattice as $\mathbb Z^2$; each fundamental cell contains one black and one white vertex.

Uniformly small additional vertex displacements give genuine tilings. To see this, triangulate each base tile using its center, send the center to the average of the moved vertices, and interpolate affinely on triangles. The resulting map is $\operatorname{id}+g$ with $g$ globally Lipschitz of constant less than one for sufficiently small displacement. Indeed all base triangles belong to finitely many translation classes and thus the affine derivatives of $g$ are uniformly small; splitting line segments at triangle boundaries proves the global bound. Bijectivity then follows by the contraction theorem applied to $x\mapsto y-g(x)$ for each $y$. Strict convexity of the moved hexagons persists in the same uniform neighborhood.

On the flat torus of period $L$ in both lattice directions, let $F_L$ consist of deviations from the base area and perimeter for each of the $L^2$ faces, omitting one area equation. The torus area is fixed, so the omitted equation is automatic if the others hold. The domain has $4L^2$ real displacement coordinates, and $F_L$ is real analytic in the small neighborhood above.

## Full rank on odd tori

Let $a_i,p_i$ ($i=0,1,2$) denote the area and perimeter gradients at the three black vertices, in cyclic order. For the directed incoming and outgoing sides $e_-,e_+$, these gradients are $\pm J(e_-+e_+)/2$ with a common area sign and $\widehat e_--\widehat e_+$, respectively; $J$ is the counterclockwise quarter-turn and hats denote unit vectors. Write $e=\sum_i p_i$. We choose $u$ arbitrarily small such that $X,Y,Z$ have distinct lengths, $e\ne0$, and the triples $(\det(e,a_i))_i$ and $(\det(e,p_i))_i$ are not proportional.

For the choice, take $2u=(0,t\sqrt3/2)$, $0\le t\le1$. The three sides never vanish on this path. At $t=1$ the sides are $(1,-\sqrt3/2)$, $(1/2,\sqrt3)$, and $(-1/2,0)$, of distinct lengths. Set $r=2/\sqrt7$, $s=\sqrt3/\sqrt7$, $h=1/\sqrt{13}$, and $v=2\sqrt3/\sqrt{13}$. The three unit directions are $(r,-s),(h,v),(-1,0)$, and $$e=2(1+h-r,v+s),\qquad p_0=e/2-\widehat Y,\qquad p_1=e/2+\widehat X.$$ The first two area gradients, after a common signed factor of two, are $(\sqrt3/2,3/2)$ and $(-\sqrt3,0)$. Their determinants against $e$ have signs $-,+$, since they are $3-3h-(9/2)r$ and $2\sqrt3(v+s)$. Meanwhile the perimeter determinants are $-2[(1-r)v-sh]<0$ and $-2[(1+h-r)s+(v+s)r]<0$; for the first use $r<4/5$. Hence the two-coordinate minor is nonzero at $t=1$, and analyticity gives nonzero minor and distinct lengths at suitable $t>0$ arbitrarily close to zero. This argument uses no convexity at $t=1$. At the chosen small $t$, the $a_i$ still span $\mathbb R^2$, as they do at $0$, and $\sum_i a_i=0$.

At a character $(z,w)$ on the $L$-torus, the black blocks of the Fourier-transformed area and perimeter rows are, up to a common unit phase, $$A=a_0+za_1+wa_2,\qquad P=p_0+zp_1+wp_2.$$ The white blocks are their negative conjugates up to another common unit phase: central inversion interchanges colors, negates corresponding gradients, and sends the black lattice offsets to an affine translate of their negatives. For odd $L$, a nontrivial character has $(1,z,w)\notin\mathbb R^3$. Thus $A\ne0$: otherwise the coefficients lie in the complexification of a one-dimensional real kernel, and their first coordinate forces them to be real. Proportionality of the full rows would give $P=\lambda A$ with $\lambda$ real, by comparing the white blocks. But the vectors $p_i-\lambda a_i$ span $\mathbb R^2$. If collinear, their sum $e\ne0$ would force all their determinants against $e$ to vanish, contrary to our minor. The same real-kernel argument then rules out $P=\lambda A$. The trivial character has rank one, with $A=0$, $P=e\ne0$. Thus the full real rank is $2L^2-1$ and the only dependence is the sum of area equations. In particular $DF_L$ is surjective at zero.

## Separating two faces

The infinite linearization on the lattice has a $2$-by-$4$ matrix over $\mathbb R[X^{\pm1},Y^{\pm1}]$. A nonzero kernel vector over its fraction field, with denominators cleared, gives a nonzero finitely supported infinitesimal displacement satisfying every linearized constraint. Some squared vertex-pair distance in some cell has nonzero derivative. Otherwise the velocity on each hexagon is an infinitesimal rigid motion: use any three noncollinear vertices and then the distances to those vertices. Motions on adjacent faces agree because they have two distinct common vertices, so the entire velocity would be a single rigid motion and could not be nonzero with finite support.

For every label pair $p$ let $f_p(t)$ be its squared-distance derivative in cell $t$ under that compactly supported displacement. All these functions are supported in one finite box, and some $f_p$ is not zero. On every sufficiently large odd torus, periodization introduces no overlap. A nonzero periodized $f_p$ has no nontrivial translation symmetry: in at least one coordinate a nonzero translation has odd order $m\ge3$, and an orbit’s $m$ equally spaced residues cannot lie in an interval of width less than $L/2$, whereas the support box can be taken narrower than $L/2$ in both coordinates.

The only possible label matchings for a congruence near the base are the identity and the cyclic half-turn: the length word is $xyzxyz$ with three distinct length values, whose dihedral stabilizer consists of exactly these two maps. This remains a restriction in a uniform small neighborhood by assigning disjoint intervals to the three lengths. For cells separated by $b\ne0$ and one such matching $\sigma$, let $G_p$ be the differences of their squared vertex-pair distances under this matching. If every $dG_p$ vanished on $\ker DF_L$ at zero, testing translations of the periodized motion would yield $$f_p(t)=f_{\sigma(p)}(t+b)\quad\text{for all }p,t.$$ Repeating gives $f_p(t)=f_p(t+2b)$, which contradicts the support argument since $L$ is odd. Thus some $dG_p$ is nonzero on the tangent space for each pair and matching.

## Passing to the plane

Choose increasing odd periods $L_j$ with $L_j\mid L_{j+1}$, all above the support threshold, and increasing finite cell windows $W_j$ exhausting $\mathbb Z^2$ and injectively represented on the respective tori. Call a periodic solution good if, on its own and every future torus after replication, $DF_L$ is surjective and for each pair of distinct cells and each allowed matching some $dG_p$ is nonzero on $\ker DF_L$. These are countably many analytic nonvanishing tests. For rank use $\det(MM^{\mathsf T})$, with $M=DF_L$. For the marker test use the sum over $p$ of squared norms of $Q\nabla G_p$, where $$Q=\det(MM^{\mathsf T})I-M^{\mathsf T}\operatorname{adj}(MM^{\mathsf T})M.$$ At full rank this is a nonzero scalar times orthogonal projection onto $\ker M$. Replication is linear; all tests thus pull back analytically. The base is good by the previous sections.

Replicate a good solution to the next period. By the analytic implicit function theorem it is the center of a connected analytic chart of the corresponding level manifold. Each goodness test is nonzero at the center, so its nonvanishing set is open dense in the chart. For each pair in the next window and each possible matching choose a marker with nonzero derivative on the tangent at the center; its nonvanishing is also open dense. Baire’s theorem supplies a good solution arbitrarily close to the center satisfying all these separations. Start on $L_1$ from the base.

After stage $j$ choose $\eta_j>0$, with $\eta_{j+1}<\eta_j/2$, so that any field within sup distance $2\eta_j$ preserves the strict separations in $W_j$. At each next stage require the sup increment to be less than $\eta_j/2$. Subsequent total movement past stage $j$ is less than $\eta_j$, so the uniform limit preserves all separations. Each area and perimeter remains equal to its base value by continuity. The uniform smallness argument gives an actual convex tiling on the plane. The base moves each original vertex by $\|u\|$ and does not change the original translation lattice; both $\|u\|$ and the total later movement can be arbitrarily small. The common area is the original period area per cell. The common perimeter is that of the perturbed base; no assertion that it equals six is needed.

## Related Work

The cited article constructs fair incongruent pentagonal tilings, gives references to the corresponding triangle and quadrilateral results, and discusses an equal-area-only perturbation of the regular honeycomb. The two hexagon questions require simultaneous perimeter preservation and pairwise incongruence. Here the odd-period rank calculation supplies local freedom at each finite stage, and the analytic induction preserves strict separations in the infinite tiling.

## AI Usage

An OpenAI research agent derived the two-color periodic deformation, the odd-period Fourier rank proof, and the compact infinitesimal separation and analytic induction. An exploratory numerical test of the base deformation was replaced by the exact radical calculation shown above; the proof requires no computer certificate.

## AI Reviewers

A separate OpenAI research agent independently checked the gradient signs, Fourier conjugation and odd-period argument, compact separation and reflection exclusion, analytic Baire step, and absolute vertex-displacement bound.

## References




Frettlöh, Dirk, and Christian Richter. 2025. “Fair Partitions of the Plane into Incongruent Pentagons.” *Contributions to Discrete Mathematics* 20 (1): 12–18. <https://doi.org/10.55016/ojs/cdm.v20i1.74719>.
