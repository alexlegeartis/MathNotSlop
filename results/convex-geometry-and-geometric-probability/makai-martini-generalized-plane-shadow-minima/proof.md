::: slopquestion
Makai and Martini (1996), printed p.455, §3 item 2 explicitly ask for the minimum complexity, including "number of vertices, or facets", of a full-dimensional polytope lacking a generalized plane shadow boundary. Definition 3 on printed p.452 is the generalized condition. These are two complexity clauses of one source item.
:::

# Statement and affine reduction

Let $v_d,f_d$ denote the minimum vertex and facet counts respectively of a full-dimensional $d$-polytope without any generalized plane shadow boundary. We prove $$v_3=7,\qquad v_d=d+3\quad(d\ge4),\qquad f_d=d+3\quad(d\ge3).$$ Here generalized means exactly Definition 3 of (Makai and Martini 1996). For a direction $s\ne0$ and a transverse affine hyperplane $H$, the map $R$ projecting along $s$ onto $H$ is affine idempotent of rank $d-1$. Its restriction to the boundary of the projected body takes values in $P$ exactly when $H\cap\partial(P+\mathbb R s)\subseteq Sb_sP$, since the boundary fibers lie on supporting lines parallel to $s$. The projected body is the convex hull of its boundary, so this is equivalent to $R(P)\subseteq P$. Conversely every affine idempotent of rank $d-1$ projects onto its fixed hyperplane along its one-dimensional kernel. We call such a map with $R(P)\subseteq P$ a retraction.

# Vertex minimum in dimensions at least four

A simplex retracts onto a facet along a connecting edge. For $d+2$ vertices, take their unique affine dependence $\lambda$. Its positive and negative supports both have size at least two by extremality. Choose two nonzero same-sign coefficients at $i,j$. The remaining $d$ vertices are affinely independent. Their hyperplane has a height function $h$ whose values at $i,j$ are nonzero and satisfy $\lambda_i h_i+\lambda_j h_j=0$. Projection along $v_i-v_j$ onto this hyperplane fixes the other vertices and collapses the pair to an interior point of their segment. Thus $v_d\ge d+3$.

For the upper bound put $n=d+3$, $d\ge4$. Take planar Gale rows $g_i$ initially equally spaced unit vectors. Perturb slightly within $\sum_i g_i=0$ so every pair is independent, every open halfplane through zero contains at least three rows, and $$d\min_i|g_i|>3\max_i|g_i|.$$ These strict properties persist (for depth, use compactness of the circle of normal directions). Avoiding zero pair determinants is generic in the sum-zero linear space, each determinant polynomial being nonzero somewhere. Construct the augmented vertex matrix $W=(\mathbf1;v_i)$ with row space $\ker G^T$, where $G$ has rows $g_i$. All columns are extreme since a nonzero affine relation $t\cdot g_i$ has at least three negative coefficients. Every $d+1$ columns are affinely independent by independence of the two complementary Gale rows.

Suppose a retraction existed. Each extreme projected point with just one original vertex over it forces that vertex to be fixed. If no pair collapses, at least $d$ original vertices are fixed since the projected hull has dimension $d-1$, and at most $d$ can lie on the hyperplane. Therefore exactly $d$ vertices $B$ form the projected simplex, and every other vertex projects into their convex hull. With $O=[n]\setminus B$, barycentric coefficients $A_{li}\ge0$, $\sum_{l\in B}A_{li}=1$, satisfy $$g_l+\sum_{i\in O}A_{li}g_i=0\quad(l\in B),$$ since the augmented image matrix annihilates $G$. Summing norms gives $\sum_{B}|g_l|\le\sum_O|g_i|$, contradicting the norm budget. If a pair collapses, it is the only one, for three collinear vertices or two parallel connecting segments contradict general position. The projected affine relations are precisely original relations with the two coefficients merged: any projected relation can be adjusted by a multiple of $e_i-e_j$ to lift it. Merging removes at most one negative coefficient, so each nonzero relation among the distinct projected points still has at least two. Consequently all distinct points are extreme; the $d+1$ singleton vertices are fixed, impossible.

# Six vertices in dimension three

It suffices to treat the generic case, all four vertices affinely independent. Given any six-vertex polytope, perturb slightly while preserving strict exposure margins. Retractions of the perturbed bodies are uniformly bounded as affine maps, using a common interior ball and enclosing ball. A convergent subsequence has idempotent linear part of trace two, hence rank two, and maps the limiting polytope into itself. The four- and five-vertex cases follow from the preceding lower bound.

Let $g_0,\dots,g_5$ be the Gale rows in angular order, no zero or collinear rows. Put $D_{ij}=\det(g_i,g_j)$, cyclic indices. Consecutive and two-step determinants are positive: a two-step gap at least $\pi$ would either give antipodal rows or allow a halfplane containing just the intermediate row, contradicting extremality. The signs $s_i=\operatorname{sign}D_{i,i+3}$ satisfy $s_{i+3}=-s_i$; up to rotation the patterns are either alternating or three consecutive negatives followed by three positives.

First, a collapse criterion: for distinct $i,j,k$, if $D_{ki}D_{kj}>0$ and some Gale functional $t$ has $t\cdot g_k<0,\ t\cdot(g_i+g_j)\ge0$ and all remaining coefficients nonnegative, the projected $k$-vertex is a convex combination of the merged pair and the other three points. The affine plane through the other three original vertices has height values at $i,j,k$ proportional to $(D_{jk},D_{ki},D_{ij})$, since their Gale combination vanishes. The first two have opposite signs, so projection onto that plane along $v_i-v_j$ collapses them to a segment point inside $P$, fixes the other three, and maps $k$ into their convex hull with that point. This is a retraction.

For alternating signs choose $D_{03}<0,D_{14}>0,D_{25}<0$. The functional $-D_{0q}$ is negative exactly at $q=1,2$. Use $i=2,j=4,k=1$. The determinant product is positive, and the pair's merged coefficient is $D_{40}-D_{02}$. If it is nonnegative, the criterion applies. Otherwise cyclically shift by two twice. Failure of all three criteria would imply $D_{02}>D_{40}>D_{24}>D_{02}$, impossible.

For consecutive signs take $D_{03},D_{14},D_{25}<0$. We seek a retraction fixing three original vertices $B$, with $O$ either $(1,2,3)$ or $(2,3,4)$. For three consecutive Gale rows $u,v,w$ in a cone of angle less than $\pi$, write $v=\alpha u+\beta w$, $\alpha,\beta>0$. If all targets $y_l=-g_l$ for $l\in B$ are in this cone, write $y_l=a_lu+b_lw$. Since $\sum y_l=u+v+w$, their $u,w$ coefficients sum to $1+\alpha,1+\beta$. Nonnegative barycentric columns can allocate the middle row with coefficients $$0\le t_l\le \min(a_l/\alpha,b_l/\beta),\quad\sum_l t_l=1,$$ iff the sum of these capacities is at least one: the remaining coefficients are $a_l-\alpha t_l,b_l-\beta t_l$, each column summing to one across $l$. The resulting assignments are affine, since their augmented matrix annihilates $G$, and fix $B$ while mapping the other vertices into $\operatorname{conv}B$.

By the angular signs, $-g_0,-g_5$ lie between $g_2,g_3$; $-g_4$ between $g_1,g_2$; $-g_1$ between $g_3,g_4$. Cramer's rule gives the two capacity sums $$S_1=(D_{35}-D_{03})/D_{23}-D_{14}/D_{12},\quad
S_2=(D_{02}-D_{25})/D_{23}-D_{14}/D_{34}.$$ Write $x=D_{12},y=D_{23},z=D_{34},u=D_{02},v=D_{35},
A=D_{13},B'=D_{24},h=-D_{14}>0$. All these quantities are positive. The zero row sum gives $y=-D_{03}-A+z+v=u+x-B'-D_{25}$. The Pluecker identity $xz-AB'-hy=0$ yields $$S_1-1=(A-z)/y+h/x=A(x-B')/(xy).$$ If $x\ge B'$ then $S_1\ge1$. Otherwise $y<u-D_{25}$, hence $S_2>1$. This establishes a retraction in every case.

# Seven-vertex upper bound in dimension three

Use the points in the accompanying exact certificate. The exposing normals there establish that all seven are vertices, and all 35 four-point determinants have absolute value at least two. If no pair collapses, exactly three original vertices $a,b,c$ are fixed and their images form the projected triangle. Choose an outside vertex $r$; write every outside vertex in affine coordinates of $(a,b,c,r)$ as $(b_1,b_2,b_3,h)$. Any such projection sends $r$ to barycentric coordinates $t_j$ with sum one, and maps the others to coordinates $b_j+h t_j$. Hence for each $j$ one needs $$\max_{h>0}(-b_j/h)\le t_j\le\min_{h<0}(-b_j/h),$$ the upper bound omitted if absent. In addition the sum of lower bounds is at most one and the sum of upper bounds is at least one (if finite). All 35 triples fail these necessary conditions.

For a pair direction there can be only one collapsed pair. Compute the planar hull of the six distinct projected points by the exact integer monotone-chain algorithm. Singleton extremes are fixed. All directions but two have at least four singleton extremes. In the two exceptions the merged point is extreme and three singleton extremes force the plane; the signed heights of the merged pair are respectively $(14,22)$ and $(-33,-19)$. Neither segment crosses the plane. Thus there is no retraction. The following standalone Python 3 certificate uses integer and rational arithmetic throughout. The accompanying `check.py` lists the seven integer points, gives their exposing normals, and checks all 35 triangle bases and 21 pair directions.

# Facet minimum: lower bound

For $d+1$ facets the polytope is a simplex. For $n=d+2$ facets write its irredundant inequalities $\ell_i(y)=b_i-a_i\cdot y\ge0$. Boundedness implies $\operatorname{cone}(a_i)=\mathbb R^d$, otherwise a separating nonzero direction gives a recession ray. Thus there are strictly positive weights $\mu_i$ with $\sum\mu_i a_i=0$: write each $-a_i$ as a nonnegative combination of normals and sum the resulting relations. The constant $M=\sum\mu_i b_i$ is positive by an interior point. Normalized slacks $x_i=\mu_i\ell_i(y)/M$ identify the polytope affinely with $$P=\{x\ge0:\sum x_i=1,\ \sum\lambda_i x_i=0\}$$ for some scalar $\lambda_i$ not all equal, by its dimension $n-2$. Choose distinct $i,j,k$ with $\lambda_j=\alpha\lambda_i+
(1-\alpha)\lambda_k,\ 0\le\alpha\le1$. Replace $x_j$ by zero and add $\alpha x_j,(1-\alpha)x_j$ to $x_i,x_k$ respectively. This preserves both equalities and nonnegativity, is idempotent, and fixes the original facet $x_j=0$. Its rank is $d-1$.

# Facet minimum: sharp examples

Put $n=d+3$ and choose distinct unit vectors $\lambda_i$ in three small arcs about the equilateral directions, in consecutive groups $A,B,C$ of sizes $2,2,d-1$. Choose no antipodal pairs. Every triple of one index from each group contains zero strictly inside its triangle, by continuity, and any set using only two groups lies in a strict halfplane. Let $$P=\{x\ge0:\sum x_i=1,\ \sum \lambda_i x_i=0\}.$$ The vertices are exactly the positive solutions supported on one index from each group: smaller supports cannot balance zero, larger ones have a nontrivial local tangent direction, and a three-index support gives a unique barycentric solution. Averaging all vertices gives strictly positive coordinates and hence dimension $n-3=d$. Averaging vertices avoiding index $i$ gives a point positive at every other coordinate since each group has at least two members. Thus all $n$ coordinate inequalities are facets, and these are all facets.

If $R$ is a retraction with nonzero kernel vector $v$, write $R(x)=x-h(x)v$ for an affine real function. Here $\sum v_i=0,\sum\lambda_i v_i=0$. The convex hulls of the $\lambda_i$'s with positive and negative coefficients intersect, by dividing those coefficients by their common mass. Distinct circle points are all extreme, and no three collinear, so a positive chord and a negative chord cross, with four cyclically alternating endpoints $a,b,c,e$ and signs $+,-,+,-$. Every vertex whose support triple omits at least one of $a,c$ and at least one of $b,e$ is fixed: the zero positive coordinate forces $h(x)\le0$, the zero negative one forces $h(x)\ge0$.

These fixed vertices affinely span the entire hull. To see this, let a linear form $\ell\cdot x$ vanish on all of them. For each allowed support triple $T$, there is a unique $t_T\in\mathbb R^2$ with $\ell_i=t_T\cdot\lambda_i$ for all $i\in T$, by the one-dimensional kernel of the $2\times3$ matrix. Triples sharing two indices have equal $t_T$; in particular a family with fixed pair and all third-group indices has common $t_T$. Such complete families in the same third group also agree across distinct fixed pairs, since that group has at least two independent vectors. The alternating endpoints have group-size multiplicities:

-   $2,2$: two forbidden pairs in the corresponding grid are disjoint row-column assignments. Every row and column survives; all allowed pairs and all third-group indices therefore yield one common $t$ covering every index.

-   $2,1,1$: let $a_1,a_2$ belong to the repeated group and $b,c$ to the other two. The forbidden pairs are $(a_1,b),(a_2,c)$ after relabeling, by cyclic alternation. All triples with $a_1$, $b'\ne b$, and any third-group index give one common $t_1$. All triples with $a_2,c'\ne c$, and any second-group index give one common $t_2$. The independent indices $b',c'$ are in both families, hence $t_1=t_2$. Every other repeated-group index is included by using $b',c'$.

-   $3,1$ or $4$: at most one forbidden pair crosses groups, since a within-group pair never occurs in a support triple. The first grid argument applies with at most one deleted pair.

Thus $\ell_i=t\cdot\lambda_i$ globally. The annihilator of the linear span of fixed vertices is precisely the two-dimensional row space of $\lambda$. Their linear span has dimension $n-2$; since $\sum x_i=1$, their affine span has dimension $n-3=d$. An affine map fixing these points is the identity on the affine hull, contradicting rank $d-1$. This proves the facet minimum.

# Related Work

The counts answer the generalized complexity question in (Makai and Martini 1996), p. 455, using Definition 3 on p. 452. Proposition 2 concerns ordinary shadows; it does not establish these generalized minima.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the proofs and exact integer certificate. No human peer review or Lean formalization is claimed.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot reviews checked the source, both proofs, and replayed the certificate.

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-makai1996 .csl-entry}
Makai, Endre, Jr., and Horst Martini. 1996. "On Bodies Associated with a Given Convex Body." *Canadian Mathematical Bulletin* 39: 448--59. <https://doi.org/10.4153/CMB-1996-053-7>.
:::
:::
