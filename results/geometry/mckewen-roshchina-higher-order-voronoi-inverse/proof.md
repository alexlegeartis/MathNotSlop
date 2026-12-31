# The inverse problem for higher-order Voronoi cells (2019)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

Every nonempty proper polyhedron in $\mathbb R^n$ whose dimension is not $n-1$ is a higher-order Voronoi cell of finitely many distinct sites. At fixed order $k\ge2$, a polyhedron of codimension $c\ge2$ and with $m$ relative facets requires exactly $\max\{k+2,c+2+m\}$ sites. A full-dimensional simplex requires exactly $k+n+1$ sites if $k\ge n+1$, and has no realization if $2\le k<n+1$. For an arbitrary full-dimensional polytope, a bounded family of finite polynomial feasibility tests determines the exact minimum at each prescribed order.

## Original question

Let $T\subset\mathbb R^n$ be a locally finite set of distinct sites and $S\subset T$ a finite nonempty subset of size $k$. Write $O=T\setminus S$ for the outside sites. The closed higher-order Voronoi cell of $S$ is

$$
V_T(S)=\{x:\max_{s\in S}\|x-s\|\le\inf_{t\in O}\|x-t\|\}.
 \tag{1}
$$

The norm is Euclidean and ties are allowed. Equivalently, if $O\ne\varnothing$,

$$
V_T(S)=\bigcap_{s\in S,\,t\in O}
 \{x:2\langle t-s,x\rangle\le\|t\|^2-\|s\|^2\}.
 \tag{2}
$$

McKewen and Roshchina [2019 preprint](https://arxiv.org/abs/1912.05102v1) established that no cell on discrete sites has dimension $n-1$ and asked the following inverse question.

> Is it true that any polyhedral set of dimension different to $n-1$ can be represented as a higher-order Voronoi cell in $\mathbb R^n$? What is the smallest number of sites $|T\cup S|$ needed to represent a given polytope as a $k$-th order Voronoi cell?
>
> McKewen–Roshchina, Question 6.2, p. 12 of [arXiv:1912.05102v1](https://arxiv.org/pdf/1912.05102v1#page=12).

The source permits arbitrary sets $S,T$ in its formula (1). Replacing $T$ by $T\cup S$ preserves $T\setminus S$ and the cell, so we use the usual site convention $S\subset T$, with $|T\cup S|=|T|$. Unless stated otherwise, $O$ is nonempty and $n\ge1$. By a polyhedron we mean an intersection of finitely many closed halfspaces, not necessarily bounded. A polytope is a bounded polyhedron. We answer the first part affirmatively for nonempty proper polyhedra, prove closed-form minima in two classes and give a finite exact characterization for the remaining polytopes. We treat empty and whole-space cells separately below.

## Full-dimensional polyhedra

**Theorem 1**. Let $P$ be a proper full-dimensional polyhedron with $m\ge1$ facets. For every $k\ge\max\{2,m\}$ there is a realization with exactly $k$ inside sites and $m$ outside sites.

*Proof.* Take $c\in\operatorname{int}P$ and write the irredundant facet inequalities as

$$
P=\{c+y:\langle n_i,y\rangle\le h_i,\ 1\le i\le m\},
$$

where each $n_i$ is a unit vector and $h_i>0$. Choose $B>0$ small, and put

$$
\lambda_i=2(\sqrt{h_i^2+B}-h_i),\quad
 s_i=c-\tfrac{\lambda_i}{2}n_i,\quad
 t_i=c+(2h_i+\tfrac{\lambda_i}{2})n_i.
$$

Then $\lambda_i^2/4+\lambda_i h_i=B$ and $t_i$ is the reflection of $s_i$ in the $i$th facet hyperplane. Each $s_i$ lies in $\operatorname{int}P$ for sufficiently small $B$; each $t_i$ lies outside that facet. Since the facet unit normals are distinct, the inside sites are pairwise distinct and so are the outside sites.

For $x=c+y$, put $\delta_i=h_i-\langle n_i,y\rangle$. We have

$$
\|x-s_i\|^2=\|y\|^2+B-\lambda_i\delta_i,\tag{3}
$$

$$
\|x-t_i\|^2-\|x-s_i\|^2=(4h_i+2\lambda_i)\delta_i.\tag{4}
$$

If $x\in P$, all $\delta_i\ge0$. For every $i,j$,

$$
\|x-s_j\|^2-\|x-s_i\|^2
 =\lambda_i\delta_i-\lambda_j\delta_j
 \le (4h_i+2\lambda_i)\delta_i.
$$

Hence all comparisons with outsiders hold. Conversely, comparing $s_i$ with $t_i$ for each $i$ gives $\delta_i\ge0$, by (4). The cell for $S=\{s_1,\ldots,s_m\}$ and $O=\{t_1,\ldots,t_m\}$ is therefore $P$.

If $m\ge2$, add $k-m$ distinct sites in the open segment between two of the original inside sites, avoiding existing sites. For any $x\in P$, the squared distance to each added point is at most the maximum squared distance to the original sites, by convexity. Existing comparisons remain; thus the enlarged cell is still $P$.

If $m=1$, the set $P$ is a halfspace. Add $k-1$ distinct sites on the open segment from $s_1$ to the midpoint of $s_1,t_1$ (on the boundary). Each new bisector against $t_1$ is parallel to the boundary and lies on its outside. Its comparison therefore holds on all of $P$; the old comparison still defines $P$.

For order $k=1$, the usual construction by reflecting one interior point in all $m$ facet hyperplanes uses $m$ outside sites. Each facet requires a comparison with an outside site, so $m+1$ total is the exact minimum at order one.

## The exact minimum in codimension at least two

Let $N_k(P)$ denote the minimum *total* number of distinct sites in a finite realization with $|S|=k$, and put $N_k(P)=\infty$ when no such realization exists.

**Theorem 2**. Let $P$ be a nonempty polyhedron with affine hull $L$ of codimension $c\ge2$ and with $m$ facets relative to $L$. Set $m=0$ if $P=L$, including the case of a singleton. For every integer $k\ge2$,

$$
N_k(P)=\max\{k+2,c+2+m\}.
 \tag{5}
$$

*Lower bound.* Suppose $P=V_T(S)$ with $T$ finite. Fix $x_0\in\operatorname{relint}P$. At least one comparison in (2) is tight there: otherwise all comparisons stay strict in a small full-dimensional neighborhood. Let

$$
r=\max_{s\in S}\|x_0-s\|=\min_{t\in O}\|x_0-t\|>0
$$

and let $A\subset S$ and $C\subset O$ consist of the sites at distance $r$ from $x_0$. Positivity of $r$ follows from distinctness. The tight comparisons are exactly $A\times C$. An affine inequality containing $P$ that is tight at a relative interior point is an equality on $L$. Thus each $t-s$, for $s\in A,t\in C$, lies in the orthogonal complement $W=(L-L)^\perp$ of the direction space of $L$. Since all cross pairs occur, the sites in $A\cup C$ have the same orthogonal projection $p$ onto $L$. Their perpendicular components lie on a common sphere in $W$ of radius $R>0$, obtained by subtracting $\|x_0-p\|^2$ from their squared distances to $x_0$.

The cone of cross differences $C-A$ is all of $W$. Otherwise its polar cone contains a nonzero $w\in W$ with $\langle t-s,w\rangle\le0$ for every active comparison. For small $\epsilon>0$, the inactive comparisons remain strict at $x_0+\epsilon w$, and the active comparisons hold there as well, a contradiction to $P\subset L$. Consequently the perpendicular components of $A\cup C$ affinely span $W$. Moreover, $0$ belongs to the convex hull of $C-A$: choose a nonzero cross difference and express its negative as a nonnegative combination of cross differences, then normalize the resulting dependence. Grouping the coefficients of the inside and outside sites gives

$$
\operatorname{conv}A\cap\operatorname{conv}C\ne\varnothing.
$$

This is a nontrivial affine dependence among distinct points spanning a $c$-dimensional affine space, so $|A|+|C|\ge c+2$. Neither set is a singleton, because a point of a Euclidean sphere cannot be a convex combination of other distinct points of that sphere. In particular $|A|,|C|\ge2$.

Choose $a_0\in A$ and $t_0\in C$. On $L$ their squared distances agree; denote that common function by $g(x)$. On $L$ the cell condition is exactly

$$
\|x-s\|^2\le g(x)\ (s\in S),\qquad
 \|x-t\|^2\ge g(x)\ (t\in O).
 \tag{6}
$$

One direction follows from comparisons with $a_0$ and $t_0$; the reverse direction follows by transitivity. For active sites the inequalities are equalities on $L$. Each inactive site contributes just one affine inequality on $L$, by canceling the common squared norm. At a relative interior point of each relative facet, at least one nonconstant defining inequality must be tight, and its equality hyperplane must be that facet hyperplane. Thus there are at least $m$ distinct inactive sites. We obtain $|T|\ge c+2+m$ and, separately, $|T|\ge k+2$ since $|C|\ge2$.

*Attainment.* Choose orthogonal coordinates $(y,w)\in L\times W$ with $L=\{w=0\}$, using a relative interior point of $P$ as origin. Write the irredundant relative facets as

$$
\langle n_i,y\rangle\le h_i,\quad 1\le i\le m,\quad
 \|n_i\|=1,\quad h_i>0.
$$

When $m=0$ there are no facet operations below. Take any $R>0$ and set $a=\min(k,c)$, $b=c+2-a$. Both $a,b\ge2$. Split $W$ orthogonally into subspaces of dimensions $a-1,b-1$. Put the $a$ vertices of a centered regular simplex of radius $R$ in the first subspace as inside sites, and the $b$ vertices of such a simplex in the second as outside sites, all with projection $0$ onto $L$.

The comparisons between these initial sites force $w=0$. Indeed, their radii coincide and the comparisons read $\langle t-s,w\rangle\le0$. Summing over all $ab$ cross pairs gives zero by the centering identities. Every term is thus zero. The differences span $W$: summing over outside sites yields $-bs$ for each inside site, and summing over inside sites yields $at$ for each outside site. The common squared distance of these initial sites on $L$ is $g(y)=\|y\|^2+R^2$.

Allocate $e=\min(m,k-a)$ facets to additional inside sites, and $m-e$ facets to additional outside sites. For an inside facet choose a small $\lambda_i>0$ and a perpendicular vector $w_i\in W$ with

$$
z_i=-\lambda_i n_i,\qquad
 \|w_i\|^2=R^2-2\lambda_i h_i-\lambda_i^2.
$$

The right-hand side is positive for sufficiently small $\lambda_i$. The squared distance from $(y,0)$ to the new site $(z_i,w_i)$, minus $g(y)$, equals $2\lambda_i(\langle n_i,y\rangle-h_i)$. Thus the inside comparison in (6) imposes exactly the required relative facet.

For an outside facet instead take

$$
z_i=\lambda_i n_i,\qquad
 \|w_i\|^2=R^2+2\lambda_i h_i-\lambda_i^2.
$$

The squared-distance difference is now $2\lambda_i(h_i-\langle n_i,y\rangle)$, and the outside comparison in (6) imposes exactly that facet. Choose the lengths $\lambda_i$ positive, pairwise distinct and sufficiently small. Hence all added facet sites have pairwise distinct nonzero projections on $L$, and differ from the initial sites.

The initial comparisons still force $w=0$, and on $L$ every cross comparison is equivalent to the two groups in (6). If $k-a-e>0$ further inside sites are required, choose distinct points of the open segment joining two initial inside sites. Their projections are zero and their perpendicular norms are strictly less than $R$, so that their squared distances are strictly less than $g(y)$ throughout $L$. This adds no restrictions. The cell of the enlarged sets is exactly $P$.

The total number of sites is $k+b+m-e$. Using $k+b=\max(k+2,c+2)$ and $e=\min(m,k-a)$, this is

$$
k+b+m-e=\max\{k+2,c+2+m\}.
$$

It attains the lower bound. The construction also applies when $m=0$, when $P$ is a singleton, and when $P$ is unbounded.

## The exact minimum for simplices

**Theorem 3**. For an $n$-dimensional simplex $P$ in $\mathbb R^n$ and $k\ge2$,

$$
N_k(P)=
 \begin{cases}
  \infty, & 2\le k<n+1,\\
  k+n+1, & k\ge n+1.
 \end{cases}
 \tag{7}
$$

At order one, $N_1(P)=n+2$.

*Proof.* In any finite realization of a full-dimensional polytope, each facet must be generated by some comparison $s_i,t_i$ in (2). Indeed, at a relative interior point of the facet at least one comparison is tight. Its equality hyperplane contains the facet and, since the sites are distinct, is exactly the facet hyperplane. On that entire facet the common distance of the generating pair is respectively maximum over insiders and minimum over outsiders, since all cross comparisons hold.

Assume that one insider $s$ occurs in the generating pairs for two different simplex facets. The union of these two facets contains every vertex of a simplex, so $s$ is farthest among insiders at every vertex, and thus throughout $P$; differences of squared distances are affine. On any facet $i$ it follows that

$$
\|x-s_i\|\le\|x-s\|\le\|x-t_i\|=\|x-s_i\|.
$$

As $s,t_i$ are distinct, their equality hyperplane is the facet hyperplane, with $s$ on the strict inner side. Hence $s\in P$. But at $x=s$, the site $s$ is not farthest among insiders, because $k\ge2$. This contradiction proves that the $n+1$ chosen inside labels are distinct.

Similarly, if one outsider $t$ occurs in generating pairs for two facets, it is nearest among outsiders at every vertex and, by affineness, throughout $P$. On every facet it ties the generating insider. Since these two sites are distinct, their equality hyperplane is the facet hyperplane, with $t$ strictly on the outer side. No point lies strictly beyond all facets of a bounded full-dimensional simplex: taking an interior point $c$ and writing $P$ as in Theorem 1, the inequalities $\langle n_i,t-c\rangle>h_i>0$ for every $i$ would make $c-t$ a nonzero recession direction. Thus the $n+1$ chosen outsiders are also distinct.

Any finite realization therefore requires at least $n+1$ insiders and $n+1$ outsiders. When $k\ge n+1$, Theorem 1 attains this bound. The order-one assertion follows from ordinary reflection.

## An exact test for arbitrary full-dimensional polytopes

**Theorem 4**. Let $P$ be a full-dimensional polytope with vertices $v_1,\ldots,v_r$ and irredundant facet inequalities $\langle n_i,x\rangle\le b_i$, $1\le i\le m$, with $n_i\ne0$. At fixed $k\ge1$ its minimum site count or infeasibility is determined by finitely many systems of polynomial equalities and inequalities.

*Proof.* For given $k,\ell\ge1$, introduce sites $s_1,\ldots,s_k,t_1,\ldots,t_\ell$. For each assignment

$$
f:\{1,\ldots,m\}\longrightarrow
 \{1,\ldots,k\}\times\{1,\ldots,\ell\},
$$

impose the following conditions:

1.  All squared distances between distinct site labels are strictly positive.

2.  For every vertex $v_j$ and every cross pair $s_p,t_q$,

$$
\|v_j-s_p\|^2\le\|v_j-t_q\|^2.
$$

3.  For each $i$, if $f(i)=(p,q)$, impose

$$
\begin{aligned}
      \langle n_i,s_p\rangle&<b_i,\\
      t_q&=s_p+
      \frac{2(b_i-\langle n_i,s_p\rangle)}{\|n_i\|^2}n_i.

    \end{aligned}
$$

Denominators are positive constants, so these are polynomial conditions. Necessity follows from the facet-generation argument in Theorem 3; the outsider must be the reflection of the insider in the facet hyperplane. Conversely, condition 2 implies that all comparisons hold throughout $P$ by affineness, while condition 3 supplies every exact facet inequality. Hence the cell equals $P$.

It is enough to test $1\le\ell\le m$. Indeed, in a finite realization choose one generating pair per facet and keep all insiders but only those outsiders which occur in the pairs. The resulting cell contains $P$ and satisfies its $m$ facet inequalities. This pruning argument also applies for locally finite $T$ with finite $S$: on a bounded neighborhood of a relative interior point of any facet the distances to the insiders are bounded, so sufficiently distant outside sites impose only strict inequalities there. Only finitely many outside sites are relevant by local finiteness. A comparison generating the facet can be selected as above. Doing this for all finitely many facets produces the finite reduction.

Consequently

$$
N_k(P)=k+\min\{\ell\in\{1,\ldots,m\}:
 \text{at least one system is feasible}\},
$$

with minimum of the empty set understood as $\infty$. For algebraic input, quantifier elimination in real closed fields gives a finite exact test of feasibility, and hence computes the integer minimum. Witnesses may be chosen real algebraic. For arbitrary real coefficients the systems give an exact finite semialgebraic criterion, with those coefficients treated as parameters. No computability from inexact or unspecified real input is asserted. This is an exact characterization, not an efficiency estimate or a closed-form formula in the general case.

## Excluded dimensions and conventions

Corollary 3.4 of [2019 preprint](https://arxiv.org/abs/1912.05102v1) excludes dimension $n-1$ for locally finite sites. Theorems 1 and 2 realize every other dimension for nonempty proper polyhedra by finite sites. At order one a locally finite set of distinct sites gives a cell containing a neighborhood of its insider, so a nonempty lower-dimensional cell is impossible.

If $S=T$ is allowed, the outside infimum in (1) is $+\infty$ and the whole space has $N_k(\mathbb R^n)=k$. If a nonempty outside set is required, the whole space cannot occur, since each comparison is a proper halfspace. If empty polyhedra are admitted and $k\ge2$, take insiders including $\pm e_1$ and one outside site $0$. The two corresponding inequalities against $0$ are incompatible. Additional distinct insiders do not change emptiness, giving exactly $k+1$ sites, which is minimal since at least one outsider is required. At order one the cell is never empty.

## Related Work

Goberna, Rodríguez and Vera de Serio [2012](https://doi.org/10.1016/j.laa.2011.12.016), Section 3, equation (9), give the first-order inverse construction by reflecting in the defining hyperplanes. Goberna, Martínez-Legaz and Vera de Serio [2016](https://doi.org/10.1016/j.laa.2016.04.004) studied the inverse mapping for ordinary first-order Voronoi cells. Martínez-Legaz, Roshchina and Todorov [2019](https://doi.org/10.1007/s10957-019-01555-2) developed the halfspace representation and higher-order structure, including redundant comparisons and finite cases. Their Theorem 2.6 (p. 12 of arXiv:1811.10257v4) shows that the bisector of two inside sites avoids relative interiors of facets, which already excludes full-dimensional simplices at order two in dimensions at least two. Their Proposition 3.3 treats the planar four-site triangle obstruction. For order $k\ge2$, Theorem 3 here extends the facet argument to arbitrary orders, numbers of outsiders and dimensions.

McKewen and Roshchina [2019 preprint](https://arxiv.org/abs/1912.05102v1), Theorem 2.1, Proposition 2.3, Theorem 3.1 and Corollary 3.4, gave ball and halfspace formulations and the dimension criterion, including the impossibility of dimension $n-1$. Figure 5 already illustrates a triangle at order three and a square at order two. The present construction provides uniform realizations; the lower-dimensional minimum uses the affine dependence of the active sites on a common sphere, together with one inactive site per relative facet.

Virga's seminar at the University of Alicante on 4 November 2026 [seminar abstract](https://dmat.ua.es/es/investigacion/documentos/2026-11-04-charla-micaela-virga.pdf) specifically addressed representability of planar triangles as higher-order cells using semi-infinite linear systems. The available abstract lists the topic but not the precise conclusions or site minima; we make no priority claim for the planar triangle case by itself.

In later work, Ridolfi, Vera de Serio and Virga [2026](https://doi.org/10.1007/s10957-026-03118-8) study dimensions of higher-order cells for arbitrary possibly infinite site sets. Their published abstract concerns nonemptiness, possible dimensions and sufficient conditions excluding dimension $n-1$; it does not state an inverse representation of prescribed polyhedra or a minimum-site formula. We could not inspect the full article. McKewen's earlier honours thesis [2019 thesis listing](https://www.unsw.edu.au/science/our-schools/maths/student-life-resources/honours-year/past-honours-students), cited in [2019 preprint](https://arxiv.org/abs/1912.05102v1), was located in the university's thesis listing but its full text was not available. These access limitations preclude an unqualified priority claim. The exact finite feasibility criterion above uses standard real-algebraic quantifier elimination; no novelty is claimed for that general theorem or for the ordinary facet-reflection construction.

## AI Usage

OpenAI Dot developed the constructions, lower bounds and finite feasibility criterion, and examined the original problem and related literature.

## AI Reviewers

Two independent OpenAI Dot reviewers, one working blind to the other's review, checked the exact original question, the constructions and lower bounds, the finite feasibility test and related literature.

## References

1. Ryan McKewen and Vera Roshchina, *Dimension and structure of higher-order Voronoi cells on discrete sites*, [arXiv:1912.05102v1](https://arxiv.org/abs/1912.05102v1), 2019.
2. M. A. Goberna, M. M. L. Rodríguez and V. N. Vera de Serio, *Voronoi cells via linear inequality systems*, Linear Algebra and its Applications 436 (2012), 2169–2186. [DOI](https://doi.org/10.1016/j.laa.2011.12.016).
3. M. A. Goberna, J. E. Martínez-Legaz and V. N. Vera de Serio, *The Voronoi inverse mapping*, Linear Algebra and its Applications 504 (2016), 248–271. [DOI](https://doi.org/10.1016/j.laa.2016.04.004).
4. Juan Enrique Martínez-Legaz, Vera Roshchina and Maxim Todorov, *On the Structure of Higher Order Voronoi Cells*, Journal of Optimization Theory and Applications 183 (2019), 24–49. [DOI](https://doi.org/10.1007/s10957-019-01555-2); [arXiv:1811.10257v4](https://arxiv.org/abs/1811.10257v4).
5. Micaela A. Virga, [*Problema inverso de celdas de Voronoi de orden superior aplicado a triángulos*](https://dmat.ua.es/es/investigacion/documentos/2026-11-04-charla-micaela-virga.pdf), Seminario de Matemáticas, Universidad de Alicante, 4 November 2026.
6. Andrea B. Ridolfi, Virginia N. Vera de Serio and Micaela A. Virga, *Dimension of Higher-Order Voronoi Cells*, Journal of Optimization Theory and Applications 211 (2026), Article 49. [DOI](https://doi.org/10.1007/s10957-026-03118-8).
7. Ryan McKewen, [*Robust Cell-Wise Construction of Higher Order Voronoi Diagrams and Applications on Infinite Point Sets*](https://www.unsw.edu.au/science/our-schools/maths/student-life-resources/honours-year/past-honours-students), honours thesis, University of New South Wales, 2019.
