# Simplicial polytopes with dispersed edge directions (2003)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## The question

Alt, Glisse and Goaoc, [*On the worst-case complexity of the silhouette of a polytope*](https://www.cccg.ca/proceedings/2003/12.pdf#page=3), CCCG 2003, pp. 51–55, restrict their paper after §2 to triangulated fat polytopes with uniformly bounded edge lengths. Lemma 7 assumes that the maximum apparent length is $O(\sqrt n)$ and that the number of edges nearly parallel to any viewing direction (within angle $\Theta(n^{-1/6})$) is $O(n^{2/3})$. Immediately following Theorem 8, the authors ask:

> However, to the best of our knowledge, whether there exists or not a polytope meeting the conditions of Lemma 7 is an open question.

The unrestricted version without triangulation follows from a standard zonotope construction. We establish the existence within the triangulated fat context, in fact with strictly simplicial polytopes. Fatness means the ratio of enclosing and enclosed ball radii is bounded independently of size. The apparent length is the perimeter of the orthogonal projection, maximized over viewing directions.

**Theorem.** There is an unbounded family of convex simplicial three-dimensional polytopes $P$ with $n$ edges such that:

1. Every edge has length in $[4/5,11/5]$.
2. $P$ contains and is contained in concentric balls with radii $\Theta(\sqrt n)$.
3. The maximum apparent length is $O(\sqrt n)$.
4. For every fixed $b>0$, uniformly over unit vectors $\delta$, at most $O_b(n^{2/3})$ edges make an unoriented angle at most $b n^{-1/6}$ with $\delta$.

All triangular facets can also have angles bounded away from zero and $\pi$. We use acute angles between unoriented lines, so the result includes oriented caps. No assertion is made for every prescribed integer $n$.

## A perturbed spherical net

Use chordal distance on the unit sphere $S^2$. Let $0<h<1/10$. Choose a maximal $h$-separated finite set $Q=\{q_1,\ldots,q_N\}$ on $S^2$. The open chordal caps of radius $h/2$ about these sites are disjoint, and the caps of radius $h$ cover the sphere. A chordal cap of radius $r\in[0,2]$ has area $\pi r^2$, so
$$
4h^{-2}\le N\le16h^{-2}.
\tag{1}
$$
Independently choose $p_i$ uniformly, with respect to surface area, in the chordal cap of radius $h/10$ about $q_i$. For every choice of the points,
$$
 |p_i-p_j|\ge4h/5 \quad (i\ne j),\qquad
 \min_i|u-p_i|\le11h/10\quad (u\in S^2).
\tag{2}
$$
Write $K=\operatorname{conv}\{p_i\}$. Its support function obeys
$$
1-\tfrac12(11h/10)^2\le h_K(u)\le1,\qquad u\in S^2,
\tag{3}
$$
since $u\cdot p_i=1-|u-p_i|^2/2$. Thus $K$ contains the ball of the radius on the left of (3) and is contained in the unit ball. All $p_i$ are exposed vertices by the tangent planes to the sphere. Almost surely no four are coplanar: any three distinct sphere points are noncollinear, the plane they determine intersects the sphere in a circle of area zero, and the fourth point has a conditional surface density. Hence, almost surely, $K$ is a simplicial three-polytope with $N$ vertices and $n=3N-6$ edges, by Euler's formula and triangular facets.

Each edge $[p_i,p_j]$ lies in a facet with supporting normal $u$. Both endpoints lie within chordal distance $11h/10$ of $u$ by (3). Consequently
$$
4h/5\le|p_i-p_j|\le11h/5.
\tag{4}
$$
In particular, $|q_i-q_j|\le12h/5<3h$. Introduce the deterministic graph $G$ on the sites, joining pairs at distance at most $3h$. It includes every possible hull edge. Its maximum degree $D$ is at most $49$, since the disjoint open $h/2$-caps of the neighbors of a site lie in its cap of radius $7h/2$. Greedy edge coloring partitions $G$ into at most $2D-1$ matchings: an edge has at most $2(D-1)$ already colored adjacent edges.

## Angular occupancy

Set $\alpha=h^{1/3}$, and assume $h$ is sufficiently small that $10\alpha<1$. Fix a unit vector $\delta$. For each candidate pair $ij$ of $G$, let $X_{ij}$ indicate that the unoriented angle of its line $p_i-p_j$ with $\delta$ is at most $2\alpha$. We count all such candidate pairs, regardless of whether they are hull edges; this is important for independence inside each matching.

### Equatorial localization

Put $w=(p_j-p_i)/|p_j-p_i|$. The identity $|p_i|=|p_j|=1$ implies
$$
p_i\cdot w=-|p_i-p_j|/2.
$$
For candidate pairs the chord length is at most $3h+2h/10<4h$. On the event $X_{ij}=1$, one of $\delta$ and $-\delta$ is within Euclidean distance $2\alpha$ of $w$. Therefore
$$
 |q_i\cdot\delta|\le |q_i-p_i|+|p_i\cdot w|+2\alpha
 \le h/10+2h+2\alpha<5\alpha,
\tag{5}
$$
and similarly for $q_j$. Only pairs with both endpoints in this equatorial belt can contribute. Its sites have disjoint $h/2$-caps lying in the wider belt $|\delta\cdot x|\le5\alpha+h/2$, of area at most $4\pi(5\alpha+h/2)$. By the cap area formula and (1), there are $O(\alpha h^{-2})=O(N\alpha)$ such sites. The bounded degree of $G$ shows that at most $O(N\alpha)$ candidate pairs can have nonzero indicators, uniformly in $\delta$.

### A conditional slab estimate

Fix $p_i$ for a candidate pair and choose a deterministic unit vector $e$ orthogonal to both $\delta$ and $q_j$. Such a vector exists also when these two vectors are parallel. On $X_{ij}=1$, $|e\cdot w|\le\sin(2\alpha)\le2\alpha$. Using the chord length bound, we get
$$
 |e\cdot p_j-e\cdot p_i|\le8h\alpha.
\tag{6}
$$
Thus $p_j$ must lie in a slab of width $16h\alpha$ in the $e$-coordinate.

Choose a unit vector $v$ completing the orthonormal basis $q_j,e,v$. Near $q_j$ use the height-longitude coordinates
$$
 x=t e+\sqrt{1-t^2}(\cos\phi\, q_j+\sin\phi\,v).
$$
The sphere's surface area element is $dt\,d\phi$. In the cap $|x-q_j|\le h/10$, we have $|t|\le h/10$ and $\cos\phi\ge1-h^2/200$. Choosing $-\pi\le\phi\le\pi$, the inequality $1-\cos\phi\ge2\phi^2/\pi^2$ gives $|\phi|=O(h)$. The intersection of this cap with any interval of $t$ of length $16h\alpha$ therefore has area $O(h^2\alpha)$. The cap itself has area $\pi h^2/100$. Hence
$$
 \Pr(X_{ij}=1\mid p_i)\le C_1\alpha
\tag{7}
$$
for an absolute constant $C_1$, uniformly in $\delta$ and the conditioned point.

### The simultaneous estimate

For a matching $M$ of $G$, the variables $X_{ij}$ are independent, since their endpoint sets are disjoint. By (5) and (7),
$$
 S_M(\delta)=\sum_{ij\in M}X_{ij},\qquad
 \mathbb E S_M(\delta)\le C_2 N\alpha^2.
$$
The exponential moment at parameter one is bounded by
$$
 \mathbb E\exp S_M(\delta)
 =\prod_{ij\in M}\bigl(1+(\mathrm e-1)\Pr(X_{ij}=1)\bigr)
 \le \exp((\mathrm e-1)C_2N\alpha^2).
$$
Choose $A>(\mathrm e-1)C_2+1$. Markov's inequality yields
$$
 \Pr(S_M(\delta)\ge A N\alpha^2)\le\exp(-N\alpha^2).
\tag{8}
$$

Take an angular $\alpha$-net $Z$ on $S^2$ of size at most $C_3\alpha^{-2}$, obtained by maximal separation and area comparison of half-caps. A union bound on (8), over all matchings and all $\delta_0\in Z$, gives failure probability at most
$$
 C_3(2D-1)\alpha^{-2}\exp(-N\alpha^2)=o(1),
$$
since $N\alpha^2\ge4h^{-4/3}$. Thus for sufficiently small $h$ we can select a simplicial realization of $K$ having $S_M(\delta_0)<A N\alpha^2$ for every matching and every net direction. This requires independence only within a matching, not independence of actual hull edges or of different viewing directions.

Now let $\delta$ be arbitrary and choose $\delta_0\in Z$ at spherical distance at most $\alpha$. Any unoriented edge line making angle at most $\alpha$ with $\delta$ has a unit representative within spherical angle $2\alpha$ of $\delta_0$, by the triangle inequality. It is counted among the candidate pairs for $\delta_0$. Hence at most $(2D-1)A N\alpha^2$ such edges exist for every $\delta$. By $n=3N-6$ and (1),
$$
 \alpha=\Theta(n^{-1/6}),\qquad N\alpha^2=\Theta(n^{2/3}).
\tag{9}
$$
A cap of any fixed multiple of $\alpha$ can be covered by a bounded number of caps of radius $\alpha$, by taking a maximal $\alpha$-separated set in it and comparing disjoint half-caps with the area of the enlarged cap. This proves the angular estimate for every fixed multiplier.

## Rescaling

Set $P=h^{-1}K$ for the selected realization. Its edge lengths lie in $[4/5,11/5]$ by (4). The radii of the concentric enclosing and enclosed balls in (3) become $h^{-1}$ and $(1-\tfrac12(11h/10)^2)h^{-1}$, respectively, both $\Theta(\sqrt n)$. Any orthographic projection is contained in a disk of radius $h^{-1}$. Its perimeter is at most $2\pi/h=O(\sqrt n)$ by monotonicity of planar convex perimeter, also valid for exceptional viewing directions. Edge angles are unchanged by rescaling.

Finally, a facet plane of $K$ with normal $u$ cuts the unit sphere in a circle of radius $\sqrt{1-h_K(u)^2}\le11h/10$. Every side of the triangular facet has length at least $4h/5$. By the sine rule, the sine of each angle is at least $4/11$. Thus there is a uniform lower bound for all angles and for their distance from $\pi$. This completes the construction.

## The unrestricted version and related work

Without the triangulation requirement there is a standard zonotope construction. Take $m$ unit vectors $v_j$ with quasi-uniform unoriented directions (spacing of order $m^{-1/2}$) and perturb them generically so that every triple is linearly independent. Area comparison gives $O(m\beta^2+1)$ directions in each cap of radius $\beta$. In the zonotope $\sum_j[-v_j/2,v_j/2]$, each generator direction gives $2(m-1)$ edges of length one: the supporting normals run through the open arcs of $v_j^\perp\cap S^2$ cut by the other $m-1$ perpendicular great circles. Each arc has a distinct sign pattern on the other generators and exposes the translated segment parallel to $v_j$. There are $n=2m(m-1)$ edges, diameter at most $m$, apparent length at most $\pi m$, and at angular scale $\beta=\Theta(n^{-1/6})$ the cap count is
$$
 O\bigl(m(m\beta^2+1)\bigr)=O(n^{2/3}).
$$
The facets of this generic zonotope are parallelograms, not triangles. The preceding theorem addresses the triangulated context instead of claiming that this elementary unrestricted construction is new.

Appendix B of [Alt, Glisse and Goaoc](https://www.cccg.ca/proceedings/2003/12.pdf) uses local perturbations of a subdivided tetrahedron for their different silhouette bound. [Glisse's September 2003 thesis, §3.3.4, p. 7](https://geometrica.saclay.inria.fr/team/Marc.Glisse/etudes/dea.pdf#page=8) repeats the existence question, and [§4.3.1, p. 10](https://geometrica.saclay.inria.fr/team/Marc.Glisse/etudes/dea.pdf#page=11) already gives $O(\sqrt n)$ worst-case silhouette complexity for regular approximations of a strictly convex surface. [Kettner and Welzl](https://doi.org/10.1007/978-3-642-60607-6_25) had earlier estimated average silhouette complexity for sphere approximations; [Glisse and Lazard, Theorem 1](https://arxiv.org/abs/cs/0702087v1) established average estimates for triangulated approximations. These results concern silhouette edges, not the occupancy of all edge directions in small angular caps.

The closest related random construction is due to [Glisse, Lazard, Michel and Pouget](https://doi.org/10.20382/jocg.v7i1a5). For a Poisson point process on the sphere they obtained expected maximum silhouette complexity $\Theta(\sqrt n)$, and their proof uses equatorial localization, a viewing-direction net and concentration for dependent variables. These ideas are relevant antecedents to the method used here. The independent perturbations of a quasi-uniform separated net preserve deterministic length and fatness bounds; the conditional slab estimate (7) supplies an additional factor $\alpha$ for the count of all near-parallel edges. Neither a small maximum silhouette nor its expected value alone implies this edge-direction count. The contribution of the present note is the simultaneous angular distribution within the specified triangulated class, not a new silhouette complexity theorem.

## References

- H. Alt, M. Glisse and X. Goaoc, [*On the worst-case complexity of the silhouette of a polytope*](https://www.cccg.ca/proceedings/2003/12.pdf), Proceedings of CCCG 2003, 51–55.
- M. Glisse, [*On the theoretical complexity of the silhouette of a polyhedron*](https://geometrica.saclay.inria.fr/team/Marc.Glisse/etudes/dea.pdf), DEA thesis, 5 September 2003.
- L. Kettner and E. Welzl, [*Contour edge analysis for polyhedron projections*](https://doi.org/10.1007/978-3-642-60607-6_25), in Geometric Modeling: Theory and Practice, Springer, 1997, 379–394.
- M. Glisse and S. Lazard, [*An upper bound on the average size of silhouettes*](https://doi.org/10.1007/s00454-008-9089-3), Discrete & Computational Geometry 40(2) (2008), 241–257; [arXiv:cs/0702087v1](https://arxiv.org/abs/cs/0702087v1) (2007).
- M. Glisse, S. Lazard, J. Michel and M. Pouget, [*Silhouette of a random polytope*](https://doi.org/10.20382/jocg.v7i1a5), Journal of Computational Geometry 7(1) (2016), 86–99.

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

A separate OpenAI Dot agent checked the mathematical proof, original formulation and related literature. No human peer review or Lean formalization of this note is claimed.
