# The question

A *hunk* is a bounded set $S$ with connected interior and $S=\overline{\operatorname{int}S}$. Let $C=\mathbb R^n\setminus S$. For a set $A$, write $aA$ for the points $y$ accessible by a half-open segment $[x,y)\subset A$ from some $x\in A$. Rodríguez assumes $aS=S$ and $aC=\overline C$. The *half-line property* says that every point of $C$ begins a closed ray contained in $C$. The *shining boundary property* says that $C$ has no bounded connected component and that every boundary point of $S$ begins a closed ray disjoint from $\operatorname{int}S$. In her planar theorem the two properties are equivalent (Rodríguez 1997, Theorem 2.5).

> Does the equivalence between the half-line property and the shining boundary property extend beyond dimension two, or is there a counterexample? (Paraphrase.) *Rodríguez, p. 23 (1997)*



**Theorem 1**. *For every $n\geq3$ there is a hunk $S\subset\mathbb R^n$, a finite union of closed axis-parallel boxes with rational coordinates, such that $aS=S$ and $aC=\overline C$, and $S$ has a shining boundary but not the half-line property. In fact $0\in C$ and every ray from $0$ meets $\operatorname{int}S$.*



# Construction

Set $$a=\tfrac1{100},\qquad \varepsilon=\tfrac1{1000},\qquad
 r=1+\varepsilon,\qquad b=\tfrac1{20},\qquad \eta=\tfrac1{100}.$$ Start with the closed cubical shell $$S_0=\{x:1\leq\|x\|_\infty\leq r,\ \
       \text{for every }i\text{ some }k\ne i\text{ has }|x_k|\geq a\}.$$ This leaves an open aperture at the center of each of the $2n$ faces. At the face with axis $i$ and sign $\sigma\in\{-1,1\}$, attach a narrow *post* $P_{i,\sigma}$ and a wider *plate* $B_{i,\sigma}$: $$\begin{aligned}
 P_{i,\sigma}
   &=\{x:r-\varepsilon/2\leq\sigma x_i\leq2+\eta/2,\ \
            2a\leq-\sigma x_k\leq3a \text{ for all }k\ne i\},\\
 B_{i,\sigma}
   &=\{x:2\leq\sigma x_i\leq2+\eta,\ \
            |x_k|\leq b \text{ for all }k\ne i\}.
\end{aligned}$$ Let $S$ be the union of $S_0$ with all these posts and plates. Each post joins the shell to its plate and lies to one side of its aperture. Its transverse box is strictly contained in the plate’s transverse box. Distinct attachments are disjoint, since each has axial magnitude greater than $1$ and all its transverse magnitudes at most $b$.

# Regularity and connected complement

The set $S_0$ is the closure of its interior. In its defining inequalities one may perturb coordinates of magnitude near $1$ or $r$ to make the radial bounds strict, and increase every coordinate of magnitude exactly $a$ to make the aperture bounds strict. On any layer $\|x\|_\infty=t$, $1<t<r$, the portion in $\operatorname{int}S_0$ is the boundary of the cube $[-t,t]^n$ with one centered closed $(n-1)$-box removed from the relative interior of each face. Every punctured face is path-connected, as $n-1\geq2$: a ray from its center through any point outside the removed box continues to the outer face boundary without re-entering that box. The faces join along their outer ridges. All layers meet the segment $\{(t,\ldots,t):1<t<r\}$. Thus $\operatorname{int}S_0$ is path-connected. The interiors of a post and the shell overlap, as do the interiors of that post and its plate. The union of these interiors is therefore connected and dense in $S$. Every other point of $\operatorname{int}S$ has a ball in $\operatorname{int}S$ meeting that union. This proves that $S$ is a hunk.

The defining coordinate thresholds cut space into a finite rectangular grid, including the unbounded outside cells. Any point in $\overline C$ is in the closure of some open full-dimensional grid cell contained in $C$. Indeed, approximate it by points of $C$ avoiding the grid hyperplanes and take a recurring cell. The half-open segment from an interior point of this convex cell to the limiting point stays in the cell, giving $aC=\overline C$. Similarly every point of $S$ belongs to the closure of a full-dimensional grid cell in $\operatorname{int}S$, so is linearly accessible in $S$; closedness gives $aS=S$. This also shows that $S$ is a finite union of closed rational boxes.

Any point of $C$ with $\|x\|_\infty\leq r$ lies in the open inner cube or in an open aperture. In an aperture one can move the axial coordinate toward zero, keeping the transverse coordinates fixed, to reach the inner cube. This connects such points to $0$; the aperture on the first positive axis in turn connects $0$ to $(3/2)e_1$. If $x\in C$ has $|x_i|>r$, freeze its $i$-th coordinate. In that plane the section of $S$ is empty or a single closed box: only one face’s attachment can be present, and its transverse post box is nested in its plate box. The point can escape to infinity in that plane by increasing the magnitude past an endpoint of one transverse interval. This also applies to $(3/2)e_1$. These paths all reach the connected exterior of a large cube. Hence $C$ is path-connected.

# Every boundary point shines

Suppose first that $|p_i|\geq r$ for some coordinate of $p\in\partial S$. In the plane $x_i=p_i$, the slice of the *ambient interior* of $S$ is empty or a single open box. For $r<|p_i|<2$ it is the open transverse post box; at $|p_i|=r$ it is the same box, since immediately outside the shell only the post occurs and its open footprint lies in shell material on the inside. At $|p_i|=2$ it is still the open post box, because just below the plate only the post occurs. For $2<|p_i|<2+\eta$ it is the open plate box; at or above the outer endpoint it is empty. Since $p$ does not lie in that open box, a ray parallel to an outward transverse coordinate misses it. If the slice is empty, take any transverse ray.

Now assume $\|p\|_\infty<r$. Choose $i$ with $|p_i|=\|p\|_\infty\geq1$. If $\|p\|_\infty>1$, all the transverse coordinates of $p$ have magnitude at most $a$: otherwise every aperture inequality would be locally strict, making $p$ interior. Among the $n\geq3$ coordinates choose two distinct indices $j,k$ whose values have a common weak sign, ordering the pair so that $j\ne i$. Choose $\sigma\in\{-1,1\}$ with $\sigma p_j\leq0$ and $\sigma p_k\leq0$. The ray we use is $$x(t)=p+t(\sigma e_j-p),\qquad t\geq0 .$$ When $\|p\|_\infty=1$, the segment $0<t<1$ is in the open inner cube. Otherwise, until $|x_i|$ reaches $1$, we have $0<t\leq t_0=1-1/|p_i|<\varepsilon$. The coordinates other than $i,j$ strictly shrink below magnitude $a$, and $\sigma x_j(t)=(1-t)\sigma p_j+t\in(-a,a)$ because $\sigma p_j\in[-a,0]$ and $t<\varepsilon<a$. Thus the first part is in the open aperture on axis $i$, followed by the open inner cube for $t_0<t<1$. This part avoids all attachments.

After reaching $\sigma e_j$, write $v=\sigma x_j\geq1$. For $\ell\ne j$ the transverse coordinates obey $$x_\ell=-\frac{(v-1)p_\ell}{1-\sigma p_j}.$$ For $1\leq v\leq r$ their magnitudes are at most $\varepsilon r<a$, so the ray crosses the chosen aperture. For all $v\geq1$, the coordinate $k$ satisfies $\sigma x_k\geq0$, so the ray misses this face’s post, where $\sigma x_k\leq-2a$. For $v\geq2$, the coordinate $i$ has magnitude at least $1/(1+r)>b$, so the ray misses the plate. Other face attachments have $|x_j|\leq b<1$ and cannot meet this part of the ray. Thus it avoids even the closed set $S$ after its initial endpoint. Together with connectedness of $C$, this establishes the shining boundary property.

# No escaping ray from the origin

An arbitrary ray from $0$ first meets the outer shell cube at some point on a face $\sigma x_i=r$. If a transverse coordinate there has magnitude greater than $a$, slightly before that point the ray is strictly within the shell and outside the apertures, meeting $\operatorname{int}S_0$. Otherwise at the later height $\sigma x_i=2+\eta/2$, every transverse magnitude is at most $(2+\eta/2)a/r<b$. This is an interior point of the corresponding plate. Thus every ray from $0$ meets $\operatorname{int}S$, proving the theorem.

# Seeing all $0$-extreme points

The star of $x$ in $S$ is the set of points $p$ for which $[p,x]\subset S$. The set $S$ is *starshaped* if some point sees every $x\in S$. A $0$-extreme point of $S$ is one that lies in the relative interior of no nontrivial segment in $S$. Rodríguez’s Corollary 3.5 characterizes planar starshapedness by shining boundary and a nonempty intersection of the stars of the $0$-extreme points. A later survey asks about extension of this characterization as well.

> Does the characterization by a shining boundary and a point that sees all $0$-extreme points characterize starshapedness in higher dimensions? (Paraphrase.) *Hansen, Herburt, Martini and Moszyńska, after Theorem 40, p. 1021 (2020)*

For every $n\geq3$, take $$Q=[-1,1]^n,\qquad
 U=\{x:x_1>1/2,\ |x_j|<1/4\ (j\geq2)\},\qquad S=Q\setminus U .$$ This is a cube with a rectangular notch open through a single face. It is a finite union of closed boxes, the closure of its interior. An interior point above the bottom $x_1=1/2$ must have a transverse coordinate of magnitude strictly larger than $1/4$. It can decrease $x_1$ into the open interior slab $x_1<1/2$ while keeping that coordinate fixed. This connects the interior. Equivalently, one can see regularity from the box union: $S$ is the union of $Q\cap\{x_1\leq1/2\}$ and the $2(n-1)$ boxes $Q\cap\{\pm x_j\geq1/4\}$ with $j\geq2$; each box has interior and overlaps the first in its interior. The finite-grid argument gives both accessibility equalities. Every exterior point has a ray outside $S$: use $+e_1$ inside the notch, and an outward coordinate ray outside $Q$. Thus $S$ shines by Rodríguez’s Proposition 2.3.

The only $0$-extreme points are the cube corners. They are extreme already in $Q$. Any noncorner inside $Q$ lies on a short segment in $S$: in the interior take any sufficiently short segment; on a notch wall take one in its supporting plane. The outer cube boundary away from the aperture has its usual face segments at noncorners. At an aperture rim point in the face $x_1=1$, keep one transverse coordinate at its aperture endpoint $\pm1/4$ and vary another. The latter coordinate exists because $n\geq3$, and the short segment stays in $S$. Every cube corner is visible from $0$: if its radial segment has reached $x_1>1/2$, every transverse magnitude equals $x_1>1/2$, so it misses the notch.

But $y_\pm=(1,\pm1/4,0,\ldots,0)$ cannot both be seen from any point. Seeing $y_+$ requires $p_2\geq1/4$; otherwise the segment toward $p$, just after $y_+$, enters $U$. Likewise seeing $y_-$ requires $p_2\leq-1/4$. The kernel is empty. The same example also refutes the higher-dimensional equality of the kernel and the intersection of the $0$-extreme stars from Rodríguez’s Theorem 3.4.

# Related Work

Rodríguez already proved that the half-line property implies a shining boundary in arbitrary dimension (Rodríguez 1997, Proposition 2.3). Her three-dimensional example on pp. 22–23 has both properties and addresses a different assertion about the strong inner stem. Hansen, Herburt, Martini and Moszyńska (Hansen et al. 2020, Theorems 39–40) record both higher-dimensional extensions as open. In higher dimensions the theorems of Stavrakas and Goodey concern $(n-2)$-extreme points (Stavrakas 1974; Goodey 1975), not the $0$-extreme points used in the planar question.

# AI Usage

OpenAI Dot developed the rectilinear shell and notched-cube constructions and proved their connectivity, accessibility, ray, and visibility properties. The proofs use exact inequalities and no computer-assisted case check.

# AI Reviewers

An independent OpenAI reviewer checked the original question, both accessibility equalities, the ambient-interior slices at the attachments, all aperture boundary cases, and the obstruction for every ray from the origin. The reviewer also checked the notched cube’s full set of $0$-extreme points, corner visibility, and disjoint stars of the two test points.





Goodey, Paul R. 1975. “A Note on Starshaped Sets.” *Pacific Journal of Mathematics* 61 (1): 151–52. <https://msp.org/pjm/1975/61-1/pjm-v61-n1-p16-p.pdf>.





Hansen, G., I. Herburt, H. Martini, and M. Moszyńska. 2020. “Starshaped Sets.” *Aequationes Mathematicae* 94: 1001–92. <https://doi.org/10.1007/s00010-020-00720-7>.





Rodríguez, Mabel A. 1997. “Properties of External Visibility.” *Revista de La Unión Matemática Argentina* 40 (3–4): 15–23. <https://inmabb.criba.edu.ar/revuma/pdf/v40n3y4/v40n3y4a02.pdf>.





Stavrakas, N. 1974. “A Note on Starshaped Sets, $(k)$-Extreme Points and the Half Ray Property.” *Pacific Journal of Mathematics* 53 (2): 627–28. <https://doi.org/10.2140/pjm.1974.53.627>.




