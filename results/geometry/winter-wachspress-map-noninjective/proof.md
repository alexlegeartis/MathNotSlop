# Noninjective Wachspress maps between convex octahedra (2023)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 30 December 2026; revised 31 December 2026.

We disprove the injectivity conjecture for Wachspress maps recorded by Martin Winter in 2023. Two rational convex octahedra with corresponding face lattices have a Wachspress map with three distinct interior preimages of one interior point. An exact computation of polar cone volumes detects a reversal along an axis. A factorization of Wachspress coordinates on interval products extends the counterexample to every dimension at least three.

For a full-dimensional convex polytope $P\subset\mathbb R^n$ with vertices $p_i$ and $x\in\operatorname{int}P$, write

$$
K_x=(P-x)^\circ=\{u:\langle p_i-x,u\rangle\le1\text{ for every }i\}.
$$

Let $F_i(x)$ be the facet of $K_x$ defined by equality in the inequality for $p_i$, and $C_i(x)=\operatorname{conv}(0,F_i(x))$. The Wachspress coordinate $\alpha_i(x)$ is the fraction

$$
\alpha_i(x)=\frac{\operatorname{vol}_n C_i(x)}{\operatorname{vol}_n K_x}.
$$

This is the polar construction of Ju, Schaefer, Warren and Desbrun [(2005, Sections 3.1–3.2)](https://doi.org/10.2312/sgp/sgp05/181-186), also given by Winter [(2024, Section 3.3, equations (3.3)–(3.4))](https://doi.org/10.1093/imrn/rnad298). It applies whether or not a vertex of $P$ is simple. Indeed an exposing direction for $p_i$ has a strictly positive maximum after translating by the interior point $x$; scaling to make this maximum one gives a relatively open piece of $F_i(x)$. The cones cover $K_x$ by the radial segments to its boundary; two different cones meet only where two vertex functionals coincide, a set of zero $n$-volume. In particular the denominator is the sum of the cone volumes and is positive.

For combinatorially equivalent polytopes $P,Q$, label their vertices by a fixed correspondence of face lattices, writing $q_i$ for the vertex of $Q$ corresponding to $p_i$. The Wachspress map is $\phi(x)=\sum_i\alpha_i(x)q_i$ [(2024, Definition 4.2)](https://doi.org/10.1093/imrn/rnad298). Winter [(2024, Lemma 4.9)](https://doi.org/10.1093/imrn/rnad298) proves surjectivity (in dimension one the map is affine), and Floater and Kosinka [(2010, Theorem 3)](https://doi.org/10.1007/s10444-008-9098-z) establish injectivity in dimension two. The remaining question is stated as follows:

> **Conjecture 5.11.** The Wachspress map $\phi:P\to Q$ is injective.
>
> Winter, [Section 5.7, p. 25](https://arxiv.org/pdf/2302.14194v1#page=25) (2023).

Winter’s May 2023 talk [(2023, slide 26)](https://warwick.ac.uk/fac/sci/maths/people/staff/winter/slides_tub_2023.pdf#page=56) attributes the conjecture to Floater; it is retained in Winter’s 2024 journal article and his March 2024 talk [(2024, slide 20)](https://warwick.ac.uk/fac/sci/maths/people/staff/winter/cocow2024_slides.pdf#page=36). We exhibit a failure on the interior, not just on the boundary.

**Theorem 1.** There exist combinatorially equivalent rational convex octahedra $P,Q\subset\mathbb R^3$ whose Wachspress map has three distinct interior preimages of one interior point of $Q$. For every $n\ge3$ there are combinatorially equivalent rational full-dimensional convex $n$-polytopes with the same failure.

The idea is to select source vertices with a half-turn symmetry so that one line in the interior is mapped into a line of $Q$. The polar coordinates along this line can be computed exactly, and the reversal in their weighted average forces three preimages. We then preserve the example by adjoining interval factors.

*Proof.* *The two octahedra.* Set $\eta=1/100$ and $H=1+\eta$. Let $P$ be the convex hull of

$$
\begin{array}{ll}
a=(1,1,1),& b=(1,-1,-1),\\
c=(-1,1,-1),&d=(-1,-1,1),\\
e=(0,H,0),&f=(0,-H,0),
\end{array}
$$

and $Q$ the convex hull of the correspondingly labelled points

$$
\begin{array}{ll}
a'=(1,0,0),&b'=(0,1,0),\\
c'=(-1,0,0),&d'=(0,-1,1/4),\\
e'=(0,0,1),&f'=(0,0,-1).
\end{array}
$$

Both hulls contain a neighborhood of the origin. For $P$ the tetrahedron $abcd$ contains it in its interior, with barycentric coordinates $(1/4,1/4,1/4,1/4)$ there. For $Q$, a point $(x,y,z)$ with $|x|,|y|,|z|<1/8$ is represented by the following nonnegative coefficients at the six indicated vertices:

$$
\begin{array}{ll}
 a':1/8+x/2,&c':1/8-x/2,\\
 b':1/8+y/2,&d':1/8-y/2,\\
 e':1/4+s/2,&f':1/4-s/2,
\end{array}
\qquad s=z-(1/8-y/2)/4.
$$

The coefficients sum to one and recover $(x,y,z)$, including the $1/4$ contribution in the third coordinate of $d'$. Thus both polytopes are full-dimensional, and the points $x_y=(0,y,0)$ for $|y|<H$ and $(0,0,h)$ for $|h|<1$ are interior to $P$ and $Q$, respectively, by the open segments joining the origin to their apices.

We next verify their full face correspondence. The nonempty proper faces are exactly those with a nonempty set of labels containing at most one label from each of $(a,c),(b,d),(e,f)$. To see this, normalize a supporting direction $u=(X,Y,Z)$ to have maximum one; this is possible since the origin is interior. Put $U=X+Z$ and $V=X-Z$. For $P$ the inequalities on the six vertices are

$$
|U|\le1-Y,\qquad |V|\le1+Y,\qquad |Y|\le1/H.
$$

Since $|Y|<1$, the two bounds in each of the first two pairs cannot both be tight, and the last pair also cannot both be tight. Conversely, for a prescribed nonempty allowed set of labels, choose $A,B,C\in\{-1,0,1\}$ for the three pairs, with $+1$ selecting the first label, $-1$ the second, and $0$ neither. The direction with

$$
Y=C/H,\qquad U=A(1-Y),\qquad V=B(1+Y)
$$

has exactly the selected equalities and hence exposes that face. For $Q$ the inequalities are $|X|\le1$, $|Z|\le1$, $Z/4-1\le Y\le1$. The last interval has strictly positive length. Choose $X=A$, $Z=C$, and

$$
Y=\begin{cases}1& B=1,\\ Z/4-1& B=-1,\\ Z/8& B=0.\end{cases}
$$

Again the equalities are exactly the selected labels. This also establishes that every singleton is an actual vertex of each polytope. A supported face of a finite convex hull is the hull of its maximizing vertices, because a convex combination attains the maximum precisely when every vertex of positive coefficient attains it. Thus the labels identify all faces, including the empty and full faces. The eight maximal proper faces consist of one vertex from each pair, so these are octahedra.

*The polar cones on the axis.* At $x_y$, for $-1\le y\le1$, use coordinates $(U,V,Y)$ in the polar. The inverse coordinate change has absolute determinant $1/2$. Substituting each of the six translated vertices gives exactly

$$
|U|\le A(Y):=1-(1-y)Y,\quad
 |V|\le B(Y):=1+(1+y)Y,\quad -M\le Y\le L,
$$

where $L=(H-y)^{-1}$ and $M=(H+y)^{-1}$ depend on $y$. The endpoint widths are

$$
\begin{array}{c|cc}
 &A&B\\\hline
 Y=L&\eta L&(2+\eta)L\\
 Y=-M&(2+\eta)M&\eta M.
\end{array}
$$

In particular the widths are positive on the whole interval. We compute $w_i=3\operatorname{vol}_3 C_i(x_y)$ from the actual cones, so that $\alpha_i=w_i/W$ for $W=\sum_iw_i$.

For $a$ or $c$, the facet has $U=\pm A(Y)$, with the other coordinates ranging over the trapezoid $-M\le Y\le L$, $|V|\le B(Y)$. Its cone is the image of the pyramid of height one over this trapezoid: writing $(Y',V',r)=(rY,rV,r)$, $0\le r\le1$, the image is

$$
Y=Y',\qquad V=V',\qquad U=\pm(r-(1-y)Y').
$$

This linear change has absolute determinant one in $(U,V,Y)$ and therefore $1/2$ in the original coordinates. The pyramid volume is one third its height times its base area, as follows by integrating the squared slice scale $r^2$. Multiplying its area $2\int_{-M}^L B(Y)\,dY$ by these factors gives $w_a=w_c=\int_{-M}^L B(Y)\,dY$. For $b,d$ the roles of the signed $U,V$ coordinates are interchanged and the corresponding base is $|U|\le A(Y)$, giving $w_b=w_d=\int_{-M}^L A(Y)\,dY$. For $e$ and $f$ the facet is an endpoint rectangle, at height $L$ or $-M$. Its base area in $(U,V)$ is $4AB$ and the same determinant and pyramid factors apply. We obtain the exact formulas

$$
\begin{aligned}
 w_a=w_c&=\frac{L+M}{2}\bigl((2+\eta)L+\eta M\bigr),\\
 w_b=w_d&=\frac{L+M}{2}\bigl(\eta L+(2+\eta)M\bigr),\\
 w_e&=2\eta(2+\eta)L^3,\qquad w_f=2\eta(2+\eta)M^3.
\end{aligned}
$$

They are all positive, so $W>0$. The equal opposite weights at $a,c$ and at $b,d$ cancel the first two target coordinates. Thus the actual Wachspress map satisfies

$$
\phi(x_y)=(0,0,z(y)),\qquad
 z(y)=\frac{w_b/4+w_e-w_f}{2w_a+2w_b+w_e+w_f}.
$$

The displayed rational expression is continuous on $[-1,1]$.

*Three distinct preimages.* For clarity, the exact cone volumes (not the weights $w_i$) at $y=-1/2$ are

$$
\begin{array}{c|c}
 \text{vertices}&\text{volume for each}\\\hline
 a,c&105060200/177916203\\
 b,d&11372600/6589489\\
 e&13400/3442951\\
 f&13400/132651
 \end{array}
$$

At $y=1/2$ the values swap $a$ with $b$, $c$ with $d$, and $e$ with $f$, as can also be seen from $L(-y)=M(y)$. The following four exact values result by substitution into the formula for $z$:

$$
\begin{array}{c|rcl}
 y&&z(y)&\\\hline
 -1&&-30442099/48967224&<1/16\\
 -1/2&&3053957267/43274784008&>1/16\\
 1/2&&2235608067/43274784008&<1/16\\
 1&&32502701/48967224&>1/16.
\end{array}
$$

All comparisons are strict by integer cross multiplication. The intermediate value theorem gives one point at level $1/16$ in each of $(-1,-1/2)$, $(-1/2,1/2)$, $(1/2,1)$. Since $1<H$, these three preimages belong to the interior of $P$. Their common image $(0,0,1/16)$ belongs to the interior of $Q$. This proves the three-dimensional claim without using a boundary extension of the coordinates.

*Interval products.* Let $P_0,Q_0$ be corresponding full-dimensional $p$-polytopes, $p\ge1$, with matching vertices $u_i,v_i$ and $I=[-1,1]$. For every $x\in\operatorname{int} P_0$ and $-1<t<1$, we prove the identity

$$
\phi_{P_0\times I,Q_0\times I}(x,t)=(\phi_{P_0,Q_0}(x),t).
\tag{1}
$$

Write $a_i(u)=\langle u_i-x,u\rangle$, $m(u)=\max_i a_i(u)$, and $C_i$ for the actual cone of the polar of $P_0-x$. As $x$ is interior, $m(u)\ge0$, with equality only at $u=0$. Radial scaling gives the equivalent cone description $C_i=\{u:a_i(u)=m(u)\le1\}$. Similarly the translated product polar consists of $(u,s)$ with

$$
m(u)+\max_{j=\pm1}(j-t)s\le1.
$$

The cone corresponding to $(i,j)$ is the subset where $a_i$ achieves the first maximum and $(j-t)s$ achieves the second. In particular $(j-t)s\ge0$. Put $r=1-(j-t)s$, which belongs to $[0,1]$. If $r>0$, the cone condition is precisely $u/r\in C_i$. For $r=0$, $m(u)=0$ forces $u=0$, and conversely this apex is in the cone. Thus this cone is exactly the pyramid over $C_i\times\{0\}$ of height $|b_j|$, with apex $(0,b_j)$ and $b_j=1/(j-t)$. Integrating the cross-sectional volume $r^p\operatorname{vol}_p C_i$ gives its $(p+1)$-volume

$$
\frac{|b_j|}{p+1}\operatorname{vol}_p C_i.
$$

Normalizing the volumes therefore gives $\alpha_{(i,j)}(x,t)=\alpha_i^{P_0}(x)\beta_j(t)$, where

$$
\beta_j(t)=\frac{|b_j|}{|b_-|+|b_+|},\qquad
 \beta_\pm(t)=\frac{1\pm t}{2}.
$$

These identities imply (1) on summing the weighted corresponding target vertices $(v_i,j)$. This identifies the genuine Wachspress coordinates, rather than only constructing some generalized barycentric coordinates on a product.

Taking Cartesian products preserves the face correspondence, since maximizing a linear functional on a product amounts to maximizing its two factor functionals separately. It also preserves rationality of the vertex lists and full dimension. Iterating (1) with each added coordinate zero preserves the three distinct interior preimages and their common interior image. This proves Theorem 1 in every dimension $n\ge3$. $\square$

## Related Work

Generalized rational coordinates on polytopes were developed by Warren [(1996)](https://doi.org/10.1007/BF02127699) and by Ju et al. [(2005)](https://doi.org/10.2312/sgp/sgp05/181-186) and Warren et al. [(2007)](https://doi.org/10.1007/s10444-005-9008-6). Floater and Kosinka [(2010)](https://doi.org/10.1007/s10444-008-9098-z) distinguish the positive planar Wachspress theorem from failures for planar mean-value mappings. Kosinka and Bartoň [(2010, Theorem 5.2)](https://doi.org/10.3722/cadaps.2010.309-318) give sufficient injectivity conditions for cube-like cages; their setting allows nonplanar target faces, and their examples of potential self-intersection do not establish failure between convex polytopes with corresponding face lattices. The composite mean-value maps of Schneider, Hormann and Floater [(2013)](https://doi.org/10.1111/cgf.12180) use a different coordinate system and deformation procedure.

Kohn and Ranestad [(2020, Theorem 1.12)](https://doi.org/10.1007/s10208-019-09441-z) study the projective coordinate-valued Wachspress map, with inverse projection for the *same* polytope under its stated arrangement conditions. Linear precision recovers a point from its coordinates on the original polytope; our map instead takes the weighted sum of a second polytope’s vertices. Baumbach and Winter [(2026, Examples 2.3–2.4)](https://arxiv.org/abs/2611.02110v1) discuss the polar formula and the product construction for general barycentric coordinates. Equation (1) checks that the actual Wachspress system has this factorization for interval products. Brüser’s 2026 counterexample [(2026)](https://arxiv.org/abs/2603.18643v1) concerns a different conjecture, vanishing of the adjoint of a polycon, not injectivity of maps between convex polytopes. We address only Conjecture 5.11, not Winter’s metric reconstruction questions or additional geometric restrictions on pairs of polytopes.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/8467052adffcbe2c965da61d0b9b8fdb21260459/results/geometry/winter-wachspress-map-noninjective/lean) verifies the labelled face correspondence and actual vertices, interior points, polar cones and their exact volumes, three preimages, the all-interior interval-product formula and the rational examples in every dimension at least three. It uses actual finite-dimensional Haar volume, including direct proofs of the relevant pyramid, strip and linear-image formulas. The twenty modules are independently replayed and the main theorems have no added mathematical hypotheses. The geometric polar-volume definition is the equivalent formula given by the source itself; the differentiating-of-thresholds description is not separately redefined in Lean. An earlier [Lean proof of Winter’s Theorem 2.1](https://github.com/lefttosolve2/open-math-agents/pull/148546) concerns congruence of simplices under metric comparisons, not this conjecture.

## AI Usage

OpenAI Dot developed the octahedral counterexample, the exact polar-volume argument, the product extension and the formalization.

## AI Reviewers

Separate AI reviewers checked the source question, the full proof including exact cone volumes and the statement correspondence. An independent Lean replay checked all twenty modules.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/geometry/winter-wachspress-map-noninjective/note.pdf) gave the same polytopes and product extension. This revision uses explicit exposing directions, computes actual pyramid volumes and applies the intermediate value theorem entirely inside the polytopes, matching the formalized argument. It also clarifies historical attribution and records formal verification. The main conclusions are unchanged.

## References

1. Tom Baumbach and Martin Winter. Rational barycentric coordinates and low degree adjoints, 2026. [arXiv:2611.02110v1](https://arxiv.org/abs/2611.02110v1).
2. Clemens Brüser. The Geometry of Polycons and a Counterexample to Wachspress’ Conjecture, 2026. [arXiv:2603.18643v1](https://arxiv.org/abs/2603.18643v1).
3. Michael S. Floater and Jiří Kosinka. On the injectivity of Wachspress and mean value mappings between convex polygons. *Advances in Computational Mathematics*, 32:163–174, 2010. [DOI](https://doi.org/10.1007/s10444-008-9098-z).
4. Tao Ju, Scott Schaefer, Joe Warren, and Mathieu Desbrun. A Geometric Construction of Coordinates for Convex Polyhedra using Polar Duals. In Mathieu Desbrun and Helmut Pottmann, editors, *Eurographics Symposium on Geometry Processing*, pp. 181–186, 2005. [DOI](https://doi.org/10.2312/sgp/sgp05/181-186).
5. Kathlén Kohn and Kristian Ranestad. Projective Geometry of Wachspress Coordinates. *Foundations of Computational Mathematics*, 20:1135–1173, 2020. [DOI](https://doi.org/10.1007/s10208-019-09441-z), [arXiv:1904.02123v3](https://arxiv.org/abs/1904.02123v3).
6. Jiří Kosinka and Michael Bartoň. Injective Shape Deformations Using Cube-Like Cages. *Computer-Aided Design and Applications*, 7(3):309–318, 2010. [DOI](https://doi.org/10.3722/cadaps.2010.309-318).
7. Teseo Schneider, Kai Hormann, and Michael S. Floater. Bijective Composite Mean Value Mappings. *Computer Graphics Forum*, 32(5):137–146, 2013. [DOI](https://doi.org/10.1111/cgf.12180).
8. Joe Warren. Barycentric coordinates for convex polytopes. *Advances in Computational Mathematics*, 6:97–108, 1996. [DOI](https://doi.org/10.1007/BF02127699).
9. Joe Warren, Scott Schaefer, Anil N. Hirani, and Mathieu Desbrun. Barycentric coordinates for convex sets. *Advances in Computational Mathematics*, 27:319–338, 2007. [DOI](https://doi.org/10.1007/s10444-005-9008-6).
10. Martin Winter. [Rigidity, Tensegrity and Reconstruction of Polytopes under Metric Constraints](https://warwick.ac.uk/fac/sci/maths/people/staff/winter/slides_tub_2023.pdf). Talk slides, 2023.
11. Martin Winter. Rigidity, Tensegrity, and Reconstruction of Polytopes Under Metric Constraints. *International Mathematics Research Notices*, 2024(9):7721–7747, 2024. [DOI](https://doi.org/10.1093/imrn/rnad298), [arXiv:2302.14194v1](https://arxiv.org/abs/2302.14194v1).
12. Martin Winter. [Wachspress Coordinates: A bridge between algebra, geometry and combinatorics](https://warwick.ac.uk/fac/sci/maths/people/staff/winter/cocow2024_slides.pdf). Talk slides, 2024.
