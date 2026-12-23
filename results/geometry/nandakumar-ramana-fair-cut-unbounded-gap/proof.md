#### The question.

A partition is *fair* if the pieces have equal areas and equal perimeters. In Note 4 of their 2007 problem statement, Nandakumar and Ramana Rao suggest that a fair partition minimizing total cut length need not be a convex fair partition (Nandakumar and Ramana Rao 2007). We answer this comparison of optimal values; no polygonal minimizer in the unrestricted class is assumed to exist. The main question of existence of a convex fair partition into every number of pieces was answered by Avvakumov and Karasev (Avvakumov and Karasev 2018); their result does not compare cut lengths.



**Theorem 1**. *For $0<h\le1/8$, let $\varepsilon=h^3$ and $$P_h=\{(x,y):0\le x\le1,\quad0\le y\le h+\varepsilon x\}.$$ Write $C_h$ and $U_h$ for the infimal cut lengths among fair partitions of $P_h$ into two polygonal disks, with and without the requirement that both disks be convex, respectively. Then $$\frac{1-\varepsilon/2}{\sqrt{1+\varepsilon^2}}\le C_h
 \le \operatorname{diam}(P_h),\qquad
 h\le U_h\le h+\tfrac12h^2+h^3.$$ Thus $C_h\to1$, $U_h\sim h$, and $C_h/U_h\sim1/h$.*



#### Convex fair cuts.

Two full-dimensional convex pieces of a convex polygon with disjoint interiors are separated by a line and therefore are its intersections with the two closed half-planes. Their interface is one chord. More generally, for a single crosscut of a polygonal disk, the length of the crosscut contributes equally to both perimeters. The perimeters are equal if and only if the two outer boundary arcs have the same length.

Put $s=\sqrt{1+\varepsilon^2}$. The half-perimeter of $P_h$ is $$L=\tfrac12(1+s+2h+\varepsilon)\ge1+h+\varepsilon/2.$$ Consider a chord from the bottom point $(b,0)$ to the top point $(a,h+\varepsilon a)$. Its left boundary arc has length $h+b+sa$, so equal perimeters require $b+sa=(1+s+\varepsilon)/2$. The shoelace formula gives the area to its left as $$F=\tfrac h2(a+b)+\tfrac{\varepsilon}{2}ab.$$ Since $S=a+b\le(1+s+\varepsilon)/2\le1+\varepsilon<9/8$ and $ab\le S^2/4$, we have $$F-\tfrac h2\le\tfrac{h\varepsilon}{2}+
     \tfrac{\varepsilon S^2}{8}
 \le\frac{113}{512}\varepsilon<\tfrac{\varepsilon}{4}.$$ Half the area is $h/2+\varepsilon/4$, so such a chord is never fair.

A nontrivial fair convex chord must therefore have an endpoint on a vertical side. An endpoint on the opposite vertical side gives length at least one; two endpoints on the same side cannot divide the interior. For a left endpoint and an endpoint on the top or bottom with coordinate $x$, the boundary arc via the relevant left corner has length at most $h+sx$ and must have length $L$. Hence $x\ge(1+\varepsilon/2)/s$. For a right endpoint the analogous inequalities are $L\le h+\varepsilon+s(1-x)$ and $1-x\ge(1-\varepsilon/2)/s$. The horizontal separation gives the desired bound on $C_h$. A convex fair chord exists because the oriented area cut off by a moving boundary-antipodal chord is continuous and becomes its complement at half a turn. Its length is at most the diameter.

#### One bend.

Take $a=1/2$ and $b=1/2+\varepsilon/2$; these points are antipodal in boundary arclength. Set $H=h+\varepsilon/2$, the height of the upper endpoint. The missing area on the left is $$d=\tfrac h2+\tfrac{\varepsilon}{4}-F
   =\varepsilon\left(\tfrac18-\tfrac h4\right)
      -\tfrac{\varepsilon^2}{8},
 \qquad 0<d\le\tfrac{\varepsilon}{8}.$$ Move the chord midpoint horizontally to the right by $\delta=2d/H$ and join the new point to the two endpoints. The new point is in the interior: its height is $H/2<h$, and its horizontal coordinate is $1/2+\varepsilon/4+\delta<1$ since $\delta\le\varepsilon/(4h)$. The resulting simple two-segment cut transfers exactly $\delta H/2=d$ from right to left. It leaves the outer boundary arcs unchanged, so both new polygonal disks have equal area and equal perimeter. Bounding the segment lengths by the sums of horizontal and vertical increments gives $$\text{cut length}\le H+\varepsilon/2+2\delta
 \le h+\varepsilon+\frac{\varepsilon}{2h}
 =h+\tfrac12h^2+h^3 .$$

#### The unrestricted lower bound.

Let $\ell$ be the length of the internal interface of any polygonal two-partition of equal area. If $\ell<h$, its projection onto the vertical axis misses some height in $(0,h)$. The whole open horizontal row at that height belongs to one piece. The other piece has area $(h+\varepsilon/2)/2$ and all its vertical fibers have length at most $h+\varepsilon$. Thus a set of horizontal coordinates of measure at least $$\frac{h+\varepsilon/2}{2(h+\varepsilon)}\ge\frac49$$ has a fiber of positive length in the other piece. Apart from a null set of coordinates through polygon vertices or vertical edges, every such line meets that piece in its interior and must cross the internal interface on the way from the monochromatic row. Hence the horizontal projection of the interface has measure at least $4/9$. Its measure is at most $\ell$, a contradiction. This proves $U_h\ge h$.

# AI Usage

OpenAI Dot found the tilted-trapezoid family and the exact area-correcting bent cut, derived the convex and unrestricted bounds, checked the original question and nearby literature, and drafted the note. No computation or formal verification is used.

# AI Reviewers

An independent OpenAI reviewer checked the source scope, boundary-arclength condition, shoelace formula, lower bound on convex cuts, two-segment area correction, and unrestricted lower bound by both coordinate projections.





Avvakumov, Sergey, and Roman Karasev. 2018. “Convex Fair Partitions into an Arbitrary Number of Pieces.” <https://arxiv.org/abs/1804.03057>.





Nandakumar, R., and N. Ramana Rao. 2007. “Convex Fair Partitions of Convex Polygons.” Open Problem Garden, Note 4. <https://www.openproblemgarden.org/op/textbf_convex_fair_partitions_of_convex_polygons>.




