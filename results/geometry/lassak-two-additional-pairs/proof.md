# The two questions

Every affine-regular hexagon $H$ is formed by alternate vertices of an affine-regular dodecagon. The latter has three *additional* antipodal vertex pairs. Lassak (Lassak 2003, 49) asked whether a centrally symmetric convex body $K$ admits an inscribed $H$ such that *“two additional pairs of vertices of $T_H$ belong to $M$”*, in his notation $M=K$. He also asked whether two additional pairs can lie outside the interior. His Theorem 1 gives one inside pair at a minimum-area hexagon and one outside pair at a maximum-area hexagon. His square example shows that *every* corresponding extremizer need not have two such pairs. The adjacent question of inscribing particular octagons (Kravatskiy 2026) is distinct.



**Theorem 1**. *There is a single inscribed affine-regular hexagon whose three additional pairs can be labeled $A,B,C$ with $A\subseteq K,\ B\subseteq\partial K,\ C\cap\operatorname{int}K=\varnothing$.*





*Proof.* First suppose $K=-K$ has smooth boundary of positive curvature. Use the gauge of $K$ as norm. Every boundary point $x$ has a unique counterclockwise inscribed hexagon $$x,\ z=x+y,\ y,\ -x,\ -z,\ -y.$$ Indeed, as $y$ runs from $x$ to $-x$ along the positive boundary arc, $\|x+y\|$ goes from two to zero. At each crossing of one, the radial angles of $x,z,y$, and hence their positive tangent angles, are in that order within a half turn by central symmetry and positive curvature. The outward normal at $z$ thus pairs negatively with the positive tangent at $y$. Each crossing is simple and downward, so there is exactly one, varying continuously with $x$.

#### A cyclic alternative.

Take either closed condition on the additional pairs: belonging to $K$, or avoiding its interior. If every hexagon in this family has at least one qualifying pair and none has two, the unique qualifying label is constant along any continuous path of labeled hexagons: its three possible labels define disjoint closed sets covering the path. But moving $x$ to its successor $z$ gives the same hexagon with its three labels cycled. Thus either a hexagon has two qualifying pairs or one has all three strictly on the opposite side.

#### The companion hexagon.

In the latter case apply an affine change so $H$ is regular. Write $s=\sqrt3/2$; three vertices are $V=(0,1)$ and $(\pm s,1/2)$. The additional vertices are represented by $U_0=(1,0)$, $U_\pm=(\pm1/2,s)$. Before choosing coordinates, designate as $U_0$ the additional vertex whose boundary factor $\lambda_i$, defined by $\lambda_i U_i\in\partial K$, is largest when all three are outside, or smallest when all three are inside. Put $\lambda=\lambda_0,\ y_0=\lambda s,\ D_\pm=(\pm\lambda/2,y_0)$. Always $y_0<1$: this is immediate when $\lambda<1$; when $\lambda>1$, both $D_\pm$ are in $K$, and strict convexity and the boundary point $V$ rule out $y_0\ge1$.

At height $1/2$ the horizontal chord has endpoints $(\pm s,1/2)$ and width $2s$. The chord width is an even concave function of height, strictly decreasing above zero by strict convexity. Its value at zero is $2\lambda$, so there is a positive-height chord of width $\lambda$. Write its endpoints as $L=(h-\lambda/2,k)$, $R=(h+\lambda/2,k)$, reflecting horizontally if needed to ensure $h\ge0$. Then $(\lambda,0),R,L$ and their negatives form an inscribed affine-regular hexagon. Its three additional pairs are represented by $$P=(h/s,k/s),\qquad Q_\pm=(h/(2s)\pm s\lambda,k/(2s)).$$ Indeed the linear map sending $(1,0)$ to $(\lambda,0)$ and $(0,s)$ to $(h,k)$ takes the regular dodecagon to the new one.

#### Three outside give two inside.

Here $\lambda<1$ and neither $D_+$ nor $D_-$ is interior. Since $(0,y_0)$ is interior, the width at height $y_0$ is at most $\lambda$, giving $k\le y_0<s$. The right endpoint there has abscissa at most $\lambda/2$. Intersecting $RV$ with this horizontal line gives $$h\le\frac{\lambda}{2}\frac{y_0-k}{1-y_0}
 \le\frac{\lambda}{2}\frac{s-k}{1-s}.$$ At height $k/s$ the same segment has abscissa $(h+\lambda/2)(1-k/s)/(1-k)$, which by this inequality is at least $h/s$. Together with $0V$ it brackets $P$, so $P\in K$. At height $k/(2s)\le1/2$ the chord is at least $2s$ long. The points $Q_\pm$ are separated by $2s\lambda<2s$, and their midpoint $P/2$ lies in $K$. They cannot both lie outside such a chord. This gives two inside pairs.

#### Three inside give two outside.

Here $\lambda>1$, both $D_\pm$ belong to $K$, and $k\ge y_0>s$. If $k=y_0$ the chord is exactly $D_-D_+$, so $h=0$ and $P=(0,\lambda)\notin K$. If $k>y_0$, suppose $P$ is interior. The point on $D_-P$ at height $k$ is then strictly right of $L$. Comparing abscissae yields $$h < (h/s+\lambda/2)\frac{k-y_0}{k/s-y_0},
 \qquad\text{or equivalently}\qquad h<\frac{k-y_0}{2(1-s)}.$$ Draw the line $u=(v-\lambda)/(2(1-s))$ in horizontal and vertical coordinates $(u,v)$. The point $D_-$ lies on it and the last bound puts $P$ to its left. Since $y_0<1<k/s$, the segment $D_-P$ crosses height one to the left of $(1-\lambda)/(2(1-s))<0$, whereas $D_+P$ crosses it at positive abscissa. This puts $V$ strictly inside a chord, a contradiction. Thus $P$ avoids the interior. At height $k/(2s)\ge1/2$ the width, if nonempty, is at most $2s$, whereas $Q_\pm$ are separated by $2s\lambda>2s$. At least one of them also avoids the interior.

#### One hexagon and nonsmooth bodies.

On the connected family of inscribed hexagons, the median of the three additional vertex norms is continuous. The two existence results give values at most one and at least one, respectively. A median of exactly one places the three pairs as stated. For general $K$, approximate by smooth centrally symmetric bodies of positive curvature, using support-function convolution and a small added disk. Pass to a convergent subsequence of successful hexagons with fixed qualifying labels. Their norms converge uniformly on compact sets; the inequalities and equality persist. The limiting boundary points $x,y,x+y$ cannot be collinear, since $y=\pm x$ would give $\|x+y\|\in\{0,2\}$. The limit is a genuine hexagon. ◻



# A consequence for three translates



**Corollary 2**. *Every centrally symmetric planar convex body contains three points at pairwise gauge distance $d=(5-\sqrt3)/2$. It contains three translates of its homothetic copy of ratio $(21-2\sqrt3)/39$ with disjoint interiors.*





*Proof.* Reorient the model hexagon so its vertex directions are $0^\circ,60^\circ,120^\circ$ and their opposites, and so the possibly missing additional pair is vertical. The other ten vertices of the regular dodecagon belong to $K$, hence so does their convex hull. This polygon contains $(0,s)$ and $(\pm(s+1/2-t),-t)$ for $1/2\le t\le s$; the latter lie on edges of slope $\pm1$. Take $t=3/(2(1+\sqrt3))$. The triangle is Euclidean equilateral because $s+t=2s(s+1/2-t)$. Its side directions are vertex directions of the inscribed hexagon, so its Euclidean side length $1+t/s=d$ is also its gauge side length. For centers $p_i$ so obtained and $r=d/(2+d)$, the translates $(1-r)p_i+rK$ lie in $K$ by convexity and have center separation $(1-r)d=2r$. ◻



This improves the explicit $1+1/\sqrt3$ and $(4+\sqrt3)/13$ estimates in Lassak’s Corollaries 1–2. The sharp three-copy question of Doyle, Lagarias and Randall (Doyle, Lagarias, and Randall 1992) is not settled by this argument.

# AI Usage

OpenAI Dot developed the cyclic-label reduction, horizontal-chord construction, two interpolation estimates, and ten-vertex packing consequence, and drafted the note.

# AI Reviewers

A separate OpenAI Dot run checked both two-pair existence arguments, the median and its limiting case, and the original question. No human or Lean verification is claimed.





Doyle, Peter G., Jeffrey C. Lagarias, and Dana Randall. 1992. “Self-Packing of Centrally Symmetric Convex Bodies in the Plane.” *Discrete and Computational Geometry* 8: 171–89. <https://doi.org/10.1007/BF02293042>.





Kravatskiy, Alexey. 2026. “Which Centrally Symmetric Polygons Are Universally Inscribable?” SLOP. <https://mathnotslop.github.io/notes/lassak-universal-cyclic-octagons/>.





Lassak, Marek. 2003. “Affine-Regular Hexagons of Extreme Areas Inscribed in a Centrally Symmetric Convex Body.” *Advances in Geometry* 3: 45–51. <https://doi.org/10.1515/advg.2003.004>.




