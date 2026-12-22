# The question

Melzak noted the following property of a circle $C$:

> If a rectangle has two opposite vertices inside $C$, then the other two vertices cannot both lie outside $C$. *Melzak, Problem 4, p. 566 (1965) (Melzak 1965)*

He asked to show that this characterizes the circle among planar Jordan curves. Here inside and outside are the two open complementary regions; boundary points are not counted as either.



**Theorem 1**. *Let $U\subset\mathbb R^d$, $d\ge2$, be nonempty, bounded and open. There is no nondegenerate rectangle with one opposite pair in $U$ and the other in $\mathbb R^d\setminus\overline U$ if and only if $\overline U$ is a closed Euclidean ball.*



For the bounded domain of a Jordan curve, its closure determines the curve, since the two complementary domains share it as boundary. In general the characterization concerns the closure; it does not exclude punctures invisible to the exterior condition.

# The hull has constant width and no holes

Assume the rectangle condition and let $K=\operatorname{conv}\overline U$. For a unit direction $u$, write $x_T=x-(x\cdot u)u$. Suppose the two support points $p_+,p_-$ of $K$ in directions $u,-u$ are unique. They belong to $\overline U$, because the support values on $K$ are attained on $\overline U$. If $(p_+)_T\ne(p_-)_T$, take $a,b\in U$ close to $p_+,p_-$ and use as the other two corners $$a_T+(b\cdot u)u,\qquad b_T+(a\cdot u)u .$$ Their limiting positions are in the two support hyperplanes but are not the support points, so they are outside the closed $K$. Both coordinate differences of $a,b$ are nonzero for close enough choices, and the four points form a forbidden rectangle. Consequently $p_+-p_-$ is parallel to $u$.

The support function $h=h_K$ is Lipschitz. It is differentiable at almost all $x$ and $-x$, and at such $x\ne0$ the two support points are the corresponding gradients of $h$. Put $s(x)=h(x)+h(-x)$. By the parallelism just proved, $$\nabla s(x)=p_+-p_-=\frac{s(x)}{\|x\|^2}x .$$ Thus the locally Lipschitz function $s(x)/\|x\|$ has zero gradient almost everywhere on each connected annulus and is constant there (for example, smooth locally by convolution). Hence $K$ has constant width. Its difference body $K+(-K)$ is a ball, so its exposed faces are singletons; each is the sum of the two corresponding exposed faces of $K$ and $-K$. Therefore all support points of $K$ are unique, $K$ is strictly convex, and $\partial K\subset\overline U$.

Suppose now that $p\in\operatorname{int}K\setminus\overline U$. Let $q$ be a farthest point of $K$ from $p$, and let $u=(q-p)/\|q-p\|$. The tangent plane at $q$ of the ball centered at $p$ through $q$ supports $K$ only at $q$. In the plane through $p$ perpendicular to $u$ choose a point $z$ of $\partial K$. We have $q_T=p_T\ne z_T$. Choose $a,b\in U$ close to $q,z$. The same swap now makes one corner approach $p$, outside $\overline U$, and the other approach $z_T+(q\cdot u)u$, outside $K$ because it lies in the supporting plane but is not $q$. This is again a forbidden rectangle. Thus $\overline U=K$.

The rectangle condition holds also with $\operatorname{int}K$ as the inside set. Otherwise perturb the inside diagonal endpoints into $U$. Retain the direction of the exterior diagonal, and move its midpoint and length to match the perturbed diagonal. The points remain a nondegenerate rectangle, and the two exterior endpoints remain outside $K$.

# The planar conclusion

In dimension two, any two horizontal chord intervals $[\ell(y),r(y)]$ at interior heights are nested. Otherwise each interval has an interior point strictly outside the other, producing an inside–outside rectangle. This holds in every orientation.

Put three boundary vertices of a rectangle at $(x_1,y_1),(x_2,y_1),(x_1,y_2)$ with $x_1<x_2$ and $y_1<y_2$. The chord at $y_1$ is $[x_1,x_2]$. The height $y_2$ cannot be the upper support: if it were, the lower support point would also have tangential coordinate $x_1$ by constant width, placing $(x_1,y_1)$ strictly between the extreme points and hence in the interior. Thus the chord at $y_2$ is nondegenerate. If $x_1$ were its right endpoint, the two intervals would have disjoint interiors, contrary to nesting. Hence $\ell(y_2)=x_1=\ell(y_1)$.

Strict convexity of $K$ makes $\ell$ strictly convex, since the open segment between distinct left endpoints lies in the interior. Thus at heights just below $y_2$ the left endpoint is below $x_1$, and just above $y_2$ it is above $x_1$. The right endpoint function is continuous at $y_2$ by concavity. If $r(y_2)>x_2$, move the height slightly up; if $r(y_2)<x_2$, move it slightly down. Either gives two nonnested intervals. Hence $r(y_2)=x_2$, and the fourth vertex is on the boundary.

We can now apply the Besicovitch–Danzer theorem (Besicovitch 1961; Danzer 1963): a convex closed curve containing the fourth vertex of every rectangle whenever it contains the other three is a circle. This classical theorem concerns vertices *on* the curve. Zamfirescu (Zamfirescu 1988) considered the same boundary condition for general Jordan curves and related infinitesimal versions. Here its hypothesis is deduced from the different condition using strictly interior and exterior vertices.

# Higher dimensions and the converse

Each affine two-plane cutting $\operatorname{int}K$ meets it in a proper convex section satisfying the planar condition. Relative interior points of the section are ambient interior points, by strict convexity, so every such section is a disk. Choose $o\in\operatorname{int}K$ and denote the radial lengths from it by $r_+(u),r_-(u)$ on the line in a unit direction $u$. In any plane through $o$, write its disk’s center and radius as $o+c_P$ and $\rho_P$. Its two radial roots give $$r_+(u)r_-(u)=\rho_P^2-\|c_P\|^2,\qquad
 r_+(u)-r_-(u)=2c_P\cdot u .$$ Any two directions lie in a two-plane. The first quantity is therefore a constant $k>0$, and the second, extended homogeneously, is linear, say $2c\cdot u$ for unit $u$. These roots give the ball $\|x-o-c\|^2\le k+\|c\|^2$.

Conversely, an open set with ball closure lies in the interior of that ball. The sums of squared distances to the center of the ball are equal for the two opposite vertex pairs of any rectangle, since its diagonals have equal length and common midpoint. One pair cannot lie strictly inside the ball while the other lies outside it.

# AI Usage

OpenAI Dot developed the support-point, hole-removal and nested-chord arguments and their higher-dimensional extension. No numerical computation is used as proof.

# AI Reviewers

An independent OpenAI reviewer checked the source, the constant-width deduction, the strict exterior perturbations, the three-boundary-vertices argument, and the passage from disks to balls.





Besicovitch, A. S. 1961. “A Problem on a Circle.” *Journal of the London Mathematical Society* 36: 241–44. <https://doi.org/10.1112/jlms/s1-36.1.241>.





Danzer, L. W. 1963. “A Characterization of the Circle.” In *Convexity*, 7:99–100. Proceedings of Symposia in Pure Mathematics. American Mathematical Society.





Melzak, Z. A. 1965. “Problems Connected with Convexity.” *Canadian Mathematical Bulletin* 8 (5): 565–73. <https://doi.org/10.4153/CMB-1965-040-x>.





Zamfirescu, Tudor. 1988. “An Infinitesimal Version of the Besicovitch–Danzer Characterization of the Circle.” *Geometriae Dedicata* 27: 209–12. <https://doi.org/10.1007/BF00151352>.




