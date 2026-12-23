# The question

In [Question 10, p. 6 of their 2015 preprint](https://arxiv.org/pdf/1511.03458v1#page=6), Padrol and Ziegler (Padrol and Ziegler 2016) ask: “Are there polytopes that are inscribable in every egg other than the ellipsoid?” An egg here is a smooth strictly convex body. Inscribing a polytope means placing the vertices of some realization of its combinatorial type on the boundary of the given body. We prove the stronger statement:

> In dimension three a one-corner-truncated cube is inscribable in a strictly convex body if and only if the body is not an ellipsoid. In dimension $d\ge3$ the $(d-3)$-fold pyramid over that type has the corresponding property.

This does not classify the types inscribable in *all* eggs, which is the separate Question 9.

# From a nonplanar shadow to incompatible chords

Let $K$ be a strictly convex nonellipsoid in $\mathbb R^3$. By the Blaschke–Busemann shadow-boundary characterization of ellipsoids (Busemann 1955, 93) (also (Soltan 2019, Theorem 9.1)), some parallel shadow boundary of $K$ is nonplanar. Choose this direction as vertical. Let $D$ be the orthogonal projection of $K$ onto the horizontal plane. Write the vertical fibers as $[f(x),-g(x)]$ for $x\in D$. Both $f$ and $g$ are strictly convex on $U=\operatorname{int}D$: strict convexity of $K$ puts the open segment between distinct boundary points in its interior. Also $f<-g$ on $U$. At each $x\in\partial
D$ the fiber is a singleton, because any supporting line of $D$ there lifts to a supporting vertical plane of $K$. Both endpoint functions are continuous at these points by compactness and uniqueness of the limiting fiber. The shadow boundary in this direction consists of these singleton fibers.

Choose a common differentiability point $x_0\in U$ for $f,g$, possible because both are locally Lipschitz. For $y\in U\setminus\{x_0\}$ set $$b_f(y)=f(y)-f(x_0)-Df(x_0)(y-x_0)>0,
 \qquad
 b_g(y)=g(y)-g(x_0)-Dg(x_0)(y-x_0)>0 .$$ If $b_g/b_f$ were constant $c$, then $g=cf+\ell$ on $U$ for some affine $\ell$ and $c>0$. On $\partial D$ this would give $f=-\ell/(1+c)$ by continuity, making the shadow boundary planar. Thus there are far endpoints $y_i=x_0+s_i u_i$, $i=1,2$, where the ratios are different and the two directions $u_i$ are not collinear. If a first differing pair is collinear, a third point off that line differs in ratio from at least one of the two. Choose the orientation of plane coordinates so that the angle from $u_1$ to $u_2$ belongs to $(0,\pi)$.

For endpoints $x_0+su,x_0-tu\in U$, with $s,t>0$ and $|u|=1$, the chord mean of $f$ at $x_0$ is $$A_f(u;s,t)=
     \frac{t f(x_0+su)+s f(x_0-tu)}{s+t};$$ define $A_g$ similarly. Each is continuous and strictly increasing in either distance separately, by the strict convexity chord inequality. At fixed $s$, $$A_f(u;s,t)-f(x_0)=\frac{t}{s}b_f(x_0+su)+o(t)
 \quad(t\downarrow0)$$ and likewise for $g$. For each sufficiently small $h>0$ choose $t_i>0$ on the two lines to make the $f$ excess $A_f(u_i;s_i,t_i)-f(x_0)$ equal to $h$. These choices are unique by strict monotonicity and tend to zero with $h$. The two corresponding $g$ excesses divided by $h$ tend to the distinct ratios above. Thus for all sufficiently small $h>0$ we have two crossing chords with equal $f$ means and unequal $g$ means.

# A controlled swap and a genuine truncation

We need the mismatch between $g$ means to be arbitrarily small near a nondegenerate pair of crossing chords. Choose $r>0$ with the closed disk of radius $r$ about $x_0$ inside $U$ and $r\le\min_i s_i$. In the preceding construction take $h$ also smaller than $$\min_{|u|=1}\bigl(A_f(u;r,r)-f(x_0)\bigr)>0;$$ positivity follows from continuity, compactness and strict convexity. At each direction $u$ there is exactly one symmetric radius $\rho(u)\in(0,r)$ with $f$ excess equal to $h$. It is continuous by uniqueness and compactness, and is unchanged by $u\mapsto-u$. First deform each initial chord to its symmetric one: vary $s$ from $s_i$ to $\rho(u_i)$ and solve for $t$ at fixed excess $h$. The values at $t=0$ and $t=\rho(u_i)$ bracket $h$, so $t$ exists, is unique and continuous, and lies in $(0,\rho(u_i)]$. Take angles $0,\beta$ for the original directions. Rotate the symmetric chords to angles $\beta,\pi$ by linear interpolation. Their angular difference stays strictly between $0$ and $\pi$, and the radii vary continuously. Finally undo the first deformations with the two lines in opposite order; a symmetric chord does not change when its direction is reversed.

Throughout this path the chords have common $f$ mean and cross in both relative interiors. Their four projected endpoints form the vertices of a strict convex quadrilateral. The difference of the $g$ means starts nonzero and ends at its negative. Hence a sequence of unequal-mean pairs tends to an equal-mean pair on this path, with nondegenerate quadrilateral at the limit.

Assigning heights to four such vertices gives coplanar lifts exactly when the two affine diagonal interpolants agree at the intersection. Lift the four bottom corners using $f$; they lie in one plane, the graph of an affine function $L$. Lift three top corners using $-g$, omitting one endpoint on the diagonal with smaller weighted top mean. These lifts give an affine graph $H$. At the omitted corner its height is strictly greater than the real top height: its weighted value on that diagonal must match the larger mean on the other diagonal, and the omitted endpoint has positive weight. Thus the predicted corner $w$ is outside $K$ and the other seven corners lie on $\partial K$. At each of the four projected vertices $H>L$, hence this holds throughout their quadrilateral. Its vertical prism between $L$ and $H$ is an ordinary combinatorial cube.

Pass to a subsequence so that the omitted corner has a fixed label in a neighborhood of the limiting pair. Any three corners of the limiting quadrilateral are noncollinear, so the top plane varies continuously there. At the limit all eight corners lie on $\partial K$, and the three edges incident to the limiting $w$ have midpoints in $\operatorname{int}K$ by strict convexity. For a sufficiently close member of the sequence the three midpoints are still in $\operatorname{int}K$ but $w$ is outside. Each of these edges therefore has an additional $\partial K$ point strictly between its midpoint and $w$. The plane through the three points truncates exactly this corner: in the local cone coordinates at the simple vertex $w$, the removed portion is the tetrahedron with those three points and $w$ as vertices. Its closure lies in the cube by convexity, so no other vertices or edges are removed beyond the three incident pieces. All ten vertices of the remaining polytope lie on $\partial K$.

# The ellipsoid obstruction

The one-corner-truncated cube is a known example of a noninscribable simple polytope, also obtainable from the Dillencourt–Smith criterion (Dillencourt and Smith 1995). For completeness here is the elementary quadric calculation. It is related to the classical Miquel cube completion for circular nets (Bobenko and Huhnen-Venedey 2011, sec. 3).

Suppose such a realization is inscribed on an ellipsoid. Label its seven old vertices by cube bits other than $111$, the truncated corner. By an affine change, place the old vertex $000$ at the origin and its three neighbors at $e_1,e_2,e_3$. The edge rays at a simple vertex of a three-polytope are independent, so this is legitimate. The cube facets through the origin are now in coordinate planes. The three opposite, pentagonal facets have plane equations $B_i x=1$, $i=1,2,3$, with $B_{ii}=1$, because they contain $e_i$ and not the origin. The transformed ellipsoid is $x^{\mathsf T} Mx=d^{\mathsf T}x$ for a positive definite symmetric matrix $M$. The three neighbors give $d_i=M_{ii}>0$.

At the old corner with coordinate indices $i,j$ set, the third coordinate is zero and $x_ix_j\ne0$ by the face incidences. Multiply the two opposite plane equations by $d_ix_i,d_jx_j$ and add, then subtract the quadric equation. This yields $$d_i B_{ij}+d_j B_{ji}=2M_{ij}.$$ It follows that the symmetric part of $\operatorname{diag}(d)B$ is $M$. In particular $B$ has trivial kernel. The point $w=B^{-1}(1,1,1)^{\mathsf T}$ also lies on the ellipsoid, since $w^{\mathsf T} Mw=w^{\mathsf T}\operatorname{diag}(d)Bw
=d^{\mathsf T}w$. But on the line $B_i x=B_j x=1$ lie both the old corner with indices $i,j$ and the cut vertex on its edge towards $111$. Neither lies in the third opposite facet plane, so $w$ is a distinct third point on the line and on the ellipsoid, a contradiction.

# Higher dimensions

A nonellipsoid $K\subset\mathbb R^d$, $d\ge3$, has a nonellipsoidal three-dimensional section through an interior point. To verify this, place that point at the origin. On a line with unit direction $u$ let $p,q$ be the positive radial lengths in directions $u,-u$. Set $A(u)=1/(pq)$ and $B(u)=1/p-1/q$, extending homogeneously with degrees 2 and 1, respectively. If every three-dimensional section through the origin is ellipsoidal, every two-plane is contained in such a section and the restrictions of $A,B$ to it are quadratic and linear. Indeed $p,-q$ are the roots of $A(u)t^2+B(u)t=1$, the line equation of that section’s ellipsoid. Hence $B$ is linear globally and $A$ is a positive definite quadratic form globally, by the parallelogram identity and polarization. The corresponding ellipsoid sublevel has exactly the radial lengths of $K$, so equals $K$.

In the nonellipsoidal section, inscribe the one-corner-truncated cube by the three-dimensional argument. Its vertices lie in $\partial K$ as the section passes through an interior point. Successively choose an apex on $\partial K$ outside the current affine span. This builds the stated iterated pyramid. Conversely, in an ellipsoid realization its three-dimensional base face would itself be inscribed in the ellipsoid section by its affine hull, which is impossible. In dimension two every polygonal type admits a regular inscription in a circle and hence an inscription in any ellipse.

# AI Usage

OpenAI Dot developed the fixed-chord-excess swap, the realization by corner truncation, and the higher-dimensional reduction, and wrote the quadric comparison and exposition. No numerical search or formal proof checker was used.

# AI Reviewers

An independent OpenAI reviewer checked the shadow-to-chord argument, the nondegenerate swap and interior edge crossings, the quadric obstruction, and the reduction to sections. Classical antecedents and the original question’s scope were checked separately.





Bobenko, Alexander I., and Emanuel Huhnen-Venedey. 2011. “Curvature Line Parametrized Surfaces and Orthogonal Coordinate Systems. Discretization with Dupin Cyclides.”





Busemann, Herbert. 1955. *The Geometry of Geodesics*. New York: Academic Press.





Dillencourt, Michael B., and Warren D. Smith. 1995. “A Linear-Time Algorithm for Testing the Inscribability of Trivalent Polyhedra.” *International Journal of Computational Geometry & Applications* 5: 21–36. <https://doi.org/10.1142/S0218195995000039>.





Padrol, Arnau, and Günter M. Ziegler. 2016. “Six Topics on Inscribable Polytopes.” In *Advances in Discrete Differential Geometry*, edited by Alexander I. Bobenko, 407–19. Springer. <https://doi.org/10.1007/978-3-662-50447-5_13>.





Soltan, Valeriu. 2019. “Characteristic Properties of Ellipsoids and Convex Quadrics.” *Aequationes Mathematicae* 93: 371–413. <https://doi.org/10.1007/s00010-018-0620-1>.




