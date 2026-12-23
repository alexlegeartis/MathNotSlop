# The questions

A convex solid is a closed full-dimensional convex set. A convex quadric is the boundary of a convex component of the complement of the zero set of a real quadratic polynomial; this convention includes wedges and strips. A direction is nonrecessional if it and its negative are outside the recession cone. In that case every parallel line meets a convex solid in a bounded segment, a single point, or the empty set.

In Problem 1 of his 2011 paper (Soltan 2011, Problem 1, p. 25), Soltan asked whether one may replace midpoint hyperplanarity by hyperplanarity of direction-dependent division points in his open-direction characterization. In his later survey he asked a local planar question:

> “Is it true that the graphs of $f$ and $g$ are subsets of the same convex quadric curve?” *Soltan, [*Characteristic properties of ellipsoids and convex quadrics*, Problem 8.2 (2019)](https://doi.org/10.1007/s00010-018-0620-1), with attribution to his 2014 chapter*

Here $f<g$ are real-valued functions on a closed interval, $f$ convex and $g$ concave. The hypothesis is that, for every directed line sufficiently close to vertical, there exist one line and one $0<\lambda<1$ such that whenever a translate meets the two graphs at $u,v$, the point $(1-\lambda)u+\lambda v$ lies on the chosen line. Neither the fraction nor the line is prescribed or assumed continuous.



**Theorem 1**. *The answer to Problem 8.2 is yes, including when endpoint continuity is not assumed.*



# Normalize the vertical family

Write the interval as $[A,B]$; for $A=B$ any ellipse through the two points suffices. The vertical division line is the graph of an affine function, since its points project onto $[A,B]$. Subtracting it by an affine shear leaves the two graphs $$y=-h(x),\qquad y=k h(x),
 \qquad h>0\ \text{concave},\quad k>0.$$ The hypothesis is preserved for an open neighborhood of the vertical direction. Lines of direction $(p,1)$ have equation $x-py=t$. A lower point over $x$ and upper point over $s$ lie on one such line if and only if $$s-x=p\bigl(h(x)+k h(s)\bigr).
 \label{pair}$$ For an interior $x$ and sufficiently small $p$, there is a unique nearby solution $s\to x$: the map $s\mapsto s-pk h(s)$ is strictly increasing on an interior neighborhood by local Lipschitz continuity, and its range contains $x+p h(x)$. This holds uniformly on each fixed compact subinterval of $(A,B)$. The division line is not parallel to $(p,1)$ for small $p$, since $t=x+p h(x)$ varies over an interval. Writing its $y$-coordinate as an affine function of $t$, and using $\lambda(p)k>0$, gives $$h(s)=a_p h(x)+b_p x+c_p
 \label{affine}$$ for every pair <a href="#pair" data-reference-type="eqref" data-reference="pair">[pair]</a>.

Assume first that $h$ is nonaffine in the interior. Three noncollinear graph points $(x_i,h(x_i))$ at differentiability points determine the coefficients of <a href="#affine" data-reference-type="eqref" data-reference="affine">[affine]</a>. Such points exist by density of differentiability points and continuity of $h$. At $p=0$ the coefficients are $1,0,0$; differentiating at those three points gives derivatives $a,b,c$. Indeed, $(s-x)/p\to(k+1)h(x)$, so at every differentiability point, $$K h h'=a h+b x+c=:w,\qquad K=k+1.
 \label{ode}$$ As $h>0$ and $h$ is absolutely continuous on compact subintervals, the continuous right side after division by $Kh$ gives $h\in C^1$, and then <a href="#ode" data-reference-type="eqref" data-reference="ode">[ode]</a> gives smoothness by iteration. The implicit function theorem at the three fixed points now gives smooth coefficients $a_p,b_p,c_p$ near zero.

# The conic and the two branches

Let $A_2$ and $A_3$ denote the quadratic and cubic Taylor coefficients in $p$ of the right side of <a href="#affine" data-reference-type="eqref" data-reference="affine">[affine]</a>. Each is an affine combination of $h,x,1$. By <a href="#pair" data-reference-type="eqref" data-reference="pair">[pair]</a>, $s-x=Kph+kp^2 w+kp^3 A_2+O(p^4)$. Using $K(h'^2+hh'')=a h'+b$, the quadratic coefficient is $$A_2=kwh'+\tfrac12 K^2 h^2 h''
     =\frac{k-1}{2K}\frac{w^2}{h}+\frac a2 w+\frac{Kb}{2}h.
 \label{second}$$ For $k\ne1$ it follows that $w^2/h$ is an affine combination of $h,x,1$. For $k=1$ and $a=0$, <a href="#ode" data-reference-type="eqref" data-reference="ode">[ode]</a> integrates to $h^2=(b/2)x^2+cx+e$. If $k=1$ and $a\ne0$, using $2(3h'h''+h h''')=a h''$ gives $$\begin{aligned}
 A_3
 &=A_2 h'+2hw h''+\tfrac43 h^3 h'''
   =A_2h'+\tfrac23 a h^2h'' \\
 &=\frac a{12}\frac{w^2}{h}
   +\left(\frac b2+\frac{a^2}{6}\right)w+\frac{ab}{3}h.
 \end{aligned}\label{third}$$ Again $w^2/h$ is an affine combination of $h,x,1$. In those cases, subtracting $a^2h+2a(bx+c)$ and multiplying by $h$ yields $(bx+c)^2=h(A_* h+B_* x+C_*)$ for constants $A_*,B_*,C_*$. This is a nonzero polynomial relation because $b=c=0$ would make $h$ affine by <a href="#ode" data-reference-type="eqref" data-reference="ode">[ode]</a>. Thus in every case the graph of $h$ lies on a conic $C$. The conic is nondegenerate: a degenerate real conic is contained in the union of two lines or is at most a point in the affine chart, and a $C^1$ graph on an interval contained in two lines is affine.

Set $\widetilde y=a_p y+b_p x+c_p$. The affine map $$(x,y)\longmapsto (s,\widetilde y)
 =\bigl(x+p(y+k\widetilde y),\,\widetilde y\bigr)$$ is invertible near $p=0$. By <a href="#pair" data-reference-type="eqref" data-reference="pair">[pair]</a> and <a href="#affine" data-reference-type="eqref" data-reference="affine">[affine]</a> it maps an open arc of $C$ into $C$, so preserves $C$ as a projective conic. The useful identity is $s-kp\widetilde y=x+py$, including the exact constant term on each line. If $S$ is a nonsingular homogeneous matrix for $C$, and $M_p$ the matrix of the affine map, then $M_p^{\mathsf T} S M_p=\mu_p S$ and $M_p S^{-1}M_p^{\mathsf T}=\mu_p S^{-1}$. Write $D$ for the quadratic form of $S^{-1}$ and put $H(r,t)=D(1,-r,-t)$. Substituting the line vector $(1,-kp,-t)$ and its pullback $(1,p,-t)$ shows $$H(kp,t)\doteq H(-p,t),
 \label{pencil}$$ where the nonzero scalar can depend on $p$.

If $k\ne1$, the projective vector of coefficients in $t$ of $H(r,t)$ is invariant under $r\mapsto-kr$ and its inverse near zero. It is defined there, since $H(0,t)$ is not the zero polynomial (the dual conic contains no line). Iterating the contracting choice gives a projectively constant vector. Therefore $H(r,t)=A(r)B(t)$ as polynomials: divide a fixed coefficient by its nonzero value at zero to obtain $A(r)$. This contradicts nondegeneracy. If both factors vary the conic is reducible; if one is constant the homogeneous form omits a coordinate. Thus $k=1$.

When $k=1$, <a href="#pencil" data-reference-type="eqref" data-reference="pencil">[pencil]</a> gives polynomial cross-product identities between the coefficient lists of $H(r,t)$ and $H(-r,t)$. They are proportional over $\mathbb R(r)$. Both lists are primitive in $\mathbb R[r]$, since $H$ is irreducible and depends on $t$; hence their multiplier is constant and equals $1$ at zero. The dual conic, and therefore $C$, is invariant under $(x,y)\mapsto(x,-y)$. Its equation is even in $y$: an odd quadratic would have a factor $y$. Nondegeneracy forces the $y^2$-coefficient to be nonzero, giving $$y^2=Q(x),\qquad h(x)=\sqrt{Q(x)}$$ for a polynomial $Q$ of degree at most two.

# Endpoints and convex components

Finiteness and concavity give finite one-sided endpoint limits. Take $x=A$, $p>0$. For small $p$, $A+p h(A)$ is strictly above the left limit $A-pk h(A+)$ of the continuous interior map $s\mapsto s-pk h(s)$ and below its value at a fixed interior point. Thus some interior $s$ satisfies <a href="#pair" data-reference-type="eqref" data-reference="pair">[pair]</a>; boundedness gives $s\to A+$ as $p\to0$. In the nonaffine case <a href="#affine" data-reference-type="eqref" data-reference="affine">[affine]</a> and $(a_p,b_p,c_p)\to(1,0,0)$ give $h(A+)=h(A)$. At $B$ take $p<0$.

If $h$ is affine on the interior, extend the two affine graph lines past the endpoints. For fixed small $p$ and the given $\lambda(p)$, their division points run along the nonparallel actual division line on an interval of $t$, so also lie on it for all $t$. At $x=A$ and the same $t$ as in the preceding construction, the upper point is on its extension. If the true lower endpoint differs from the affine lower-line intersection, that difference is a nonzero multiple of $(p,1)$. After multiplication by $1-\lambda(p)>0$ it moves the division point off the nonparallel line, impossible. The other endpoint is identical with the sign of $p$ reversed.

An affine $h$ gives two lines bounding a convex wedge or strip, namely the region between the lines where $h>0$. Otherwise write $Q(x)=u x^2+vx+w_0$. Concavity and nonaffinity of $\sqrt Q$ give $4uw_0-v^2<0$. The region $y^2<Q(x)$ over the positive interval containing $[A,B]$ is respectively an ellipse interior, a parabola interior, or one convex component of a two-sheeted hyperbola as $u<0$, $u=0$, or $u>0$. Both graphs lie in its boundary. Undo the vertical shear to finish the local proof.

# Completion of the 2011 characterization



**Theorem 2**. *Let $K\subset\mathbb R^n$, $n\ge2$, be a convex solid, distinct from a halfspace, and let $T$ be a nonempty open set of nonrecessional unit directions. Suppose that for each $e\in T$, some $0<\lambda(e)<1$ gives a hyperplanar set of division points for all chords parallel to $e$. Then $K$ is a solid convex quadric. Conversely, a solid convex quadric has this division property with midpoint fractions.*



In dimension two choose a direction in $T$ which is not parallel to a nontrivial boundary segment. There are at most countably many excluded directions: the relative interiors of maximal straight boundary segments are disjoint nonempty open intervals in the second-countable topological boundary, using the local convex graph chart there. Rotate the chosen direction to vertical. Over the interior $J$ of the horizontal projection, the bounded chords are between finite convex and concave functions with strict separation. The local theorem applies on every compact subinterval of $J$. Use one common vertical normalization from the global vertical division fraction. If the normalizing height is affine on $J$, the same two lines work throughout. Otherwise fix a noncollinear triple; all compact enlargements containing it give the same symmetric conic, since their squared heights are quadratic polynomials agreeing on an interval.

Let $J_*$ be the entire positive interval of that quadratic (or affine height) containing $J$. If $J\subsetneq J_*$, an endpoint of $J$ inside $J_*$ would, by closedness, contain the nontrivial vertical limiting segment. That is impossible by choice of direction. Hence $J=J_*$. Over $J$ the solid coincides with the filled quadric. Both solids are the closures of their parts over $J$: for any point at a projection endpoint, take the segment towards an interior point. This proves equality.

In higher dimension, quotient by the linearity space $L=\operatorname{rec}K\cap(-\operatorname{rec}K)$. There is an orthogonal decomposition $K=L+K_0$ with $K_0$ line-free. Projecting the open set $T$ to $L^\perp$ and normalizing yields a nonempty open set of nonrecessional directions there; projection followed by radial projection is locally open off the zero projection. Chord parameters are unchanged. Each original division set is the inverse image of the corresponding quotient set, so a containing hyperplane is parallel to $L$ and descends. Quotient dimension one gives a bounded interval and hence a slab. In dimension two use the preceding proof. For quotient dimension at least three, use Soltan’s line-free result (Soltan 2014), stated as Theorem 8.6 in (Soltan 2019). The inverse image of a solid convex quadric under this projection is again a solid convex quadric. Conversely, for a nonrecessional direction the two intersection roots of the quadratic equation have affine sum by Vieta; the leading coefficient does not vanish in such a direction in the canonical convex-quadric forms. This gives the midpoint hyperplane.

# Division points in a fixed tube: the second 2011 question

In the same 2011 paper, Problem 2 asks whether the midpoint condition in Theorem 2 can be replaced by direction-dependent division fractions (Soltan 2011, 26). Here $p\in\operatorname{int}K$ and $\delta>0$ are fixed, and for each bounded chord $h$ through $p$ one only uses the parallel chords in the closed circular cylinder $C_\delta(h)$ of radius $\delta$ around its line. Soltan’s Theorem 2 says that midpoint hyperplanarity for every such family is equivalent to containment of $$\Omega_\delta(p)=\bigcup_{h\ni p} \bigl(C_\delta(h)\cap\partial K\bigr)$$ in a convex quadric. We prove that the proposed weaker condition implies the midpoint condition at the same $\delta$. The converse is immediate.

Translate $p$ to $0$ and fix a nonrecessional unit direction $e$. If its given fraction is $1/2$, the midpoint condition already holds. Otherwise use vertical coordinates $(z,y)\in e^\perp\times\mathbb R$. Let $f(z),g(z)$ be the lower and upper endpoints of the bounded chord over $z$, with projected domain $\Pi$. On $U=\operatorname{int}\Pi\cap B_\delta(0)$, $f$ is finite convex, $g$ finite concave, and $f<g$.

For every unit $v\in e^\perp$, restrict to the plane spanned by $e,v$, with transverse coordinate $x$ along $v$. On a compact interval with $xv\in U$, all near-vertical joining chords satisfy the local hypothesis. Indeed a chord of direction $(q,1)$ through $(x,y)$ has distance $\lvert x-qy\rvert/\sqrt{1+q^2}$ from the central parallel line. This is less than $\delta$ for small $q$, uniformly on the compact graph pieces. Moreover a supplied division hyperplane cannot be parallel to that direction: the projection of the division points contains an open set in the transverse space because $0\in\operatorname{int}K$. Thus the hyperplane cuts the chosen two-plane in a line. The proof of the local theorem showed that when the given vertical fraction is not $1/2$, the normalized height must be affine. Therefore $f$ and $g$ are affine on every signed line through $0$ in $U$.

A supporting affine function to $f$ at $0$ agrees with $f$ throughout $U$: their difference on each such line is affine, nonnegative, and vanishes at an interior point. Apply the same argument to $-g$. Write the resulting affine functions as $\ell_f,\ell_g$. For any remaining chord location $z\in\Pi\cap\overline{B_\delta(0)}$, we have $\tau z\in U$ for $0\le\tau<1$. Blending each point of the chord over $z$ with an interior point over $0$ and letting $\tau\uparrow1$ bounds its height between $\ell_f(z)$ and $\ell_g(z)$. Conversely both affine endpoints at $z$ are limits of points of the closed solid, so are attained. Thus the midpoint condition holds throughout the original closed cylinder. Apply Theorem 2 for the same $\delta$ to finish Problem 2.

# Related results and scope

The 2011 paper already proves the fixed-midpoint open-direction characterization and records earlier positive results for convex bodies and for the family of all nonrecessional directions. The 2014 chapter is credited with the line-free $n\ge3$ case. The 2019 survey attributes its planar local Problem 8.2 to that chapter and explicitly leaves $n=2$ open in Theorem 8.6. We checked the exact local statement in the author’s survey manuscript, p. 22, and the 2014 chapter metadata, not the chapter’s internal problem number or page. The new argument supplies the local planar result with arbitrary permitted fractions; the fixed-tube proof uses Soltan’s original midpoint theorem as its last step. We do not address the separate parallelogram question in Problem 8.1 or an exterior tube center.

# AI Usage

OpenAI Dot developed the two-graph normalization, the second- and third-order conic argument, the dual-pencil step, the planar-to-global completion, and the reduction from nonmidpoint fractions to midpoint hyperplanarity in fixed-radius tubes. The paper gives a mathematical proof rather than a computational certificate.

# AI Reviewers

An independent OpenAI reviewer checked the source statements, Taylor coefficients, dual-pencil argument, endpoint cases, global lineality reduction, and the reduction on the original closed tubes.





Soltan, Valeriu. 2011. “Convex Solids with Hyperplanar Midsurfaces for Restricted Families of Chords.” *Buletinul Academiei de Ştiinţe a Republicii Moldova. Matematica*, no. 2(66): 23–40. <https://www.mathnet.ru/eng/basm286>.





———. 2014. “Characterizations of Convex Quadrics in Terms of Plane Quadric Sections, Midsurfaces, and Shadow-Boundaries.” In *New Frontiers of Multidisciplinary Research in STEAM-H (Science, Technology, Engineering, Agriculture, Mathematics, and Health)*, edited by Bourama Toni, 90:79–110. Springer Proceedings in Mathematics & Statistics. Springer. <https://doi.org/10.1007/978-3-319-07755-0_4>.





———. 2019. “Characteristic Properties of Ellipsoids and Convex Quadrics.” *Aequationes Mathematicae* 93 (2): 371–413. <https://doi.org/10.1007/s00010-018-0620-1>.




