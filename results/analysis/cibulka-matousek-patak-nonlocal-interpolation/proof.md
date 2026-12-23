# The nonlocality question

A function on $\mathbb R$ is *$k$-monotone* if its $(k-2)$nd derivative exists and is convex. Cibulka, Matoušek and Paták (Cibulka, Matoušek, and Paták 2015, after Theorem 1.3) proved that 3-monotone interpolation admits arbitrarily large minimal obstructions. They observed that their method extended to odd $k$, and wrote:

> The case of even $k$ seems somewhat more problematic. *Cibulka, Matoušek and Paták, [*Ramsey-type results for geometric interpolation*](https://arxiv.org/pdf/1404.4731#page=3), after Theorem 1.3, p. 3 (2014).*

We construct such obstructions for every even $k\ge4$, without prescribing any special spacing of the abscissae.



**Theorem 1**. *Fix $k\ge3$, $r\ge1$, and any real numbers $x_1<\cdots<x_n$, where $n=k+2r+1$. There is a nonempty open set of height vectors $y\in\mathbb R^n$ that have no $k$-monotone interpolant, but whose restriction to each proper subset has one. On such a subset the interpolant can be chosen to be a polynomial of degree at most $k-1$ plus $r$ positive multiples of truncated powers of degree $k-1$.*



# A nonnegative spline using every abscissa

Put $p=k-1$ and $m=n-k=2r+1$. The vectors $c\in\mathbb R^n$ that annihilate the values of all polynomials of degree at most $p$ form a space of dimension $m$. Associate to such a vector the compactly supported spline $$S_c(t)=\sum_{j=1}^n c_j(x_j-t)_+^p,\qquad v_+=\max(v,0).$$ Its coefficients are unique: the jump of its $p$th derivative at $x_j$ is a fixed nonzero constant times $c_j$. Conversely, the normalized B-splines for these knots are $$B_i(t)=(x_{i+k}-x_i)\sum_{j=i}^{i+k}
    \frac{(x_j-t)_+^p}{\prod_{i\le s\le i+k,\,s\ne j}(x_j-x_s)},
 \qquad 1\le i\le m .$$ The displayed coefficients annihilate polynomials of degree $<k$ by the divided-difference formula. These vectors are independent by their different first nonzero positions, hence they form a basis. Each $B_i$ is positive on $(x_i,x_{i+k})$ and zero off its closure.

Choose $x_{2h+1}<u_h<x_{2h+2}$ for $1\le h\le r$. Form a matrix $H$ with columns indexed by the $B_i$ and consecutive row pairs $B_i(u_h),B_i'(u_h)$. All its maximal minors $\Delta_i$, obtained by deleting column $i$, are strictly positive. Indeed, the $j$th surviving column $b_j$ equals $j$ or $j+1$; for $j=2h-1,2h$, $$x_{b_j}<u_h<x_{b_j+k}.$$ The osculatory spline collocation theorem of de Boor (Boor 1976, Theorem 2, p. 542) states that the determinant is nonnegative, and is positive when the B-spline in each diagonal position is positive at the corresponding site. Repeated sites in this theorem use successive derivative evaluations.

Append the row $B_i(t)$ below $H$, and denote the determinant by $S(t)$. For $t\notin\{u_h\}$, sorting this row crosses whole pairs of rows, hence does not change the sign. The same collocation theorem gives $S(t)\ge0$, first away from knots and then everywhere by continuity. At each $u_h$ the value and first derivative vanish by repeated rows. The expansion of $S$ has B-spline coefficients $a_i=(-1)^{m+i}\Delta_i$, all nonzero with alternating signs; these coefficients span $\ker H$.

Write $S=S_c$. For any fixed $j$, every summand of $c_j$ has sign $$(-1)^{m+i}(-1)^{i+k-j}=(-1)^{m+k-j}
 \qquad (i\le j\le i+k).$$ At least one summand occurs at every abscissa. Consequently $c_j\ne0$ for all $j$, with no spacing restrictions.

# A separating functional with invertible deletions

Every $k$-monotone $f$ satisfies $\sum_jc_j f(x_j)\ge0$. To see this, on a compact interval with the $x_j$ in its interior, the distributional derivative $f^{(k)}=\mu$ is a nonnegative locally finite measure by convexity of $f^{(k-2)}$. Restrict it to this interval. Subtracting $\int(x-t)_+^p\,d\mu(t)/p!$ from $f(x)$ leaves a polynomial of degree at most $p$ in its interior, since its $k$th derivative is zero. Thus the sum in question equals $\int S(t)\,d\mu(t)/p!\ge0$.

Consider the $n-1$ parameters of the family $$f_{P,b,v}(x)=P(x)+\sum_{h=1}^r b_h(x-v_h)_+^p,
 \qquad \deg P\le p,\ b_h>0 .$$ These are globally $k$-monotone: their $(k-2)$nd derivatives are affine functions plus positive multiples of convex hinges. Let $y^0$ be the sampled heights at $P=0$, $b_h=1$, $v_h=u_h$. Then $c\cdot y^0=\sum_h S(u_h)=0$.

The parameter-to-height map is smooth near this parameter choice since the $u_h$ avoid the $x_j$. A vector $d$ belongs to its Jacobian’s left kernel precisely when it annihilates the polynomial columns and satisfies $S_d(u_h)=S_d'(u_h)=0$ for every $h$ (differentiate with respect to the masses and locations). In B-spline coordinates these are exactly the equations $H a=0$. Hence the left kernel is the line spanned by $c$. On deleting any one row the remaining square matrix is invertible: a dependence would extend by zero to a multiple of $c$, which has no zero coordinate. The inverse function theorem therefore produces an open neighborhood of every deletion of $y^0$ consisting entirely of data attained by this family with $b_h>0$.

Intersect the inverse images of those finitely many neighborhoods under the deletion maps. Their intersection is open and contains $y^0$. Every $y=y^0-\epsilon c$ for sufficiently small $\epsilon>0$ lies there but violates $c\cdot y\ge0$. The intersection with this strict violating halfspace is the claimed open set. All smaller proper subsets are covered by restriction. $\square$

# Related Work and scope

The cardinalities $n=k+2r+1$ already preclude every finite local test; the theorem does not classify the other cardinalities. Pór (Pór 2017) reports a solution to a different question from the same paper: finding a large interpolable or reflected-interpolable subset in a sufficiently large data set. That Ramsey theorem does not bound the size of minimal obstructions. The representation by truncated powers, the B-spline duality of Kopotun and Shadrin (Kopotun and Shadrin 2003), and de Boor’s collocation theorem are classical. The paired interpolation sites produce a single constraint that disappears upon every deletion.

#### AI Usage.

OpenAI Dot derived the nonnegative cofactor spline and the inverse-function argument, checked the support indices and signs, and drafted the note. No computer algebra, formal verification or human proof review is claimed.

#### AI Reviewers.

A separate OpenAI Dot instance checked de Boor’s osculatory determinant criterion, the knot-coefficient signs, the distributional argument, the inverse function theorem for all deletions, and the original question’s scope.





Boor, Carl de. 1976. “Total Positivity of the Spline Collocation Matrix.” *Indiana University Mathematics Journal* 25 (6): 541–51. <https://ftp.cs.wisc.edu/Approx/tp.pdf>.





Cibulka, Josef, Jiří Matoušek, and Pavel Paták. 2015. “Three-Monotone Interpolation.” *Discrete & Computational Geometry* 54: 3–21. <https://doi.org/10.1007/s00454-015-9695-9>.





Kopotun, Kirill, and Alexei Shadrin. 2003. “On $k$-Monotone Approximation by Free Knot Splines.” *SIAM Journal on Mathematical Analysis* 34 (4): 901–24.





Pór, Attila. 2017. “$k$-Monotone Interpolation.” In *Discrete Geometry and Convexity in Honour of Imre bárány*, 89–90. Alfréd Rényi Institute of Mathematics. <https://real.mtak.hu/86263/1/barany70kotet_VEGLEGES.pdf#page=89>.




