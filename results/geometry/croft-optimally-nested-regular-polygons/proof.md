# The problem and formula

Take a regular $n$-gon of circumradius one and enclose it by a regular $m$-gon, allowing independent translation and rotation. Croft asks for the largest inner-to-outer area ratio and the maximizing configurations; equivalently, minimize the outer inradius $R_*$ (Dilworth and Mane 2010, sec. 1). Dilworth and Mane solved the case $\gcd(m,n)>1$, but left the coprime symmetry and size conjecture open (Dilworth and Mane 2010, sec. 9). Ferroni later asked for an exact formula without imposing concentricity (Ferroni 2021). Our notation has $n$ on the inside, the reverse of Dilworth and Mane’s.



**Theorem 1**. *If $\gcd(m,n)>1$, the known answer is $R_*=\cos(\pi/\operatorname{lcm}(m,n))$, with concentric optimal placements. If $\gcd(m,n)=1$, choose the signed inverse $a_0$ of $n\bmod m$ with $|a_0|<m/2$, and put $$\omega=\frac{2\pi |a_0|}{m},\qquad
 \delta=\frac{2\pi}{mn},\qquad q=\frac{\pi}{2\omega}.$$ For $s=0,\tfrac12$, bracket $q$ by consecutive $L_s,U_s\in\mathbb Z+s$, and write $x(v)=\cos(v\omega)$, $h(v)=\cos(v\delta)$. Define $$R_s=\frac{x(L_s)h(U_s)-x(U_s)h(L_s)}
              {x(L_s)-x(U_s)} .$$ If $q\in\mathbb Z+s$, use $R_s=h(q)$ instead. Then $R_*=\min(R_0,R_{1/2})$. Modulo the dihedral symmetries, all optimal orientations are the winners in this minimum: the inner rotation is $-s\delta$ relative to an outer side normal. At a winning orientation the center is unique and lies on the common symmetry axis, at signed distance $(h(L_s)-h(U_s))/(x(L_s)-x(U_s))$ from the inner center in the direction of angle $-\pi a_0(2s)/m$ from that normal.*



Thus for an inner polygon of area one the minimum outer area is$$\frac{2m\tan(\pi/m)R_*^2}{n\sin(2\pi/n)}.$$ With outer circumradius one, the maximal inner circumradius is $\cos(\pi/m)/R_*$.

# An affine majorant and two endpoint configurations

Label the fixed outer normals by $u_j=e^{2\pi ij/m}$ and rotate the centered inner polygon by $-\theta$. If $h_j(\theta)$ is its support in direction $u_j$, containment in the outer polygon of center $c$ and inradius $R$ means $$h_j(\theta)\le R+c\cdot u_j\qquad\text{for every }j .$$ Any convex combination of normals equal to zero gives a lower bound on $R$ by the same combination of heights. An affine majorant hitting its selected heights therefore certifies optimality.

The minimum at fixed orientation is even in $\theta$ and has period $2\pi/\operatorname{lcm}(m,n)$, by reflection and the two cyclic symmetries. In the noncoprime case, averaging the center over the common rotations allows the center zero. The angular differences between normals and radii form the equally spaced grid of that period, giving the stated radius. At the midpoint of a grid interval the active normals include one orbit spanning the plane if the common order is at least three. If the order is two, the adjacent grid residues give two distinct opposite pairs. In either case equality of the active constraints forces any optimal center to be zero.

For the rest assume coprimality and $0\le\theta\le\delta/2$. Reindex by $k\equiv nj\bmod m$ with representatives $-\lfloor m/2\rfloor,\ldots,
\lceil m/2\rceil-1$. The nearest inner radius then gives $h_k(\theta)=\cos(k\delta+\theta)$; indeed the argument lies in $[-\pi/n,\pi/n]$. Reflect the coordinate system if needed so that $u_k$ has angle $k\omega$. At $\theta=s\delta$, measuring the normals from the axis at angle $-s\omega$ gives angle $(k+s)\omega$ and height $\cos((k+s)\delta)$. In the original coordinates this is a shared symmetry axis because $a_0n\equiv1\bmod m$ and $2s$ is an integer.

We show that the secant through the bracket rows in the theorem majorizes all rows. Its intercept at $x=0$ is the least radius, since those rows occur symmetrically and their normals can be balanced. For an exact bracket use a tangent at $x=0$. Let $$f(x)=\cos((\delta/\omega)\arccos x).$$ This is strictly concave: for $e=\delta/\omega<1$, $f'(\cos u)=e\sin(eu)/\sin u$ is strictly increasing in $u\in(0,\pi)$, by the decrease of $u\cot u$. For $v=|k+s|$ each sampled height $h(v)$ lies at or below $f(x(v))$, since the principal angle $\arccos(\cos(v\omega))$ is at most $v\omega$.

If $U_s\omega\le\pi$, the bracket rows lie on this concave graph. Their secant majorizes the graph outside the bracket’s $x$-interval. A different row strictly inside that interval must have $v>U_s$, since $v<L_s$ lies in the decreasing unwrapped range. Its height is below $h(U_s)$, hence below the secant. For an exact bracket the tangent majorizes the graph, strictly off its contact abscissa. Thus only the bracket rows are tight. Both signs of the bracket indices occur, with the angle-$\pi$ row counted once when the signs coincide.

The one wrapped-bracket case is $s=1/2$, $\omega>2\pi/3$. Here $L_s=1/2,\ U_s=3/2$. Put $A=\pi/2-\omega/2\in(0,\pi/6)$ and $B=\delta/2$. For $v=l+1/2$ the abscissa is $x_l=(-1)^l\sin((2l+1)A)$ and height $h_l=\cos((2l+1)B)$. The bracket has $x_0>0>x_1$. A row $l\ge2$ with $x_l\ge x_1$ lies strictly below the increasing secant. Otherwise, with $k=2l+1$, compare $$\frac{x_1-x_l}{x_0-x_1}
 \le \frac{(k-3)A}{\sin A+\sin3A}
 \le \frac{\pi(k-3)}8
 < \frac{k-3}2
 \le \frac{h_1-h_l}{h_0-h_1}.$$ The first bound uses the Lipschitz property of absolute sine, and the last follows by integrating increasing sine on $[B,kB]\subset[0,\pi/n]$. This proves the same strict majorization in the wrapped case.

# One balancing set works at both endpoints

Let $u=\lfloor q\rfloor$. For $u<q<u+\tfrac12$ the common tight indices are $-u,u,-u-1$; for $u+\tfrac12<q<u+1$ they are $u,u+1,-u-1$. In each case the three circular gaps of their normals are strictly less than $\pi$, as is seen by comparing $(2u+1)\omega$ with $\pi$. Thus there is a strictly positive balancing triple. If $q=u$ or $q=u+\tfrac12$, the common rows are respectively the opposite pair $\{-u,u\}$ or $\{u,-u-1\}$. These statements follow by intersecting the integer absolute-index bracket at $s=0$ with the half-integer one at $s=1/2$.

The ordinates at any intermediate $\theta$ are the sine interpolation of their values at the two endpoints: $$h_k(\theta)=
 \frac{\sin(\delta/2-\theta)}{\sin(\delta/2)}h_k(0)
 +\frac{\sin\theta}{\sin(\delta/2)}h_k(\delta/2).$$ Apply the very same coefficients to the two feasible endpoint majorants in fixed normal coordinates. The combined majorant hits the common balancing rows, so it is optimal. Its radius is positive and its second derivative is minus itself. It is therefore strictly concave, and no interior orientation is optimal.

An exact-bracket endpoint never wins: the other endpoint uses indices $q-\tfrac12,q+\tfrac12$ of opposite abscissae with equal magnitude, so its intercept is $h(q)\cos(\delta/2)<h(q)$. At any winning endpoint the nonexact symmetric bracket normals balance and span the plane. Consequently all of them are tight for an optimal center, and the center is uniquely the prescribed secant slope on the symmetry axis.

#### The fixed-angle contact assumption.

Dilworth and Mane’s Assumption 9.1 can be used in an existential form: at each interior orientation, the interpolated maximum-size placement has exactly the two or three common tight rows. The closest inner radius is unique at every such row. The common indices have span less than $n$: for $m\ge5$ their span is at most $2q+1\le mn/[2(m-1)]+1<n$, since $|a_0|n\ge m-1$; for $m=3,4$ the span is two. Two contacts cannot therefore use the same inner vertex, since distinct outer normals are separated by at least $2\pi/m$. These contacts lie in outer edge interiors.

This need not hold for *every* fixed-angle maximizing translation. An inner triangle with angle $-\pi/24$ inside an axis-aligned square has horizontal width smaller than its vertical width. The minimum square can be slid horizontally so the leftmost, bottommost vertex lies at its bottom-left corner. This degeneracy does not affect any globally optimal orientation or the theorem.

# Related work

The noncoprime result and the two coprime candidate orientations are due to Dilworth and Mane (Dilworth and Mane 2010). Karaçam and Girit derive a scaling formula under prescribed symmetry and double contact (Karaçam and Girit 2025); that restriction does not establish global optimality. Their article cites an additional submitted manuscript whose text we could not verify.

# AI Usage

OpenAI Dot derived the concave endpoint majorants, the wrapped-bracket estimate and the common-balancing-set interpolation. It checked the original statements and later related sources and drafted the proof.

# AI Reviewers

An independent OpenAI reviewer checked the reindexing, both types of bracket majorization, the balancing sets, the sine interpolation, and the optimal orientations and centers, including the contact degeneracies.





Dilworth, S. J., and S. R. Mane. 2010. “On a Problem of Croft on Optimally Nested Regular Polygons.” *Journal of Geometry* 99: 43–66. <https://doi.org/10.1007/s00022-011-0065-3>.





Ferroni, Luis. 2021. “Smallest Regular $m$-Gon Covering a Regular $n$-Gon.” MathOverflow, question 385442. <https://mathoverflow.net/questions/385442/smallest-regular-m-gon-covering-a-regular-n-gon>.





Karaçam, Cemil, and Ahmet Çağdaş Girit. 2025. “Optimal Scaling in Double-Contact Regular Polygon Containment.” *Türkiye Mathematical Sciences* 2 (2): 54–63. <https://dergipark.org.tr/en/pub/tms/article/2051112>.




