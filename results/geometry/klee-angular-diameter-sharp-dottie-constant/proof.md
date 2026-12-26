# The exact orthogonal-support chord ratio (Klee 1960, K19)

**Status:** complete proof, independently reviewed and approved for the exact K19 subquestion. No absolute novelty claim. One historical question, the exact greatest lower bound in K19; not the separate Green intersection-family question printed immediately below.

**Original source:** Victor Klee, *Unsolved Problems in Intuitive Geometry*, circulated October 1960, K19 “Angular Diameter and Width of Plane Convex Bodies,” printed p.52, reproduced with comments by Branko Grünbaum (2010), [primary PDF p.56](https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf#page=56). Exact question, visually verified: determine the greatest lower bound of $D_{\pi/2}/D_0$. The source defines $D_\theta$ via the longest chord joining two rays of support with angle $\theta$, so $D_0$ is usual diameter and $D_{\pi/2}$ is the largest distance between points belonging to perpendicular supporting lines. Klee credits Green 1951/52; the historical narrative prints a lower bound $(\sqrt7-1)/3>1/2$ and then a conjectured lower bound $1/2$ with a counterexample, internally contradictory (likely missing radical in the latter). We make no claim about that ambiguous subsidiary statement; the precise sharp question is independent of it. Green's earlier original full text remains unavailable, despite verification of 1952 publication metadata and archive retrieval attempts. Grünbaum's 2010 commentary p.53 reports Santaló 1955 as only remotely related and no sharp result. The full 1955 primary source was independently checked, [Santaló, Sobre las cuerdas de una curva convexa](https://inmabb.criba.edu.ar/revuma/pdf/v17/p217-222.pdf), pp.217–222: §§2–4 deal with minimum curvature radius, mean isoptic chord versus perimeter/area/minimum width, and higher-dimensional analogue, not the sharp diameter ratio.

> In particular, determine the greatest lower bound of the quotient $D_{\pi/2}/D_0$.
> — Klee (1960), K19, p. 52.

## Theorem

Let $a_*\in(0,1)$ be the unique positive solution to $a_*=\cos a_*$, so $a_*\approx0.7390851332$. For every planar convex body $K$,
\[
\boxed{\frac{D_{\pi/2}(K)}{D_0(K)}\ge\frac{1}{2a_*}\approx0.6765120519.}
\]
Equality is attained by an explicit strictly convex, doubly axially symmetric body, whose support point has a curvature-radius density given on the first quadrant by $r(\theta)=2\sin\theta$ in a central range and zero on two endpoint ranges (four corners but no flat segments). In particular this is an actual minimum, as well as the greatest lower bound. If smooth everywhere positive curvature is imposed, it remains the infimum by smoothing. No uniqueness claim in the nonsymmetric class.

## 1. Definition, compactness and exact symmetrization

For a compact convex body write $F_K(u)=\{p\in K:u\cdot p=h_K(u)\}$ for its support face in unit direction $u$. Put
\[
D_\perp(K)=\max_{\substack{u,v\in S^1\\u\cdot v=0}}\max_{p\in F_K(u),\,q\in F_K(v)}|p-q|.
\]
This is $D_{\pi/2}$ above. The maximum exists by compactness, since the support-face relation has a closed graph (continuity of the support function). Both ordinary diameter and $D_\perp$ are invariant under Euclidean rigid motions and homogeneous under dilations. Both are Minkowski-subadditive: for $D_\perp$, in $F_{K+L}(u)=F_K(u)+F_L(u)$ decompose both endpoints separately in their respective faces, then use the triangle inequality. If $K_j\to K$ in Hausdorff distance, $\limsup D_\perp(K_j)\le D_\perp(K)$: take maximizing perpendicular normals and points, extract convergent subsequence in the bounded domains, and use uniform support-function convergence to keep the limit points in the indicated faces. Ordinary diameter is continuous.

Translate and rotate any diameter endpoints to $(a,0),(-a,0)$ where $2a=D_0(K)$. Let $\widetilde K$ be the Minkowski mean of the four images of $K$ under reflection in the two coordinate axes and their products. Each image contains both endpoints, so their Minkowski mean also contains both. The mean is invariant under both reflections, has ordinary diameter exactly $2a$ (subadditivity for the upper bound), and has $D_\perp(\widetilde K)\le D_\perp(K)$. Moreover its maximum horizontal coordinate is $a$, since a point with horizontal coordinate greater than $a$ would have distance greater than $2a$ from $(-a,0)$. Thus it is enough to prove, for every body invariant under both coordinate reflections, that its positive horizontal support number $a$ satisfies $a\le a_*D_\perp$.

It is enough initially to consider smooth strictly positive curvature bodies of this symmetry. To justify the reduction, convolve the support function on the angular circle by a smooth nonnegative even approximate identity (angular Minkowski rotation averaging, hence still a support function; coordinate reflections preserved by the even kernel) and add a vanishing positive-radius ball. The resulting smooth support functions converge uniformly to the original. Their tangent spherical Hessian $h+h''$ is nonnegative by convexity of the positively homogeneous support function and strictly positive after adding the ball. Their bodies are smooth and strictly convex, and horizontal support numbers converge to $a$. The stated upper semicontinuity of $D_\perp$ passes the needed lower bound to the limit. No assertion of full continuity of $D_\perp$ is required.

## 2. A two-control reduction on a quarter of the normal circle

Normalize a smooth doubly symmetric body by $D_\perp=1$. Then its support point for outer unit normal $u(\theta)=(\cos\theta,\sin\theta)$, $0\le\theta\le\pi/2$, is
\[
p(\theta)=(x(\theta),y(\theta))=h(\theta)u(\theta)+h'(\theta)u'(\theta).
\]
Its derivative is $r(\theta)(-\sin\theta,\cos\theta)$ with $r=h+h''>0$. By reflection symmetry, $p(0)=(a,0)$, $p(\pi/2)=(0,b)$ for positive $a,b$. Hence
\[
a=\int_0^{\pi/2} r(t)\sin t\,dt.
\]
Let $T=\pi/4,\ \bar\theta=\pi/2-\theta$ for $0\le\theta\le T$, and define
\[
 w(\theta)=(x(\theta)+x(\bar\theta),~y(\theta)-y(\bar\theta)).
\]
It is the difference of the support points for normals $\theta$ and $\theta+\pi/2$ by the reflection in the vertical axis. Thus $|w|\le1$. In particular $w(0)=(a,-b)$, $a^2+b^2\le1$, and $w_y(T)=0$. With
\[
t_1(\theta)=(-\sin\theta,\cos\theta),
\quad t_2(\theta)=(\cos\theta,\sin\theta),
\]
differentiation gives
\[
w'=r(\theta)t_1(\theta)+r(\bar\theta)t_2(\theta).
\]
The two coefficients are nonnegative. Put $e(\theta)=(\cos2\theta,\sin2\theta)$ and $\ell(\theta)=(\sin2\theta,-\cos2\theta)$. Folding the integral for $a$ gives
\[
\begin{aligned}
a&=\int_0^T[r(\theta)\sin\theta+r(\bar\theta)\cos\theta]\,d\theta\\
 &=\int_0^T e(\theta)\cdot w'(\theta)\,d\theta\\
 &= -a+2\int_0^T \ell(\theta)\cdot w(\theta)\,d\theta .
\end{aligned}
\]
The last step uses $e(T)=(0,1)$ and $w_y(T)=0$, $e(0)=(1,0)$ and $w_x(0)=a$, and $e'=-2\ell$. We obtain the exact identity
\[
a=\int_0^T\ell\cdot w.
\tag{1}
\]

## 3. Sharp dual certificate

Define
\[
c=\frac{\pi/2-a_*}{2}\in(0,T),\quad b_*=\cos2c,\quad w_*=(a_*,-b_*).
\]
Since $a_*=\cos a_*=\sin2c$, it follows that $|w_*|=1$ and $2(T-c)=a_*$. For $0\le\theta\le c$ define the explicit functions
\[
k(\theta)=\frac{\sin^2(c-\theta)}{\sin(2c-\theta)},\qquad
\lambda(\theta)=\frac{\sin^2c}{\sin^2(2c-\theta)},\qquad
p_d(\theta)=k(\theta)t_1(\theta).
\]
They are nonnegative scalar coefficients (denominators positive); $p_d(c)=0$. The key identity is
\[
p_d'=\ell-\lambda w_*.
\tag{2}
\]
Here is a short check: $t_1'=-t_2$, $\ell=-\cos\theta\,t_1+\sin\theta\,t_2$ and $w_*=-\cos(2c-\theta)t_1+\sin(2c-\theta)t_2$. The scalar identities
\[
k+\sin\theta=\frac{\sin^2c}{\sin(2c-\theta)},\qquad
k'-k\cot(2c-\theta)=\frac{\sin(2\theta-2c)}{\sin(2c-\theta)}
\]
follow by product-to-sum and differentiation of $k\sin(2c-\theta)=\sin^2(c-\theta)$. They give both components in (2). Also $p_d\cdot w'=k r(\theta)\ge0$ since $t_1,t_2$ are orthonormal.

Integrate (2) against $w$. Cauchy-Schwarz, $|w|\le1$, and integration by parts imply
\[
\int_0^c \ell\cdot w
 = [p_d\cdot w]_0^c-\int_0^c p_d\cdot w'+\int_0^c\lambda w_*\cdot w
 \le k(0)b+\int_0^c\lambda.
\tag{3}
\]
For the constant control $w=w_*$ on this interval, equality holds in (3) and the left side equals
\[
\int_0^c (a_*\sin2\theta+b_*\cos2\theta)\,d\theta
=\frac{a_*}{2}(1-b_*)+\frac{b_*}{2}a_*=\frac{a_*}{2}.
\]
Thus (3) is exactly bounded by $a_*/2+k(0)(b-b_*)$. On $[c,T]$ use simply $\ell\cdot w\le1$. Combining (1) with $T-c=a_*/2$ yields
\[
a\le a_*+k(0)(b-b_*).
\tag{4}
\]
If $a>a_*$, then $b\le\sqrt{1-a^2}<\sqrt{1-a_*^2}=b_*$, in contradiction with (4), since $k(0)=\sin^2c/\sin2c>0$. Therefore $a\le a_*$. Undo normalization to prove $a\le a_*D_\perp$, and apply §1 to obtain the desired inequality for all bodies.

Notice the sharpness of the dual mechanism: the constant initial part is enforced through the nonnegative directional control and one active support inequality $w_*\cdot w\le1$; the later part uses the rotating unit-circle support inequality $\ell\cdot w\le1$.

## 4. Explicit extremizer and all perpendicular normals

Define the nonnegative quarter-angle radius density
\[
r(\theta)=\begin{cases}
2\sin\theta,&c\le\theta\le\pi/2-c,\\
0,&\text{otherwise},
\end{cases}
\qquad 0\le\theta\le\pi/2.
\]
Start at $p(0)=(a_*,0)$, integrate $p'=r(\theta)(-\sin\theta,\cos\theta)$, and reflect the resulting path in the coordinate axes to form a closed path on the full angle circle. For $0\le\theta\le c$ the support point is the initial vertex. For the middle interval, integration gives
\[
 x(\theta)=\frac{a_*}{2}-\theta+c+\frac{\sin2\theta}{2},\qquad
 y(\theta)=\frac{b_*-\cos2\theta}{2}.
\tag{5}
\]
At $\theta=\pi/2-c$ the first coordinate equals $a_*+2c-\pi/2=0$, and the second is $b_*$. The path is constant at $(0,b_*)$ until $\pi/2$. Reflections give the other quarters and the two other axis vertices. The full density is nonnegative, periodic with period $\pi$, and the tangent differential formula holds by symmetry almost everywhere.

This is the support curve of a strictly convex body, not merely a formal parameterization. Indeed, for any angles $\theta,\varphi$ with $\theta\le\varphi\le\theta+\pi$, the difference $p(\varphi)-p(\theta)$ has scalar product with $u(\theta)$ equal to $\int_\theta^\varphi r(t)\sin(\theta-t)\,dt\le0$. For $\varphi$ lying in the preceding semicircle, integrate backwards and obtain the same sign. Hence every $p(\theta)$ supports the convex hull of all path points with normal $u(\theta)$. If equality occurs, the integrand forces $r=0$ almost everywhere on the considered angular interval, so $p(\varphi)=p(\theta)$. Thus each support face of the convex hull is a singleton. The hull has nonempty interior by its four axis vertices; every boundary point belongs to some support face and therefore the path describes the complete strictly convex boundary. It has corners where the normal interval maps to an axis vertex.

For $0\le\theta\le T$, direct substitution in (5) gives the above $w(\theta)=w_*$ for $0\le\theta\le c$, and $w(\theta)=\ell(\theta)$ for $c\le\theta\le T$. Thus the distance between support points at $\theta$ and $\theta+\pi/2$ is exactly one on this range. The other perpendicular chord at $\theta-\pi/2$ has difference
\[
 z(\theta)=(x(\theta)-x(\bar\theta),~y(\theta)+y(\bar\theta)).
\]
In every range $y(\theta)+y(\bar\theta)=b_*$ and $|x(\theta)-x(\bar\theta)|\le a_*$, since $x$ decreases from $a_*$ to zero. Consequently $|z|\le\sqrt{a_*^2+b_*^2}=1$. By coordinate reflections and replacement of $\theta$ by $\bar\theta$, these cases account for every perpendicular-normal pair on the full angle circle. Therefore $D_\perp=1$ exactly. The axis vertices show $D_0\ge2a_*$, while the proved universal bound gives $D_0\le2a_*D_\perp=2a_*$. Equality holds.

## Related Work and scope

Klee's exact 1960 printed problem p.52 is visually verified. Green's original 1951/52 papers are cited there and by Santaló 1955 and Jéronimo-Castro–Yee-Romero's paper *An inequality for the length of isoptic chords of convex bodies* (author manuscript 14 August 2018), whose main theorem deals with minimum-width ratios, not the largest-isoptic-chord/diameter greatest lower bound. The latter explicitly refers to Green's diameter or width inequalities as prior. Santaló 1955 full exact primary verified distinct. The 2010 Grünbaum commentary specifically states he did not locate another directly relevant sharp result. Targeted external exact constant/terminology/aiXiv/Zenodo searches produced no later sharp answer; modern benchmark BuddenBench K19 lists cannot_formalize (not an independent solution or proof). Actual MathNotSlop current README blob 2c14a990adc566babffdb47d79c22ca2f166d474 (825810 characters) zero exact case title, K19 and angular/isoptic chord terms. The independent archive refresh is recorded below. Do not mix with width-normalized inequalities, general angular parameter, constant angular width, or Green's separate set-family problem.

**AI Usage:** OpenAI Dot derived the Minkowski symmetrization, control reduction, sharp dual and extremizing support curve. A discretized linear optimization of curvature masses was used as a diagnostic to discover the constant/active ranges, but all final inequalities and equality checks above are exact analytic proofs. No numerical certificate, human verification or Lean proof asserted. 

**AI Reviewers:** A separate coordinating OpenAI Dot agent independently reviewed the sharp dual identity, folding, Minkowski symmetrization, upper semicontinuity, full normal-pair equality and convex extremizer; PASS, 26 December 2026.

Independent archive refresh: complete official LTS92,726 rows at16:08:14Z zero exact; direct EulerSolve688261 chars/Luminary307097/TrueTuring119211 zero exact; ProbXiv angular diameter1 unrelated and Green chords0 (no exact comment threads). Jéronimo-Castro–Yee-Romero final Aequationes Mathematicae DOI10.1007/s00010-018-0611-2 (online2018/issue2019) and 2016 earlier π/3 minimum-width result DOI10.4169/amer.math.monthly.123.8.817; distinct scope.

Green priority supplement: the 2018/19 Jéronimo-Castro–Yee-Romero author manuscript is verified to have only minimum-width and arc/perimeter bounds; the 2016 paper is minimum-width only. The 1952 Green full text is inaccessible; do not make a stronger absolute priority claim.
