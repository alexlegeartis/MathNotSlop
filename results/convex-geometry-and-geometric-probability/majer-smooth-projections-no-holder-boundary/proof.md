# Smooth positively curved projections do not force Hölder boundary regularity (2012)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## Abstract

In every dimension $d\ge3$ there exists a convex body whose projections onto all proper subspaces of dimension at least two have $C^\infty$ boundaries with positive principal curvatures, but whose own $C^1$ boundary is not locally $C^{1,\alpha}$ near a certain point for any $\alpha>0$. This gives the sharp reverse regularity conclusion for the question posed by Pietro Majer in 2012. The support function is constructed using small disjoint convex patches near a moment curve, invisible sufficiently close to their limit point in each fixed proper subspace.

## Original question
On 26 November 2012, Bati [Bati (2012), with Majer's answer](https://mathoverflow.net/questions/114540/can-you-see-smoothness-of-the-boundary-of-a-convex-body-from-its-shadow/114550) asked whether smoothness of a convex body in $\mathbb R^d$, $d\ge3$, is equivalent to smoothness of all its hyperplane projections. Pietro Majer answered the $C^1$ question affirmatively, even for plane projections. Brian Rushton cited Kiselman's counterexamples to the higher-regularity implication from a body to a projection. Majer then asked the reverse question [Majer (2012)](https://mathoverflow.net/questions/114540/can-you-see-smoothness-of-the-boundary-of-a-convex-body-from-its-shadow/114543#comment293512_114543): *if all plane projections of $K$ have a boundary of class $C^r$, how smooth is $\partial K$?*

We prove that the known $C^1$ conclusion cannot be improved to even a positive Hölder exponent for its first derivative, although all proper projections may be infinitely smooth and positively curved.

**Theorem.**
For every $d\ge3$ there is a convex body $K\subset\mathbb R^d$ with $C^1$ boundary such that every orthogonal projection onto a proper linear subspace of dimension at least two has $C^\infty$ boundary and strictly positive principal curvatures. Nevertheless, there is a point of $\partial K$ at which no neighborhood of the boundary is of class $C^{1,\alpha}$ for any fixed $0<\alpha\le1$.


For completeness, Majer's positive implication [Bati (2012), with Majer's answer](https://mathoverflow.net/questions/114540/can-you-see-smoothness-of-the-boundary-of-a-convex-body-from-its-shadow/114550) follows from supporting normals. If $x\in\partial K$ admits two distinct outer unit normals $u,v$, they cannot be antipodal because $K$ has interior. Their span is a plane $L$, and the projection of $x$ onto $L$ has two distinct supporting directions for the projected body. Thus $C^1$ smoothness of every plane projection implies a unique supporting hyperplane at each boundary point of $K$. Locally a convex-body boundary is the graph of a convex or concave function in suitable coordinates. Uniqueness of supporting hyperplanes makes the graph function differentiable, and differentiable convex functions on open domains have continuous gradients (by local boundedness and the closed graph property of their subdifferentials). Hence $\partial K$ is $C^1$.

## A support function with sparse patches
Write $d=m+1$, $m\ge2$, and points in $\mathbb R^d$ as $(z,s)$ with $z\in\mathbb R^m$. Set $e=(0,1)$, $q(x)=1+|x|^2/2$, and $b(x)=\sqrt{1+|x|^2}$. Choose a smooth radial cutoff $\eta_a$ which equals one on $|x|\le a$, vanishes on $|x|\ge2a$, and takes values in $[0,1]$. By scaling a fixed cutoff, its first and second derivatives are bounded by $C/a$ and $C/a^2$. Define
$$
 f_0=b+\eta_a(q-b).
$$
Since $q-b=O(|x|^4)$ with first and second derivatives $O(|x|^3)$ and $O(|x|^2)$, the Hessian perturbation on $|x|\le2a$ is $O(a^2)$. For sufficiently small fixed $a>0$, $D^2f_0$ is positive definite there; outside this region $f_0=b$ and $D^2b$ is positive definite. Also $f_0=q$ on $|x|\le a$ and $f_0\ge b$.

Put $t_n=2^{-n}$ and, for $n$ sufficiently large, define
$$
 p_n=(t_n,t_n^2,\ldots,t_n^m),\qquad
 \rho_n=t_n^{m+2}/100,\qquad
 \delta_n=\exp(-1/\rho_n).
$$
The closed balls $\overline B(p_n,\rho_n)$ are pairwise disjoint (their first-coordinate intervals are disjoint), are contained in $|x|<a$, and avoid the origin. Their only possible accumulation point is zero.

For every fixed proper linear subspace $V\subset\mathbb R^m$, choose a nonzero linear functional $\ell$ vanishing on $V$. Then $\ell(p_n)$ is a nonzero polynomial in $t_n$ with leading monomial $ct_n^j$, $1\le j\le m$, $c\ne0$. For large $n$,
$$
 \operatorname{dist}(p_n,V)\ge
 \frac{|\ell(p_n)|}{\|\ell\|}\ge c_V t_n^j
 \ge c_V t_n^m.
$$
Thus $\rho_n/\operatorname{dist}(p_n,V)\to0$. In particular $V$ misses all sufficiently late balls. The finitely many remaining balls avoid zero, so some neighborhood of zero in $V$ misses every ball.

Choose a smooth nondecreasing function $\chi:[0,\infty)\to[0,1]$, zero on $[0,1/2]$ and one on $[3/4,\infty)$. Set
$$
 \phi(r)=
 \begin{cases}
 1/2-\displaystyle\int_r^1 t\chi(t)\,dt,&0\le r\le1,\\
 r^2/2,&r\ge1.
 \end{cases}
$$
It is constant near zero and agrees with $r^2/2$ for $r\ge3/4$. We have $\phi'=r\chi$, $\phi''=\chi+r\chi'\ge0$, and $\phi(r)\ge r^2/2$. Consequently $y\mapsto\phi(|y|)$ is smooth and convex: its radial and tangential Hessian eigenvalues away from zero are $\phi''$ and $\phi'/r$, and it is constant near zero. For $0<\delta<1$ let
$$
 \phi_\delta(r)=\delta r^2/2+(1-\delta)\phi(r).
$$
The radial function $y\mapsto\phi_\delta(|y|)$ has Hessian at least $\delta I$, equal to $\delta I$ for $|y|\le1/2$, and agrees with $|y|^2/2$ for $|y|\ge3/4$. Its departure in value and first derivative from the quadratic on the unit ball is bounded uniformly in $\delta$.

Define $f=f_0$ outside the balls, and inside them set
$$
 f(p_n+u)=q(p_n)+p_n\cdot u+
 \rho_n^2\phi_{\delta_n}(|u|/\rho_n).
$$
The agreement with the quadratic on $|u|\ge3\rho_n/4$ makes the gluing smooth near each ball boundary. The Hessian is positive definite away from zero, at least $\delta_n I$ on each ball and exactly $\delta_n I$ on its inner half. The value and gradient perturbations relative to $f_0$ on the $n$th ball are respectively $O(\rho_n^2)$ and $O(\rho_n)$, independently of $n$. Because $\rho_n=o(|p_n|)$, points $x$ of these balls have $|x|$ comparable to $|p_n|$. Hence near zero, $f(x)=1+O(|x|^2)$ and $\nabla f(x)\to0$. Off the balls near zero we have $f=q$. Thus $f(0)=1$ makes $f$ a $C^1$ function on $\mathbb R^m$. It is convex: on lines avoiding zero, its second derivative is nonnegative, and on lines through zero the first derivative is continuous and nondecreasing on either side, hence on the entire line. Finally $f\ge f_0\ge b$.

## The body and its projections
Define the positively homogeneous function
$$
 h(z,s)=
 \begin{cases}
 s f(z/s),&s>0,\\
 |(z,s)|,&s\le0 .
 \end{cases}
$$
It is continuous, $C^1$ off zero, and smooth away from the positive ray through $e$ and zero. Indeed it equals the Euclidean norm outside the northern cone $|z/s|<2a$, so it glues smoothly near every nonzero point of the equator. Also $h(z,s)\ge|(z,s)|$.

At the smooth points with $s>0$ the perspective Hessian identity reads
$$
 D^2h(z,s)[(v,w),(v,w)]
 =s^{-1}(v-xw)^T D^2f(x)(v-xw),
 \qquad x=z/s.
$$
This follows by differentiating $s f(z/s)$ twice along $(z,s)+t(v,w)$. The right side is strictly positive in every nonradial direction, since $D^2f(x)$ is positive definite. Away from the northern cone the same conclusion holds for the norm. Any line not through zero meets the exceptional positive ray in at most one point. Convexity of $h$ along such lines follows from the nonnegative second derivative on the smooth portions and the continuous first derivative at a possible crossing. Along a line through zero, positive homogeneity gives two linear rays with slopes $-h(-v)$ and $h(v)$, in increasing order since $h(v)+h(-v)>0$ for $v\ne0$. Hence $h$ is convex everywhere.

Let
$$
 K=\{y\in\mathbb R^d:y\cdot u\le h(u)\ \text{for all }u\in\mathbb R^d\}.
$$
It contains the unit ball, and is bounded since $h$ is bounded on the unit sphere; it is closed and convex. Its support function is $h$: for each nonzero $u$, convexity and Euler's homogeneous identity give
$$
 h(v)\ge h(u)+\nabla h(u)\cdot(v-u)=\nabla h(u)\cdot v
$$
for all $v$, so $\nabla h(u)\in K$ and attains $h(u)$. The support point for each nonzero $u$ is unique since $h$ is differentiable there.

Fix a proper linear subspace $L$ of dimension $2\le k<d$. The projected body $P_LK$ has support function $h|_L$ and contains a ball in $L$. If $e\notin L$, its unit sphere misses the exceptional ray, so $h|_L$ is smooth off zero and has positive tangential Hessian. If $e\in L$, write $L=V\times\mathbb R$ with $V\subsetneq\mathbb R^m$. By the sparse-ball property, $f|_V=q|_V$ in a neighborhood of zero. Therefore $h|_L$ is smooth near $e$ and has positive tangential Hessian there by the perspective identity for $q|_V$. Everywhere else on its sphere it inherits these properties from $h$.

Recall the usual support-function criterion for positive curvature [Schneider (1993)](https://doi.org/10.1017/CBO9780511526282) (Section 2.5). To see it directly, for a full-dimensional body with a smooth support $H$ off zero and positive Hessian on the tangent space to its unit sphere, the map $u\mapsto\nabla H(u)$ is onto its boundary, by the supporting-hyperplane theorem. If two distinct unit vectors had the same image, $H$ would agree with that linear support on the segment joining them. A noncollinear segment contradicts positivity in nonradial directions, and antipodal normals at one point are impossible for a body with interior. The differential on $u^\perp$ is the positive definite $D^2H(u)|_{u^\perp}$, with image in $u^\perp$ by homogeneity. The map is thus a smooth embedding of the compact sphere and is the inverse of the Gauss map. The eigenvalues of its differential are the positive principal radii, reciprocals of the principal curvatures. Applying this argument in $L$ shows that every proper projection under consideration is infinitely smooth with strictly positive principal curvatures. In particular, Majer's $C^1$ criterion above implies that $\partial K$ is $C^1$.

## Failure of every positive Hölder exponent
For the unit normal $u(x)=(x,1)/\sqrt{1+|x|^2}$ the corresponding support point of $K$ is
$$
 X(x)=(\nabla f(x),\, f(x)-x\cdot\nabla f(x)).
$$
This is obtained by differentiating the perspective formula at $(x,1)$ and using homogeneity. The normal is unique because $\partial K$ is $C^1$.

Put $w_n=(\rho_n/4)e_1$ in $\mathbb R^m$ and $x_n^\pm=p_n\pm w_n$. Throughout the flat core,
$$
 f(p_n+u)=q(p_n)+p_n\cdot u+
 \delta_n|u|^2/2+C_n,
$$
where $C_n=\rho_n^2(1-\delta_n)\phi(0)$. Hence $\nabla f(x_n^\pm)=p_n\pm\delta_n w_n$, and the difference of the support points is exactly
$$
 X(x_n^+)-X(x_n^-)
 =(2\delta_n w_n,\,-2\delta_n p_n\cdot w_n).
$$
In particular these distinct points have distance at most $C\delta_n\rho_n$ and both tend to $X(0)=(0,1)$. Their normals satisfy
$$
 |u(x_n^+)-u(x_n^-)|\ge c\rho_n,
$$
because the inverse chart $u\mapsto u'/u_d$ is Lipschitz on the portion $u_d\ge1/2$ of the sphere, containing all these normals for large $n$.

If the boundary were $C^{1,\alpha}$ in a neighborhood of $X(0)$, its normal would be $\alpha$-Hölder there with respect to ambient distance, by the local graph formula for the unit normal and the Lipschitz base projection (cf. [Cappello (2026)](https://arxiv.org/abs/2610.36238) (Proposition 2.7)). But
$$
 \frac{|u(x_n^+)-u(x_n^-)|}
 {|X(x_n^+)-X(x_n^-)|^\alpha}
 \ge c C^{-\alpha}\rho_n^{1-\alpha}
 \exp(\alpha/\rho_n)\longrightarrow\infty
$$
for every fixed $\alpha>0$. This proves the claimed local obstruction and completes the theorem.

## Related results and scope
Kiselman's works [Kiselman (1986, JLMS)](https://doi.org/10.1112/jlms/s2-33.1.101), [Kiselman (1986, Serdica)](https://www.math.bas.bg/serdica/1986/1986-189-195.pdf), [Kiselman (1992)](https://doi.org/10.2996/kmj/1138039654) study the forward regularity of shadows, Minkowski sums, and related operations. In particular, Theorems 2.1 and 3.4 of the Serdica paper [Kiselman (1986, Serdica)](https://www.math.bas.bg/serdica/1986/1986-189-195.pdf) establish forward $C^1$ regularity and a counterexample to the forward $C^2$ conclusion for a $C^\infty$ body. Theorem 6.3 of [Kiselman (1992)](https://doi.org/10.2996/kmj/1138039654) assumes regularity of the original set and estimates its projection. The full Serdica version and bibliographic record of the same-title London Mathematical Society article were consulted, not the full London version. Indrei and Nurbekyan [Indrei and Nurbekyan (2016)](https://arxiv.org/abs/1311.5865) discuss these results and subsequent work of Sedykh and Bogaevsky in the forward direction, and investigate distinct notions of shadows and nonlinear projections. Cappello [Cappello (2026)](https://arxiv.org/abs/2610.36238) gives an intrinsic approximate inner-ball characterization of $C^{1,\alpha}$ regularity, not a converse theorem for all orthogonal projections.

The present construction uses classical support functions, convexity of perspectives and inverse Gauss maps. Its essential feature is the concentration of very small positive Hessians in balls that every fixed proper subspace eventually misses. This permits smooth positively curved shadows together with arbitrarily poor local regularity of the normal in the full dimension.

If $r=0$ is included, a polytope shows that no differentiability follows from continuous projected boundaries. For each integer $r\ge1$, and also for $r=\infty$, the example shows that the previously known $C^1$ conclusion is sharp in the integer and Hölder scales. The assertions concern individual projections, without uniform estimates over the Grassmannian. We address only Majer's reverse question; the already known $C^1$ equivalence and the forward counterexamples are not new results.

## AI Usage

OpenAI Dot developed the construction, proof, and exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original question, mathematical proof, and related literature.
