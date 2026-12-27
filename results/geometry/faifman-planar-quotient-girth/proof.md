# Sharp Lower Bound for the Quotient Girth of a Normed Plane (2011)

[Faifman, 2011, Remark 2.7](https://arxiv.org/pdf/1111.5100v1#page=7) conjectures the sharp interval \(8\log 2\le g_q\le2\pi\) for normed planes, with the square and circle as respective equality cases. The published 2012 version, p. 208, Remark 2.8, already credits Bernig's upper bound. We establish the residual sharp lower bound and all equality cases.


**Theorem.** For every real two-dimensional normed space with centrally symmetric convex unit ball K,
\[
g_q(K)\ge8\log2,
\]
with equality if and only if K is a parallelogram. Together with Bernig's known upper inequality and equality, this completes the planar original conjecture. (All logarithms natural.)

## 1. Quotient length and maximal determinant basis

By definition the norm in the tangent quotient at boundary point x is the norm on \(V/\mathbb{R}x\). In two dimensions its norm on a tangent vector y is
\[
\inf_{\lambda\in\mathbb R}\|y+\lambda x\|_K
  =\frac{|\det(x,y)|}{\max_{w\in K}|\det(x,w)|}.
\]
Indeed the quotient is one-dimensional and the functional \(w\mapsto\det(x,w)\) descends to it, taking its maximum absolute value over its closed unit ball. Central symmetry makes the denominator \(\max_{w\in K}\det(x,w)\). The quotient girth in the plane is the full quotient boundary length: the centrally symmetric one-dimensional boundary is a circle with equal-length complementary arcs between antipodes, so the minimum antipodal path length is half its circumference (Faifman Remark1.4 gives the equivalent definition). Thus
\[
g_q(K)=\int_{\partial K}\frac{\det(x,dx)}{\max_{w\in K}\det(x,w)}
\tag{1}
\]
with counterclockwise orientation. No differentiability is necessary: the radial graph of a compact convex body containing 0 is Lipschitz on the unit circle, and the formula holds a.e. Alternatively write \(x=r(\theta)u(\theta)\) to obtain the continuous radial integrand \(r(\theta)/h_K(Ju(\theta))\) where J rotates 90 degrees; this extends from smooth bodies uniformly under radial convergence, agreeing with the source quotient-girth continuity (v2 Lemma 1.5, Corollary 2.8). Bernig's radial-topology extension gives the same formula.

The functional is linearly invariant (both determinant factors undergo the same change; equivalently the linear isometry preserves quotient norms). Choose a pair in K attaining maximum absolute determinant, positive after ordering; this maximum is positive by interior. In the corresponding linear coordinates the pair is \(e_1,e_2\). Replacing either member by any other point of K shows \(|x_1|,|x_2|\le1\) for all x in K. By symmetry and convexity
\[
\operatorname{conv}\{\pm e_1,\pm e_2\}\subseteq K\subseteq[-1,1]^2,\qquad
\max_{x,y\in K}|\det(x,y)|=1.
\tag{2}
\]
The determinant maximum is used again only in the equality classification.

Write the first-quadrant boundary as \(x(t)=R_A(t)(1-t,t)\) for \(0\le t\le1\), and the counterclockwise second-quadrant boundary as \(x(t)=R_B(t)(-t,1-t)\). Thus \(R_A,R_B\) are continuous Lipschitz radial factors on these segment directions, with endpoint values 1, all at least 1, and each at most 2. Let
\[
1+a=\max R_A,\quad 1+b=\max R_B,\quad 0\le a,b\le1,\qquad
M(t)=\max(t,1-t),\quad m(t)=\min(t,1-t).
\]
For \(x=R_A(t)(1-t,t)\), the determinant objective on y attains its maximum in the second quadrant: for outside-second-quadrant y, (2) bounds the objective by \(R_A(t)(1-t)\) or \(R_A(t)t\) (or 0), already attained at second-quadrant endpoints. In that quadrant write y=(-p,q), p,q≥0, p,q≤1, p+q≤1+b. Maximizing the nonnegative linear form \(t p+(1-t)q\) under these constraints gives \(M(t)+b m(t)\): put coefficient M on a coordinate at most1, bound via \(m(p+q)+(M-m)\max(p,q)\le m(1+b)+(M-m)\). Hence
\[
\max_{y\in K}\det(x,y)\le R_A(t)[M(t)+bm(t)].
\]
Also \(\det(x,x')=R_A(t)^2\) a.e. The second quadrant has the same argument with A,B exchanged, using symmetry for the third quadrant. Therefore, by (1),
\[
g_q(K)\ge2\left(\int_0^1\frac{R_A(t)}{M(t)+b m(t)}dt+
\int_0^1\frac{R_B(t)}{M(t)+a m(t)}dt\right).
\tag{3}
\]

## 2. Sharp reduction to two scalar parameters

The reciprocal \(R_A(t)^{-1}=\|(1-t,t)\|_K\) is convex in t. If its minimum \(1/(1+a)\) is attained at t0∈(0,1), convex interpolation from t0 to endpoints gives
\[
R_A(t)\ge[1-\lambda T_{t_0}(t)]^{-1},\quad
\lambda=\frac{a}{1+a},\quad
T_{t_0}(t)=
\begin{cases}t/t_0,&t\le t_0,\\(1-t)/(1-t_0),&t\ge t_0.\end{cases}
\]
If a=0, R_A≡1 and the same inequality trivially holds. Define endpoint versions \(T_0=1-t,T_1=t\).

The weight \(W_b(t)=[M(t)+bm(t)]^{-1}\) is nonnegative, symmetric about 1/2, and nondecreasing on [0,1/2]. For a fixed 0<u<1, the superlevel of the tent is \(\{T_{t_0}>u\}=(u t_0,1-u+u t_0)\), an interval of length \(1-u\). The integral of W_b over an interval of fixed length inside [0,1] is minimized at either endpoint interval. To see it, differentiating the sliding interval integral with respect to its left endpoint gives W_b(right)-W_b(left), nonnegative until the interval midpoint reaches 1/2 by symmetry and monotonicity, then nonpositive. This proves the claimed minimum, also when the weight is constant. By the layer-cake representation \((1-\lambda T)^{-1}=1+\int_0^1 \lambda(1-\lambda u)^{-2}\mathbf 1_{\{T>u\}}du\) and Tonelli, the integral of the convex-gauge lower bound is minimized when t0 is an endpoint. Choosing T_0 yields
\[
\int_0^1\frac{R_A(t)}{M(t)+bm(t)}dt\ge I(a,b),\qquad
I(a,b)=\int_0^1\frac{1+a}{(1+at)[M(t)+bm(t)]}dt.
\tag{4}
\]
The analogous bound holds for B. It suffices to prove
\[
J(a,b):=I(a,b)+I(b,a)\ge4\log2,\quad 0\le a,b\le1,
\tag{5}
\]
with equality only when (a,b)=(0,0) or (1,1). We give a wholly analytic proof.

## 3. Diagonal minimum of J at a fixed sum

Put \(F_a(t)=(1+a)/(1+at)\). Then
\[
F'_a=\frac{1-t}{(1+at)^2},\quad F''_a=-\frac{2t(1-t)}{(1+at)^3},
\quad W'_a=-\frac{m}{(M+am)^2},\quad W''_a=\frac{2m^2}{(M+am)^3},
\]
where the parameter is differentiated, t fixed. Differentiation under the integral is justified by denominators bounded below by \(1/2\) uniformly on the compact parameter square. In particular \(J_{ab}=\int(F'_aW'_b+F'_bW'_a)dt<0\).

For a fixed a the integrand of \(J_{aa}=\int(F''_a W_b+F_b W''_a)dt\) is nondecreasing in b: the negative term increases as W_b decreases, and the nonnegative term increases as F_b increases. Thus
\[
\frac12 J_{aa}(a,b)\ge\frac12 J_{aa}(a,0)
=\int_0^1\left[\frac{m(t)^2}{(M(t)+a m(t))^3}-\frac{m(t)}{(1+at)^3}\right]dt.
\]
Using symmetry for the first term and the substitution \(u=t/(1-t)\) on [0,1/2], this becomes
\[
\int_0^1\frac{D(u)}{(1+a u)^3}du,\qquad
D(u)=\frac{2u^2}{1+u}-\min(u,1-u).
\tag{6}
\]
D≤0 for u≤1/√3 and D≥0 for u≥1/√3: on u≤1/2 the numerator for D is u(u−1), and on u≥1/2 it is 3u²−1, both over 1+u.

At a=1 the original two integrals in (6) are equal to 1/12 (first is \(2\int_0^{1/2}t^2dt\); second splits into \(\int_0^{1/2}t/(1+t)^3dt=1/18\) and \(\int_{1/2}^{1}(1-t)/(1+t)^3dt=1/36\)). Thus \(\int D(u)(1+u)^{-3}du=0\). For any a≤1 the factor \(L_a(u)=((1+u)/(1+a u))^3\) is nondecreasing in u. Subtract its value at the single sign change u=1/√3 inside the integral, using the zero identity. The integrand of \(D(u)[L_a(u)-L_a(1/\sqrt3)]/(1+u)^3\) is nonnegative everywhere. Hence \(J_{aa}\ge0\), and by symmetry \(J_{bb}\ge0\).

Along a line of fixed a+b the second derivative in direction (1,−1) is \(J_{aa}+J_{bb}-2J_{ab}>0\). The permitted segment is symmetric in a,b and J is symmetric; the minimum occurs uniquely at its midpoint. Consequently
\[
J(a,b)\ge 2 I(k,k),\quad k=(a+b)/2,
\]
strict if a≠b.

## 4. Strict concavity of the diagonal integral

Let u=1+a∈[1,2], reserving t as the integration variable. Splitting \(I(a,a)\) into halves and substituting 1−t in its second half gives
\[
I(a,a)=\int_0^{1/2}\frac{1+a}{1-(1-a)t}
  \left[\frac1{1+at}+\frac1{1+a(1-t)}\right]dt
  =u\log(1+1/u)+\int_0^{1/2}\frac{dt}{d(u,t)},
\tag{7}
\]
where \(d(u,t)=(1-t+t/u)(1-2t+u t)\). For the first equality in the last expression, integrate the first summand by partial fractions, using \(a+(1-a)=1\) (valid by continuity at endpoints). The first term has second u-derivative exactly \(-1/[u(u+1)^2]\).

For the second term,
\[
d_u=t(1-t)-\frac{t(1-2t)}{u^2}\ge t^2,\quad
d_{uu}=\frac{2t(1-2t)}{u^3}\ge0.
\]
Furthermore direct expansion proves
\[
d-(u+1)d_u=(1-2t)^2+t(1-2t)(2/u+1/u^2)\ge0,
\]
so \(d_u/d\le1/(u+1)\). For \(0<t\le1/2\), the logarithmic derivative of the positive function
\[
P(u,t)=2u(u+1)^2d_u^2/d^3
\]
is
\[
\frac{1}{u}+\frac{2}{u+1}+\frac{2d_{uu}}{d_u}-\frac{3d_u}{d}
\ge \frac1u-\frac1{u+1}>0.
\]
At t=0 P=0. Thus the integral of P is bounded by its value at u=2. At u=2, \(d=1-t/2\), \(d_u=t(3-2t)/4\). Substituting \(y=1-t/2\),
\[
\int_0^{1/2}P(2,t)dt
=18\int_{3/4}^{1}\frac{(1-y)^2(4y-1)^2}{y^3}dy
=594\log(4/3)-170<89/90<1.
\]
The exact integral can be verified by expanding the integrand as \(16y-40+33/y-10/y^2+1/y^3\). The rational bound follows from the strict 5-term alternating Taylor upper bound \(\log(4/3)<1/3-1/18+1/81-1/324+1/1215=1399/4860\), whose substitution gives exactly 89/90. No finite computation or numerical certificate is needed.

Now
\[
\frac{d^2}{du^2}\int_0^{1/2}\frac{dt}{d}
=\int_0^{1/2}(2d_u^2/d^3-d_{uu}/d^2)dt
\le \frac{89/90}{u(u+1)^2}.
\]
Together with the first term of (7), this proves \(d^2I(a,a)/da^2\le-1/[90u(u+1)^2]<0\). Thus the diagonal is strictly concave. Both endpoint values coincide:
\[
I(0,0)=\int_0^1 \frac{dt}{M(t)}=2\log2,\qquad
I(1,1)=\int_0^1\frac{2dt}{1+t}=2\log2.
\]
Consequently \(I(a,a)\ge2\log2\), strictly for 0<a<1. The conclusion (5), including equality only at (0,0) and (1,1), follows from the strict fixed-sum midpoint minimization proved above.

## 5. Equality, full planar scope

Combining (3), (4), and (5) gives \(g_q(K)\ge2J(a,b)\ge8\log2\). If equality holds then (a,b)=(0,0) or (1,1). The latter is impossible for our maximal determinant basis: \(R_A=2\) can be attained only at t=1/2 by the coordinate constraints (2), hence (1,1)∈K; analogously (-1,1)∈K from R_B=2, and their determinant equals2, contradicting (2). Therefore a=b=0. Both first and second quadrant radial graphs are the sides of the coordinate diamond, and central symmetry supplies the remaining quadrants. K is a parallelogram up to linear transformation. Conversely for the coordinate diamond the first inequality in each quadrant is equality, det numerator=1 and support denominator=M(t); (1) yields exactly four copies of \(2\log2\). Linear invariance gives equality for every parallelogram. This completes the exact residual lower inequality and equality in Faifman's planar conjecture, with Bernig's upper half credited.


## Related work

Faifman's [2011 v1](https://arxiv.org/pdf/1111.5100v1#page=7), [v2](https://arxiv.org/pdf/1111.5100v2#page=8) and published 2012 Remark 2.7 state the lower conjecture and compute the square value. [Bernig (2013/2014)](https://arxiv.org/pdf/1304.0904#page=3), Theorem 2 and Corollary 1.2, prove the upper bound and ellipsoid equality and note the lower bound is not sharp. The argument here resolves the planar lower inequality and exactly its equality cases; no general higher-dimensional lower bound or new upper bound is asserted. Targeted searches and direct problem-archive checks did not locate an earlier exact sharp lower-bound proof.

**AI Usage.** OpenAI Dot developed the argument and prepared the exposition.

**AI Reviewers.** An independent OpenAI Dot mathematical reviewer checked the original source, geometric reduction, scalar convexity and concavity arguments, and equality classification. No human peer review or Lean formalization is claimed.

