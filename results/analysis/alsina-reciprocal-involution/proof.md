# Alsina’s functional equation has only reciprocal decreasing involutions (1986)

Alexey Kravatskiy  
Research led by OpenAI Dot

First published 23 December 2026; revised 1 January 2027.

We prove that the continuous strictly decreasing involutions of the positive real axis satisfying Alsina's two-variable functional equation of 1986 are precisely $f(x)=c/x$, $c>0$. The equation forces ordinary convexity, twice continuous differentiability and a differential law. The normalized product $xf(x)$ must then be constant on $[1,2]$; the previously known one-variable identity extends this conclusion to the whole positive axis. No convexity or differentiability is assumed.

At the Twenty-fourth International Symposium on Functional Equations, held in South Hadley in August 1986, C. Alsina posed the following problem [4, Problem (P276), p. 128].

> Determine all continuous strictly decreasing involutions $f:(0,\infty)\to(0,\infty)$ satisfying
>
> $$
> f(x+y)+f(f(x)+f(y))=f\bigl(f(x+f(y))+f(f(x)+y)\bigr),\qquad x,y>0. \tag{1}
> $$
>
> [Alsina, Problem (P276), p. 128 (1986; report 1987)](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356261603_0032/PPN356261603_0032.pdf#page=135) (paraphrased).

In the same report, Moszner [4, Remark (P276R1), p. 129] shows that continuity, strict decrease and (1) already imply $f=f^{-1}$, and Davison [4, Remark (P276R2), p. 135] gives the normalization and the one-variable identity used below. Matkowski and Sablik [2] obtained extensions and several uniqueness results for reduced equations; in their Theorem 5 the full equation is solved under additional monotonicity hypotheses. Their later paper [3, Eq. (1), p. 627] explicitly leaves Alsina's original question open. Its Theorem 3.2 establishes the geometrically convex or concave cases, Remark 3.4 asks about ordinary convexity, and Theorem 5.1 solves a stronger parameterized equation. We retain Alsina's involution condition and require neither convexity nor differentiability in advance.

**Theorem 1.** A continuous decreasing involution $f:(0,\infty)\to(0,\infty)$ satisfies (1) if and only if there is a constant $c>0$ with $f(x)=c/x$ for every $x>0$.

**Proof.** An involution is injective, so such a decreasing function is strictly decreasing. It has a unique positive fixed point $a$. For existence, the function $x\mapsto f(x)-x$ has opposite weak signs at $1$ and $f(1)$, because $f(f(1))=1$; continuity gives a zero between them. Strict decrease gives uniqueness. The function $F(x)=f(ax)/a$ is again a positive continuous decreasing involution, satisfies (1) by substitution, and has $F(1)=1$. We may therefore assume $f(1)=1$ until the last step.

The aim is to extract regularity and a differential equation from (1), rather than presume either. The key is an inequality comparing finite differences on a lattice in the coordinate $f(x)$. We use it twice, first to force convexity and then to control the second-order size of the difference terms. A scalar semigroup identity identifies their limits without invoking a compactness argument.

### Convexity from the finite-difference identity.

For $x,y,c>0$, write
$$
 d_y(c)=y-f(f(y)+c),\qquad z=f(f(x)+y),\qquad D_yf(x)=f(x+y)-f(x).
$$
Strict decrease and involution give $0<d_y(c)<y$, $0<z<x$, and $f(z)=f(x)+y$. Also $d_y(c)$ is increasing in $c$, and the same definition gives $d_y(0)=0$. Using (1) and these identities gives
$$
 D_yf(x)-D_yf(z)
   =d_y(f(x))+f(z+y-d_y(x))-f(z+y)>0.                  \tag{2}
$$
Indeed, $z+y-d_y(x)=f(f(x)+y)+f(x+f(y))$, so the assertion follows by rearrangement of (1). The last difference on the right is nonnegative since $0<d_y(x)<y$, while $d_y(f(x))>0$.

For any $0<x_0<x$ and positive integer $n$, choose
$$
 s=\frac{f(x_0)-f(x)}n.
$$
The map $q\mapsto f(f(q)+s)$, iterated $n$ times starting at $x$, takes $x$ to $x_0$. Every step decreases the argument and, by (2), its forward difference at increment $s$. Consequently
$$
 D_sf(x_0)\le D_sf(x).                                  \tag{3}
$$

We first show local Lipschitz continuity. Fix a compact interval $[a,b]\subset(0,\infty)$. By almost-everywhere differentiability of monotone real functions, choose a differentiability point $x_0\in(a/2,a)$. There is a constant $C_0$ such that $|D_sf(x_0)|\le C_0 s$ for sufficiently small $s>0$. For $x,x+y\in[a,b]$ with $y>0$ sufficiently small independently of $x$, set
$$
 d=f(x_0)-f(x),\quad n=\lfloor d/y\rfloor,\quad s=d/n.
$$
Since $d\ge f(x_0)-f(a)>0$, we may take $y\le d$, so $n\ge1$. The floor inequalities imply $y\le s\le2y$. By monotonicity and (3),
$$
 0\le f(x)-f(x+y)\le f(x)-f(x+s)\le f(x_0)-f(x_0+s)
 \le 2C_0y.
$$
For larger increments in the compact interval the left side is at most $f(a)$, so enlarging the Lipschitz constant covers them too. Thus $f$ is locally Lipschitz, hence absolutely continuous on compact positive intervals.

For any differentiability points $0<x_0<x$, take $s=(f(x_0)-f(x))/n$ in (3), divide by $s$, and let $n\to\infty$. This gives $f'(x_0)\le f'(x)$. To deduce convexity, for $0<a<b<c$ use absolute continuity and the fundamental theorem of calculus on $[a,b]$ and $[b,c]$. The supremum of derivative values at differentiability points in $[a,b]$ is finite: any differentiability point in $(b,c)$ furnishes an upper bound. This supremum is at least the derivative at almost every point on the left interval and at most the derivative at almost every point on the right. Integrating gives
$$
 \frac{f(b)-f(a)}{b-a}\le\frac{f(c)-f(b)}{c-b}.
$$
This is the ordinary convexity criterion. In particular the left and right derivatives $\ell(x)\le r(x)$ of $f$ are finite at every positive point, and the supporting secant inequalities hold on either side of that point.

### First and second regularity.

The inverse step $x-z$ is comparable to $y$, uniformly for $x$ in a compact interval $[a,b]\subset(0,\infty)$ and $0<y\le1$. In fact $f(x),f(x)+y\in[f(b),f(a)+1]$, so local Lipschitz continuity and $f(f(x))=x$ give $x-z\le By$ for a finite constant $B$. Also $z,x\in[f(f(a)+1),b]$, a compact positive interval, and $f(z)-f(x)=y$. Applying the Lipschitz bound on this interval gives $y\le C(x-z)$. Hence, for fixed constants $A>0,B\ge0$,
$$
 A y\le x-z\le B y.                                      \tag{4}
$$
All arguments $z+y-d_y(x)$ and $z+y$ in (2) lie in the compact positive interval $[f(f(a)+1),b+1]$. Thus (2) also gives the uniform bound
$$
 d_y(f(x))\le D_yf(x)-D_yf(z)
 \le d_y(f(x))+C_1 d_y(x)                                \tag{5}
$$
for a finite $C_1\ge0$.

For fixed $c>0$, choose a differentiability point $x\in(f(c)/2,f(c))$. Then $f(x)>c$ by involution. Since $|z-x|\le By$, the first-order differentiability expansion of $f$ at $x$ simultaneously applies to $x+y,z+y,z$, with remainders $o(y)$. In $D_yf(x)-D_yf(z)$ the linear terms cancel, so the expression is $o(y)$. By (5) and monotonicity of $d_y(c)$,
$$
 d_y(c)=o(y)\qquad(y\downarrow0).                         \tag{6}
$$

We can now remove every corner of the convex function. For arbitrary $x>0$, let $h=x-z>0$. If $y\le h$, the intervals $[z,z+y]$ and $[x,x+y]$ lie respectively to the left and to the right of $x$; their secant slopes are at most $\ell(x)$ and at least $r(x)$, respectively. If $h\le y$, regroup the difference in (2) as
$$
 [f(x+y)-f(z+y)]-[f(x)-f(z)].
$$
The two intervals now have equal length $h$, and again lie on the two sides of $x$. In either case,
$$
 (r(x)-\ell(x))\min(y,x-z)\le D_yf(x)-D_yf(z).
$$
By (4) the minimum is at least $\min(1,A)y$, while by (5) and (6) the right-hand side is $o(y)$. Thus $r(x)=\ell(x)$ at every positive point. The function is differentiable everywhere there, and we write $g=f'$. Convexity makes $g$ nondecreasing. Moreover $g(x)\le f(x+1)-f(x)<0$ by the supporting secant inequality and strict decrease. Differentiating the involution gives
$$
 g(f(x))g(x)=1.                                           \tag{7}
$$
In particular $g(1)=-1$.

We next prove, for every fixed $c>0$,
$$
 d_y(c)=O(y^2)\qquad(y\downarrow0).                        \tag{8}
$$
Choose $x\in(f(c)/2,f(c))$ where the monotone function $g$ is differentiable. Apply the mean value theorem to the function $t\mapsto D_yf(t)$ on $[z,x]$. There exists $w\in(z,x)$ with
$$
 D_yf(x)-D_yf(z)=(x-z)[g(w+y)-g(w)].                        \tag{9}
$$
Both $|w-x|$ and $|w+y-x|$ are $O(y)$ by (4). Differentiability of $g$ at $x$ therefore bounds the bracket in (9) by $O(y)$. Equations (5) and (9) give (8) since $c<f(x)$.

This pointwise bound becomes uniform for the required ranges of $c$ by monotonicity. Fix a compact positive interval $[a,b]$. For $x\in[a,b]$, (5) and (8) at the two fixed arguments $f(a)$ and $b$ give
$$
 D_yf(x)-D_yf(z)\le K y^2                                 \tag{10}
$$
for all sufficiently small $y>0$, with $K$ independent of $x$.

To make this a bound on variation of $g$, choose $0<\lambda\le\min(A/2,1/2)$ in (4), and put $h=\lambda y$. Then $h\le y$ and $z+h\le x-h$. Since $g$ is nondecreasing, $D_t f$ is nondecreasing in its starting point for every $t\ge0$, as the mean value theorem applied to $D_t f$ shows. Splitting each forward difference at length $h$ therefore yields
$$
 D_yf(x)-D_yf(z)
 \ge D_hf(x)-D_hf(z)
 \ge h[g(x)-g(x-h)].
$$
The last step uses the initial and final derivative support bounds for the two intervals and $z+h\le x-h$. From (10),
$$
 0\le g(x)-g(x-h)\le(K/\lambda^2)h.
$$
This applies for all small $h>0$ with $x,x-h\in[a,b]$. Larger differences are bounded by $g(b)-g(a)$ and can be covered by enlarging the constant. Thus $g$ is locally Lipschitz, so $f$ is $C^1$ and $g$ is absolutely continuous on every compact positive interval.

### Identifying the differential equation without a subsequence.

Write
$$
 T_y(c)=d_y(c)/y^2,\qquad T_y(0)=0.
$$
For every $y>0$, $T_y$ is nonnegative, nondecreasing and concave on $[0,\infty)$, because $f$ is decreasing and convex and $f(f(y))=y$. Equation (8) bounds each $T_y(c)$ for small positive $y$.

Davison [4, Remark (P276R2), p. 135] and Matkowski–Sablik [2, p. 200, Eq. (2)] derived the normalized relation by substituting the fixed point. Putting $x=1$ in (1) makes the sum $f(1+y)+f(1+f(y))$ a fixed point of $f$; hence
$$
 f(1+y)+f(1+f(y))=1.                                     \tag{11}
$$
In particular, if $N(y)=f(1+y)-1+y$, then $d_y(1)=N(y)$. As $g(1)=-1$ and $g$ is locally Lipschitz, a constant $C$ satisfies $|N'(t)|=|g(1+t)+1|\le Ct$ on $[0,1]$. By the mean value theorem,
$$
 |N(b)-N(a)|\le Cb(b-a),\qquad 0<a\le b\le1.              \tag{12}
$$

The transformations $G_c(y)=f(f(y)+c)=y-d_y(c)$ form a semigroup: $G_{c+e}=G_e\circ G_c$. Equivalently,
$$
 d_y(c+e)=d_y(c)+d_{G_c(y)}(e).
$$
For $c>0$ and $e=1$, put $v=G_c(y)$. Then $0<v<y$, and by (8) and (12),
$$
 \begin{aligned}
 T_y(c+1)-T_y(c)-T_y(1)&=\frac{N(v)-N(y)}{y^2},\\
 \left|\frac{N(v)-N(y)}{y^2}\right|
 &\le C\frac{y-v}{y}=O(y).
 \end{aligned}
$$
Since the assertion for $n=0,1$ is immediate, induction on a fixed integer $n$ gives
$$
 T_y(n)-nT_y(1)\longrightarrow0.                           \tag{13}
$$
This observation is useful because it does not yet require the existence of $\lim T_y(1)$.

To pass from integers to all positive arguments, take any fixed integer $n>c>0$. The concavity of $T_y$ and $T_y(0)=0$ imply the two chord inequalities
$$
 \frac cn T_y(n)\le T_y(c)
 \le(n+1-c)T_y(n)-(n-c)T_y(n+1).
$$
For the upper bound, compare the slope on $[c,n]$ with that on $[n,n+1]$. Subtracting $cT_y(1)$ on both sides and using (13) (the two integers are fixed as $y\downarrow0$) gives
$$
 T_y(c)-cT_y(1)\longrightarrow0\qquad(c>0).                \tag{14}
$$

Fix now $x>0$ such that $g$ has derivative $\alpha$ at $x$. By differentiability of $f$ at $f(x)$,
$$
 \frac{x-z}{y}\longrightarrow -g(f(x)).
$$
In (9), differentiability of $g$ at $x$ and the uniform $O(y)$ bounds on the displacements of $w$ and $w+y$ from $x$ give
$$
 g(w+y)-g(w)=\alpha y+o(y).
$$
It follows that
$$
 \frac{D_yf(x)-D_yf(z)}{y^2}\longrightarrow -\alpha g(f(x)). \tag{15}
$$

On the right side of (2), apply the mean value theorem to the difference $f(z+y-d_y(x))-f(z+y)$. The two arguments differ by $d_y(x)$ and both are within $O(y)$ of $x$. The derivative at the intermediate point is $g(x)+O(y)$, by local Lipschitz continuity of $g$. Since $d_y(x)=O(y^2)$, we obtain
$$
 \frac{f(z+y-d_y(x))-f(z+y)}{y^2}
 =-g(x)T_y(x)+o(1).
$$
Use this in (2) with (14) at the fixed arguments $f(x)$ and $x$. The result is
$$
 \frac{D_yf(x)-D_yf(z)}{y^2}
 -(f(x)-xg(x))T_y(1)\longrightarrow0.                      \tag{16}
$$

The coefficient $f(x)-xg(x)$ is strictly positive because $f(x)>0$ and $g(x)<0$. At one differentiability point of $g$, which exists by monotonicity, (15) and (16) therefore prove that $T_y(1)$ has an ordinary finite limit $k\ge0$. Nonnegativity follows from $T_y(1)\ge0$. At every differentiability point of $g$, equations (15)–(16) now give
$$
 -g(f(x))g'(x)=k(f(x)-xg(x)).
$$
Multiplying by $g(x)$ and using (7), we conclude
$$
 g'(x)=-k g(x)(f(x)-xg(x)).                                 \tag{17}
$$
The right-hand side is continuous, since both $f$ and $g$ are continuous. The locally Lipschitz function $g$ is absolutely continuous on compact positive intervals and (17) holds almost everywhere. Integrating it there by the fundamental theorem of calculus, then differentiating the integral of its continuous right-hand side, shows that (17) holds at every positive point. Thus $f$ is $C^2$.

### Determining the constant and propagating the solution.

Set $H(x)=xf(x)$, as in Matkowski–Sablik [2, Theorem 2, pp. 205–206]. Instead of assuming its monotonicity, we use the differential equation to obtain information at its stationary points. From (11) at $y=1$ and $g(1)=-1$,
$$
 H(1)=H(2)=1,\qquad H'(1)=f(1)+g(1)=0.
$$
At any stationary point of $H$, we have $xg(x)=-f(x)$, and (17) yields the particularly simple identity
$$
 H''(x)=2g(x)+xg'(x)=2g(x)(1-kH(x))\quad\text{if }H'(x)=0. \tag{18}
$$
It follows that:

- If $H$ takes a value below 1 on $[1,2]$, its minimum there is strictly below 1 and attained in the interior. At that point $H'=0$, $H''\ge0$, and $g<0$. From (18), $kH\ge1$, so $k>1$.
- If $H$ takes a value above 1 there, its maximum is strictly above 1 and attained in the interior. The same calculation with $H''\le0$ gives $kH\le1$, so $k<1$.

At $x=1$, (18) says $H''(1)=-2(1-k)$. If $k<1$, this is negative and $H'(1)=0$, so $H(x)<1$ for some $x>1$ sufficiently close to 1. This contradicts the first implication. If $k>1$, similarly $H(x)>1$ just to the right of 1, contradicting the second. Hence $k=1$. For this value neither implication permits an excursion above or below 1 on $[1,2]$, so
$$
 f(x)=1/x\qquad(1\le x\le2).
$$

For clarity, the strict local-variation and extremum signs used here require only the derivatives already established: at a point with $H'=0$ and $H''>0$, differentiability of $H'$ implies $H'(x+t)>0$ for all sufficiently small $t>0$; the mean value theorem then gives $H(x+t)>H(x)$. The negative case is analogous. This proves both the right-hand departure at 1 and the contradiction at an interior extremum with the wrong second-derivative sign.

The extension from $[1,2]$ is the one in Matkowski–Sablik [2, Theorem 1 and Proposition 2, Eq. (5), pp. 202–205]. For completeness, note that for $x\ge1$ we have $0<f(x)\le1$, so $1+f(x)\in[1,2]$. Equation (11) now gives
$$
 f(x+1)=1-\frac1{1+f(x)}
       =\frac{f(x)}{1+f(x)}.
$$
Starting on $[1,2]$, induction on successive unit intervals proves $f(x)=1/x$ for all $x\ge1$. For $0<x<1$ we have $f(x)>1$; applying the result at $f(x)$ and using $f(f(x))=x$ yields $f(x)=1/x$ there as well.

Undoing the normalization gives $f(x)=a^2/x$, so $c=a^2>0$. Conversely, $f(x)=c/x$ is a continuous strictly decreasing involution; substituting into the left and right sides of (1) gives in both cases $(xy+c)/(x+y)$. This proves the equivalence. $\square$

## Related work
The normalized one-variable identity (11) was studied by
Benz and Elliger [1] in the setting of multiplicative group
endomorphisms. Davison [4, Remark (P276R2), p. 135]
obtains it by normalizing the fixed point in the full equation.
Matkowski and Sablik [2] study this reduced identity
in their first section. Their Lemma 2 gives the value $f(2)=1/2$,
and Theorem 1 and Proposition 2, pp. 202–205, give the unique
extension from admissible data on $[1,2]$, via exactly the
unit-interval recursion used at the end of our proof.
Their Theorem 2, pp. 205–206, uses the product $xf(x)$ and its
endpoint values under the assumption that this product is monotone;
Theorem 3 treats convexity or concavity of $1/f$.
They also give a convex nonreciprocal solution of the reduced
equation (Remark 2, p. 206), so convexity of $f$ alone does not
settle that one-variable equation.
For the full two-variable equation their Theorem 5, pp. 209–211,
requires monotonicity of both $f(2f(x))/x$ and $f(3f(x))/x$.
These results and the reduced relations are earlier, not new claims
here.

The new step is to deduce convexity and the second-order differential law directly from (1), and then to force $xf(x)=1$ on $[1,2]$ by analyzing its stationary points rather than imposing monotonicity conditions. Matkowski–Sablik's later Theorem 3.2 [3] assumes geometrical convexity or concavity, and Theorem 5.1 assumes the stronger equation for every positive parameter. Neither is imposed here. Their Remark 3.4 also follows: a finite convex function on the open positive axis is continuous, Moszner's observation supplies involutivity for a strictly decreasing solution, and our theorem applies. Thus the ordinary-convex question follows as a corollary.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/0a909f01638cd8bba7d173a0c52fbecd40a25bd2/results/analysis/alsina-reciprocal-involution/lean) establishes the unrestricted theorem in
both directions for arbitrary real functions on the positive axis.
The real-valued extension outside this axis is immaterial, as checked
by the transport theorem. Strict decrease follows from decrease and
involution; convexity, local Lipschitz bounds, everywhere first
differentiability, the semigroup limit, the differential law and
the final reciprocal formula are all proved. In particular the
absolute-continuity and fundamental-theorem-of-calculus steps are
proved using Mathlib rather than assumed. The known normalization,
extension and reciprocal checks are included. No additional
mathematical premises are required. The separately credited
Moszner result is not newly formalized.
Ten modules were independently replayed in Lean 4.33.1 with Mathlib;
all twenty-two axiom reports involve only
propext, Classical.choice and Quot.sound.

## AI Usage
OpenAI Dot developed the finite-difference and differential
equation argument, and the revised semigroup limit, stationary-point
proof and formalization.

## AI Reviewers
Separate AI reviewers checked the source question, the mathematical
proof and its scope, and independently replayed all ten Lean
modules. This is not human peer review.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis/alsina-reciprocal-involution/note.pdf)
used a subsequence limit and an autonomous differential system.
The matched formalized proof replaces those steps by the scalar
semigroup squeeze and stationary-point argument, followed by the
earlier one-variable extension. Source and prior attributions are
expanded. The mathematical theorem is unchanged.

## References

[1] W. Benz and S. Elliger. Über die Funktionalgleichung $f(1+x)+f(1+f(x))=1$. *Aequationes Mathematicae*, 1(3):267–274, 1968. [DOI:10.1007/BF01817422](https://doi.org/10.1007/BF01817422).

[2] Janusz Matkowski and Maciej Sablik. [Some remarks on a problem of C. Alsina](https://dmle.icmat.es/pdf/STOCHASTICA_1986_10_03_01.pdf). *Stochastica*, 10(3):199–212, 1986.

[3] Janusz Matkowski and Maciej Sablik. On a Problem of Alsina Again. *Journal of Mathematical Analysis and Applications*, 254(2):627–635, 2001. [DOI:10.1006/jmaa.2000.7268](https://doi.org/10.1006/jmaa.2000.7268).

[4] The Twenty-fourth International Symposium on Functional Equations, August 12–August 20, 1986, South Hadley, MA. *Aequationes Mathematicae*, 32(1):96–150, 1987. [DOI:10.1007/BF02311304](https://doi.org/10.1007/BF02311304).
