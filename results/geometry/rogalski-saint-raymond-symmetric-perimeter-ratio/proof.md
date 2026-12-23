# The questions

Rogalski and Saint Raymond proved $$A\ge \frac{\pi}{(\pi-2)^2}(L/2-D)^2$$ for centrally symmetric planar convex sets and showed strictness for each nondegenerate polygon. They asked two further questions (Rogalski and Saint Raymond 1985, 480, Problems 1–2):

> Does the regular polygon minimize $A/(L/2-D)^2$ among centrally symmetric $2n$-gons inscribed in the circle? Does equality in the sharp inequality force a Euclidean disk? (Paraphrased.) *Marc Rogalski and Jean Saint Raymond, [*Inequalities about Symmetric Compact Convex Sets in the Plane*](https://webusers.imj-prg.fr/~jean.saint-raymond/preprints/IneqR2.pdf#page=16), 1985, p. 480*

The polygon question also appears without the inscribed restriction in Croft, Falconer and Guy (Croft, Falconer, and Guy 1991, B6, p. 58).



**Theorem 1**. *For each $n\ge2$, the regular $2n$-gon uniquely minimizes the ratio among all centrally symmetric convex polygons with exactly $2n$ sides, up to similarity. Its value is $$C_n=\frac{n\sin(\pi/n)}{4\bigl(n\sin(\pi/(2n))-1\bigr)^2}.$$ The only positive-area equality cases in the inequality for centrally symmetric convex sets are disks. In the zero-area convention $L=2D$, segments and points also give the unnormalized equality.*



# Polygons

For an inscribed centrally symmetric polygon of circumradius $1$, write $2a_1,\ldots,2a_n$ for the successive central angles on one half of its boundary. Then $a_i>0$, $\sum_i a_i=\pi/2$, $D=2$, $L/2=2S$ and $A=T$, where $$S=\sum_i\sin a_i,\qquad T=\sum_i\sin(2a_i).$$ Here $S>1$ and the target ratio is $T/[4(S-1)^2]$. Favard’s first inequality in these coordinates is $T\ge4(S-1)$ (Rogalski and Saint Raymond 1985, Eq. (7)).

Move two unequal entries $a<b$ toward their average, keeping their sum fixed. Before they coincide, $S'>0$ and $T'=4(\cos(a+t)+\cos(b-t))S'<8S'$, where the pair at time $t$ is $a+t,b-t$. Hence $$T'(S-1)-2TS'<8S'(S-1)-2TS'\le0.$$ Thus averaging strictly decreases the ratio. Repeatedly averaging the largest and smallest entries converges to the equal tuple: the sum of squared deviations from the mean drops by half the squared spread, and that spread squared is at least the sum of squared deviations divided by $n$. This proves strict optimality of the regular polygon. The same averaging argument permits an initially zero angle if $S>1$. Appending zero to the regular $n$-tuple and averaging to regularity therefore proves $C_{n+1}<C_n$.

Now normalize any centrally symmetric polygon to diameter $2$ with diameter endpoints at $(-1,0)$ and $(1,0)$. Its upper boundary is a concave polygonal graph $f$. It has zero endpoints and satisfies $0\le f(x)\le\sqrt{1-x^2}$. The lower boundary is its central reflection. The area is twice the integral of $f$; half the perimeter $\ell=L/2$ is its upper graph length. If a strict upper vertex is off the circle, vary its height at fixed horizontal coordinate in the maximal admissible interval, leaving the other vertices fixed. This is a compact interval with the current height in its interior, by strictness of the relevant slope and circle constraints. The circle bound need only be imposed at vertices, by concavity of the semicircle. At either endpoint there is a redundant collinear vertex, or the chosen vertex moves onto the circle.

This is the reduction of (Rogalski and Saint Raymond 1985, Proposition 2), used here without increasing the number of vertices. For $C>0$ the deficit $A-C(\ell-2)^2$ is strictly concave along the motion: area is affine and the lengths of both edges at the moving vertex are strictly convex in its height. Since $\ell\ge2$, squaring $\ell-2$ preserves strict convexity. One endpoint has strictly smaller deficit. By choosing it and dropping redundant vertices, the pair consisting of the number of strict vertices and the number off the circle decreases lexicographically. The resulting set is cyclic with at most $2n$ sides, or a segment. At $C=C_n$ the cyclic terminal deficit is nonnegative by the decreasing sequence $C_m$, and a segment has zero deficit. This proves the claimed bound and strictness for a noncyclic polygon.

# Equality for convex bodies

Normalize a centrally symmetric convex body $K$ to diameter $2$ and center $0$, so $K$ lies in the unit disk $B$. If $h$ is its support function, then at each differentiability direction the supporting point has coordinates $h,h'$ in the normal and tangent basis. Hence $h^2+(h')^2\le1$ almost everywhere. The standard planar support formulas give $$L=\int_0^{2\pi}h,\quad
 2A=\int_0^{2\pi}(h^2-(h')^2),\quad
 \pi-A\le\int_0^{2\pi}(1-h^2)\le2(2\pi-L).$$ The first two formulas also hold for nonsmooth $K$: smooth the support function by positive circular convolution, add a small constant, and pass to the limit uniformly and in $W^{1,2}$, using continuity of area and perimeter.

Let $u=L/2-2>0$ and $\delta=\pi-L/2\ge0$. The latter is positive unless $K=B$, since $h\le1$ and $h<1$ on an open set if $K\ne B$. Favard’s first inequality gives $A\ge 2u$, while the support estimate gives $\pi-A\le4\delta$. It follows that $$A(\pi-2)^2-\pi u^2
 =A(2u\delta+\delta^2)-(\pi-A)u^2
 \ge 2u\delta^2.$$ This is strictly positive for every nondisk convex body. The disk gives equality, and for a segment the area and $L/2-D$ both vanish.

# Related Work

The sharp constant, Favard’s inequality and the underlying polygonal reduction are from the cited paper and its sources. The angular comparison identifies the minimizer at every side count; the support estimate handles equality also for a nonsmooth limit. Targeted searches for later papers and indexed problem records found no matching resolution of these two exact questions.

# AI Usage

OpenAI Dot derived the angular averaging comparison, the fixed-side-count application of the polygonal reduction, and the support-function equality argument, and drafted the note.

# AI Reviewers

A separate OpenAI review checked the exact question, the strict averaging comparison, the vertex-reduction constraints, the support estimate and the lower-dimensional convention.





Croft, Hallard T., Kenneth J. Falconer, and Richard K. Guy. 1991. *Unsolved Problems in Geometry*. Springer. <https://doi.org/10.1007/978-1-4612-0963-8>.





Rogalski, Marc, and Jean Saint Raymond. 1985. “Inequalities about Symmetric Compact Convex Sets in the Plane.” *The American Mathematical Monthly* 92 (7): 466–80. <https://doi.org/10.2307/2322501>.




