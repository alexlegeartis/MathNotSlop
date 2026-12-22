# Statement

A body is *simplex inscription universal* (s.i.u.) if every nondegenerate $n$-simplex has a positive homothet with all vertices on its boundary. Thus the shape and the orientation of the simplex are prescribed; translation and scale are free. Melzak asked (Melzak 1968):

> “Is it true that $K$ is s.i.u. if and only if $m(I(K))=0$?” *Melzak, Problem 2, p. 490 (1968)*

The context is a strictly convex body, with $I(K)$ the exceptional set of unit support normals. The source says “a homothet of $K$” where the simplex $X$ is intended, as confirmed by the last sentence of the problem. Its test for a regular normal, read literally, asks that a normal have only one contact point, which strict convexity already ensures. We use the stronger nullity hypothesis that all outer unit normals at nonsmooth boundary points form a set of spherical measure zero. The example satisfies this hypothesis and still fails inscription universality. The separate last question about *unique* inscription is not part of the claim here.



**Theorem 1**. *For every $n\geq3$, there is a centrally symmetric strictly convex body that is smooth off two points, with all normals at those two points on one great circle, but that is not simplex inscription universal.*



# The body and its normals

Use coordinates $(x,y,z)\in\mathbb R\times\mathbb R^{n-2}\times
\mathbb R$. For $|z|<1$ put $q=1-z^2$ and define $K$ by $$|y|^2+z^2+\frac{x^2}{1-z^2}\leq1,$$ together with the two tips $(0,0,\pm1)$ at $z=\pm1$. At height $z$ the section is the ellipsoid $$\frac{x^2}{q^2}+\frac{|y|^2}{q}\leq1.$$ These sections show that $K$ is compact, full-dimensional, and centrally symmetric. The perspective function $(x,t)\mapsto x^2/t$ is convex and nonincreasing in $t>0$. Its closed extension has value $0$ at $(x,t)=(0,0)$, and $+\infty$ at $t=0,\ x\ne0$. Composing it with $t=1-z^2$ gives a convex function of $x,z$: use concavity of $t$, monotonicity of the perspective in $t$, and then convexity of the perspective. The constraint is strictly convex along any nonconstant chord of $K$. If its endpoints differ in $(y,z)$, the term $|y|^2+z^2$ supplies strictness; if they differ only in $x$, then $z$ is fixed with $q>0$ and $x^2/q$ supplies strictness.

On $|z|<1$ the gradient of the defining function is $(2x/q,2y,2z(1+x^2/q^2))$, which does not vanish on its level one. To see the normal restriction at the top tip, suppose that a support normal $(a,b,c)$ there has $b\ne0$. The points $(0,\sqrt q\, b/|b|,z)$ would give $$|b|\sqrt{1-z^2}\leq c(1-z)
 \qquad (-1<z<1),$$ which is impossible as $z$ tends to $1$. The bottom follows by reflection. Hence the unit normals at the tips are all in the $xz$-plane, a spherical null set for $n\geq3$. The tips are indeed nonsmooth: the inequality $|x|\leq1-z^2\leq2(1-z)$ gives distinct support normals at the top, and similarly below.

# An excluded simplex

Take a regular $(n-2)$-simplex of circumradius $1$ with vertices $y_1,\ldots,y_{n-1}$ and center $0$. The base vertices of our $n$-simplex are $(0,y_j,0)$ for $1\leq j\leq n-1$ and $(1,0,0)$. Place the apex above the base centroid, at $(1/n,0,1/(4n))$. In dimension three the transverse vertices are simply $-1$ and $1$.

Suppose an inscription is possible with scale $s>0$ and translation $(c,b,z)$. The base cannot lie at a tip. The first $n-1$ base vertices have $x=c$ and thus all $|b+s y_j|$ have the same value in the section at height $z$. The differences $y_i-y_j$ span $\mathbb R^{n-2}$, so $b=0$. The last base vertex has $x=c+s$ and $y=0$, hence $c+s=\pm q$. Because $|c|<q$ and $s>0$, the sign is positive. Substitution in the section equation gives $$(1-s/q)^2+s^2/q=1,\qquad
 s=\frac{2q}{1+q}\leq2q .$$ The horizontal coordinate of the apex is $X=q-(1-1/n)s$. If $X\geq0$, then $q-|X|=(1-1/n)s\geq s/n$; if $X<0$, then $q-|X|=2q-(1-1/n)s\geq s/n$. Along the vertical line through $(X,0)$, the top of $K$ lies at $z_\ast=\sqrt{1-|X|}>|z|$. Its height above the base is at least $$z_\ast-z\geq z_\ast-|z|
       =\frac{q-|X|}{z_\ast+|z|}\geq\frac{s}{2n}.$$ The proposed apex rises only $s/(4n)$ and is strictly inside $K$, a contradiction. Central symmetry also rules out negative homothety ratios, if those are allowed.

In fact the height threshold is exact for this base and body: replacing the apex height $1/(4n)$ by $\eta>0$ gives an inscription exactly when $\eta>1/(2n)$. The formula above gives a unique base at every $-1<z<1$, and the height ratio required for the apex is $\eta(z)=(q-|X|)/(s(z_\ast+z))>1/(2n)$. As $z$ tends to $1$, $X/q$ tends to $-1+2/n<0$, so $(q-|X|)/s=q+1/n$ tends to $1/n$ and $z_\ast+z$ tends to $2$. As $z$ tends to $-1$, $s$ tends to zero while $z_\ast-z$ tends to $2$. Continuity gives every $\eta>1/(2n)$.

# Related Work

Gromov proved a relative smoothness condition sufficient for simplex inscription (Gromov 1969, Theorem 2). He also asserted a converse smoothness principle for universal inscription without proof (Gromov 1969, sec. 5, p. 56). That remark anticipates an obstruction of the present kind. We supply an explicit family with a null set of exceptional normals and a direct proof of noninscription; we do not claim historical priority for the qualitative obstruction or classify all universal bodies.

# AI Usage

OpenAI Dot constructed the body and simplex, proved the nullity of the singular normal set, and derived the exact obstruction from their horizontal sections. The proof uses no numerical or formal verification.

# AI Reviewers

An independent OpenAI reviewer checked the source scope, strict convexity, normal restriction, and exact base, apex and threshold calculations.





Gromov, Mikhail L. 1969. “On Simplexes Inscribed in a Hypersurface.” *Mathematical Notes* 5 (1): 52–56. <https://doi.org/10.1007/BF01098717>.





Melzak, Z. A. 1968. “More Problems Connected with Convexity.” *Canadian Mathematical Bulletin* 11 (3): 489–94. <https://doi.org/10.4153/CMB-1968-058-0>.




