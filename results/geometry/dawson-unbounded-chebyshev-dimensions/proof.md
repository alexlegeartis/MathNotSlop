# The question

Write $K^d$ for the nonempty compact convex subsets of Euclidean $\mathbb R^d$, with the Hausdorff metric, and $Z^d$ for the centrally symmetric strictly convex members, with or without singletons. A subset is Chebyshev when every point of the ambient metric space has exactly one nearest member. Dawson’s problem session reports five-dimensional examples in $K^2$ and $(2d-1)$-dimensional examples in $Z^d$, followed by the question below (R. J. MacG. Dawson 2009a, 2009b).

> *Can these be improved?* *[Dawson, Open Problem Session (2009), Problem 1, p. 217](https://www.impan.pl/shop/media/volume_intro/bc84-0-003.pdf#page=1)*



**Theorem 1**. *For every $m\geq 0$, $K^2$ contains a compact Chebyshev family homeomorphic to a closed $(2m+1)$-ball. For every $d\geq2$ and $N\geq1$, $Z^d$ contains a closed translation-invariant Chebyshev family homeomorphic to the product of a closed $N$-ball and $\mathbb R^d$.*



These give unbounded finite dimension in both displayed settings. No claim is made for nonsymmetric $K^d$ with $d\geq3$. In $d=1$ the hyperspace of intervals has dimension two.

# Support functions and contacts

The Hausdorff distance equals the uniform distance between support functions on the sphere. For a finite-dimensional space $W$ of smooth sphere functions, let $B$ be a sufficiently small closed Euclidean ball about $0$ in its coefficient space. Each $h\in 1+B$ has $h>0$ and positive definite spherical Hessian plus $hI$, by a uniform $C^2$ bound. Its homogeneous extension is convex on lines away from zero by this Hessian test, and on lines through zero since $-h(-u)<h(u)$. It is a support function of a convex body. The inverse Gauss map $u\mapsto h(u)u+\nabla_Sh(u)$ has positive definite differential on tangent spaces, giving a smooth strictly convex body; the bodies are analytic when the functions are. The map from the coefficient ball to support functions is a homeomorphism onto its compact image.

We will use the same uniqueness argument twice. Suppose two distinct $p,q\in1+B$ minimize $\|f-h\|_\infty$, with error $\delta>0$. Their midpoint $h$ is in the relative interior of $1+B$. At every contact point $x$ where $|f(x)-h(x)|=\delta$, both residuals $f-p$ and $f-q$ take the same value $\pm\delta$. Thus $p-q$ vanishes there; when the target is $C^1$, its derivative also vanishes there, since both residuals have a signed extremum. If the contact set is finite and its evaluations on $W$ are independent, choose $v\in W$ with $v(x)=\operatorname{sgn}(f(x)-h(x))$ on it. Then $h+tv$ is feasible for small $t>0$ and strictly improves the error: in small contact neighborhoods the residual and $v$ have the same sign and $|v|$ has a positive lower bound; off those neighborhoods there is uniform slack. This is a contradiction.

In the plane use the real trigonometric polynomials of degree at most $m$. Every nonzero one has at most $2m$ zeros, by multiplication by $z^m$ on the unit circle, and interpolation at at most $2m+1$ distinct points is surjective (complete to a square evaluation map). The contact argument applies to every continuous target. This is the classical Haar mechanism, used on the coefficient ball rather than on the entire linear space.

# First-jet interpolation



**Lemma 1**. *For $d\geq2$ and $N\geq1$ there is an $N$-dimensional space $W$ of analytic functions on $M=\mathbb RP^{d-1}$ such that, for each nonzero $w\in W$, the points where $w=0$ and $dw=0$ form a finite set with independent evaluations on $W$.*





*Proof.* Embed $M$ by $[u]\mapsto uu^{\mathsf T}$ with $\|u\|=1$, and let $\mathcal P$ be the restrictions of ambient polynomials of degree at most $2N-1$. Their first jets can be prescribed independently at any $r\leq N$ distinct points $x_i$: for each $i$, multiply an affine polynomial by the product of squares of $r-1$ affine separators, each vanishing at a different $x_j$ but not at $x_i$. The product is nonzero at $x_i$ and kills all other first jets, and the affine factor prescribes the remaining jet.

For $F\in\mathcal P^N$, $a\in S^{N-1}$ and $b\in S^{r-1}$ consider the incidence at distinct $x_i\in M$: $$a\cdot F(x_i)=a\cdot dF(x_i)=0 \quad (1\leq i\leq r),\qquad
 \operatorname{pr}_{a^\perp}\sum_i b_i F(x_i)=0 .$$ The first equations at fixed $x_i,a,b$ are independent in $F$, by changing its first jets parallel to $a$. The last equation is independently surjective by changing the value perpendicular to $a$ at any $x_i$ with $b_i\ne0$. Thus the incidence is a smooth submanifold in local coordinates, of codimension $rd+N-1$. The points $x_i$ and the vectors $a,b$ contribute only $r(d-1)+(N-1)+(r-1)=rd+N-2$ dimensions. The projection of the incidence to $\mathcal P^N$ is Lebesgue null, as a countable union of smooth images of smaller dimension. Avoid these images for $r=1,\ldots,N$.

For such a tuple, the evaluation vectors $F(x_i)$ at any $r\leq N$ singular zeros of $a\cdot F$ are independent: a relation would have produced the displayed incidence. There cannot be $N$ singular zeros, because all evaluation vectors there lie in $a^\perp$. Also no nonzero linear combination is identically zero. This proves the lemma with $W$ the span of the components of $F$. ◻



For this $W$, the preceding contact argument proves uniqueness of best approximation from $1+B$ for every $C^1$ function on $M$. Existence follows from compactness. This is not a uniqueness statement for all continuous functions on $M$.

# Translations and dimension

Lift $W$ to even functions on the sphere. A centrally symmetric strictly convex body has support function $f(u)=g(u)+c\cdot u$, where $c$ is its center and $g$ descends to a $C^1$ function on $M$. Differentiability follows from the unique supporting point in each direction, and continuity of that point from compactness; for a singleton $g=0$.

For any centered candidate $h\in1+B$, evenness implies $$\sup_u |g(u)-h(u)-t\cdot u|
 =\sup_u \bigl(|g(u)-h(u)|+|t\cdot u|\bigr).$$ For $t\ne0$ this is strictly greater than $\|g-h\|_\infty$. If the latter is zero this is immediate. Otherwise take a maximizing direction $u_0$. Either $t\cdot u_0\ne0$, or moving along the great circle from $u_0$ toward $t$ gives a positive first-order gain in $|t\cdot u|$, while the differentiable positive local maximum of $|g-h|$ loses only $o(s)$ at distance $s$. Thus the unique minimizing translation matches centers. The unique minimizing centered shape comes from the lemma and the contact argument.

The family of all translates is closed: a convergent support sequence has convergent odd parts, hence convergent translation parameters, and its even parts lie in the compact coefficient ball. The same recovery from odd and even parts gives the asserted homeomorphism and topological dimension $N+d$.

# Related work

Dawson’s later discussion treats monotone spreads and ellipsoid-specific dimension bounds (R. Dawson 2013). Those restrictions are not assumed here. Roshchina, Sukhorukova and Ugon study nonuniqueness for prescribed multivariate polynomial spaces (Roshchina, Sukhorukova, and Ugon 2024); the first-jet construction instead chooses a subspace and works for all $C^1$ targets.

# AI Usage

OpenAI Dot developed the jet incidence and translation arguments, and the planar construction using Haar uniqueness. No numerical experiments.

# AI Reviewers

An independent OpenAI review checked the contact, jet interpolation, dimension and center-matching arguments, including the stated scope.





Dawson, Robert. 2013. “Čebyšev Sets and Monotone Spreads in Hyperspaces.” *CMS Notes* 45 (6). <https://notes.math.ca/archives/Notesv45n6.pdf>.





Dawson, Robert J. MacG. 2009a. “Chebyshev Subsets of the Class of Convex Bodies.” In *Open Problem Session, in Convex and Fractal Geometry*, 84:217. Banach Center Publications. Institute of Mathematics, Polish Academy of Sciences. <https://www.impan.pl/shop/media/volume_intro/bc84-0-003.pdf>.





———. 2009b. “Some Čebyšev Sets with Dimension $d+1$ in Hyperspaces over $\mathbb R^d$.” *Banach Center Publications* 84: 89–110. <https://cs.smu.ca/~dawson/Banach.pdf>.





Roshchina, Vera, Nadezda Sukhorukova, and Julien Ugon. 2024. “Uniqueness of Solutions in Multivariate Chebyshev Approximation Problems.” *Optimization Letters* 18: 33–55. <https://doi.org/10.1007/s11590-023-02048-y>.




