# Sharp sectional ratios at Minkowski symmetry points: the Belloni–Freund conjecture (2005)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First published 26 December 2026; revised 31 December 2026

## Abstract
We refute Belloni and Freund's conjecture (2005) that a hyperplane section through a Minkowski symmetry point has rooted volume at least two thirds of that of the maximal parallel section. Our counterexample is a rational nine-dimensional polytope with a unique symmetry point. For each prescribed symmetry value $\alpha\in(0,1]$, we construct polytopes whose rooted sectional ratios approach $2\alpha/(1+\alpha)$ as the dimension varies. This matches the lower bound of Belloni and Freund, including under the uniqueness constraint, and shows that no positive dimension-independent lower bound survives without a bound on the symmetry value.

## The question
Let $K\subset\mathbb R^n$ be a compact convex body with nonempty interior, $n\ge2$. For $p\in K$ define its reflection factor and the body's symmetry by
$$
 \operatorname{sym}(p,K)=\max\{\beta\ge0:(1+\beta)p-\beta K\subset K\},
\qquad
 \operatorname{sym}(K)=\max_{p\in K}\operatorname{sym}(p,K).
$$
A Minkowski symmetry point attains the latter maximum. Given a fixed nonzero vector $v$, let $f_K(p)$ be the $(n-1)$-st root of the $(n-1)$-dimensional Euclidean volume of the section through $p$ with normal $v$. In the [September 2005 manuscript](https://mitsloan.mit.edu/shared/ods/documents?PublicationDocumentID=9657#page=10), Remark 2, p. 10, repeated in their 2008 article ([Belloni–Freund (2008)](https://doi.org/10.1007/s10107-006-0074-4); Remark 2, p. 67), Alexandre Belloni and Robert M. Freund write:
> We conjecture that any symmetry point $x^*$ satisfies
> $$
>  \frac{f(x^*)}{\max_{y\in S} f(y)}\ge\frac23.
> $$

Their [Theorem 3, Eq. (11)](https://people.duke.edu/~abn5/Symmetry.pdf#page=10) gives the general lower bound $2\operatorname{sym}(p,K)/(1+\operatorname{sym}(p,K))$ for the ratio. We construct examples approaching that bound, even with a unique symmetry point. The infimum is taken over varying dimensions, not within a fixed dimension.

The parallel-section maximum used in the question exists. In orthogonal coordinates write the body as a set of pairs $(u,s)$ and let $K_s=\{u:(u,s)\in K\}$. If $U$ is an open neighborhood of $K_s$, the projection to the height axis of the compact subset of $K$ with $u\notin U$ is compact and avoids $s$. Thus nearby slices lie in $U$. Outer regularity gives upper semicontinuity of the slice volume, and taking its root preserves this. The height range is compact, and some section has positive volume because $K$ contains an open ball. Hence $\max_{p\in K} f_K(p)$ is attained and is positive.

## Prescribed symmetry and small sectional ratios
**Theorem 1.** Let $0<\alpha<1$, let $m,k\ge2$ be integers with $m\alpha\ge1$, and let $\varepsilon>0$. There is a full-dimensional polytope $K\subset\mathbb R^{m+k}$ with symmetry $\alpha$, unique symmetry point $0$, and a section direction such that
$$
 \frac{f_K(0)}{\max_{p\in K}f_K(p)}\le
 (1+\varepsilon)\left(\frac{2\alpha}{1+\alpha}\right)^{(k-1)/(m+k-1)}.
 \tag{1}
$$
For rational $\alpha,\varepsilon$ the polytope is rational.

*Proof.*
We use two factors. The first fixes the maximal reflection factor and its center. The second has very unequal parallel-section volumes. A small positive coupling of their gauges makes the maximizing center unique in the product while retaining most of its section-volume discrepancy.

### First factor.
Define $m+1$ linear forms on $\mathbb R^m$ by $\ell_i(x)=x_i$ for $1\le i\le m$ and $\ell_0(x)=-\sum_{i=1}^m x_i$. They span the dual space and sum to zero. Set
$$
 A=\{x:-1\le\ell_i(x)\le\alpha\text{ for every }i\}.
$$
This is a compact convex polytope with zero in its interior. Its Minkowski gauge is
$$
 g_A(x)=\max\big(0,\ell_i(x)/\alpha,-\ell_i(x):0\le i\le m\big),
$$
because $x\in tA$ is equivalent to $g_A(x)\le t$ for every $t>0$. The finite maximum is convex, nonnegative, positively homogeneous, and vanishes only at zero. If $g_A(x)=t$, the inequalities $-t\le\ell_i(x)\le\alpha t$ imply $-\alpha^2t\le\ell_i(-\alpha x)\le\alpha t$. As $\alpha\le1$,
$$
 g_A(-\alpha x)\le g_A(x).
 \tag{2}
$$

For each $i$ there is a vector $a_i$ with $\ell_i(a_i)=-1$ and $\ell_j(a_i)=1/m$ for every $j\ne i$, since these prescribed values sum to zero and the coordinate forms determine the vector. All $a_i\in A$ by $m\alpha\ge1$. Suppose reflection of factor $\beta\ge0$ about $x$ preserves inclusion in $A$. Applying it to $a_i$ and testing the upper $i$-th slab gives
$$
 (1+\beta)\ell_i(x)+\beta\le\alpha.
$$
Summing over $i$ yields $\beta\le\alpha$. Equality forces all $\ell_i(x)\le0$, and their sum zero forces all to vanish. Thus $x=0$. Along with (2), this proves symmetry exactly $\alpha$ at its unique maximizer $0$. Moreover $\ell_i(-\alpha a_i)=\alpha$ and (2) give $g_A(-\alpha a_i)=1$.

### Second factor.
Write $d=k-1$ and $z=(y,s)\in\mathbb R^d\times\mathbb R$. Put
$$
 w_0=\frac{2\alpha}{1+\alpha},\qquad b=\frac{1-\alpha}{1+\alpha},\qquad w(s)=w_0+bs.
$$
Take the truncated pyramid
$$
 B=\{(y,s):-\alpha\le s\le1,\ |y_j|\le w(s)\ \text{for all }j\}.
$$
Its affine width satisfies $w(-\alpha)=\alpha>0$ and $w(1)=1$, so $B$ is a compact convex body containing zero in its interior. Its gauge $g_B$ is the maximum of the linear rows $0,s,-s/\alpha,(\pm y_j-bs)/w_0$. As for $A$, this formula gives convexity, nonnegativity, positive homogeneity and the unique zero at the origin. For $-\alpha\le s\le1$ we have $-\alpha s\in[-\alpha,1]$ and
$$
 w(-\alpha s)-\alpha w(s)=\frac{2\alpha(1-\alpha)(1-s)}{1+\alpha}\ge0.
$$
Therefore $-\alpha B\subset B$. By homogeneity, $g_B(-\alpha z)\le g_B(z)$ for all $z$.

### Coupling the two factors.
Set $e=\min(\varepsilon,1)>0$ and $c=(1+e)^{-1}$. Define
$$
 K=\{(x,z):g_A(x)+e g_B(z)\le1,\quad e g_A(x)+g_B(z)\le1\}.
$$
Both constraints are equivalent to finitely many linear inequalities, pairing the rows of the two gauges. They have rational coefficients for rational parameters. Nonnegativity of the gauges and homogeneity give
$$
 c(A\times B)\subset K\subset A\times B.
 \tag{3}
$$
The first set has nonempty interior, the last is compact, and $K$ is closed and convex. Thus $K$ is a full-dimensional compact convex polytope. Because $e\le1$, we have $(x,0)\in K$ for every $x\in A$ and $(0,z)\in K$ for every $z\in B$. Its projections therefore equal $A$ and $B$.

The cap $e\le1$ is important: without it, the projections would be $\min(1,1/e)A$ and $\min(1,1/e)B$, as follows directly by choosing the other coordinate zero. Capping the positive parameter leaves the claimed upper bound valid since $e\le\varepsilon$.

The reflection inequalities of the two gauges give $-\alpha K\subset K$. Any reflection factor allowed at a point of $K$ projects to an allowed reflection in $A$, hence is at most $\alpha$. If it is $\alpha$, the first coordinate of the point is zero. For a candidate symmetry point $(0,z)$, reflect an axis contact $(a_i,0)\in K$ about it with factor $\alpha$. This gives
$$
 (-\alpha a_i,(1+\alpha)z)\in K.
$$
As $g_A(-\alpha a_i)=1$, the first coupling constraint yields $e g_B((1+\alpha)z)\le0$. Since $e>0$ and the gauge has a unique zero, $z=0$. This proves $\operatorname{sym}(K)=\alpha$ and uniqueness of its symmetry point.

### The sections.
Choose the direction normal to the height coordinate $s$. Write $D=m+d=m+k-1$ and $V=\operatorname{vol}_m(A)>0$. By the upper inclusion in (3), the slice at 0 is contained in $A\times[-w_0,w_0]^d$ of volume $V(2w_0)^d$. By the lower inclusion, the slice at height $c$ contains $cA\times[-c,c]^d$, of volume $c^D V2^d$, since $w(1)=1$. All these volumes are actual horizontal Euclidean product volumes. Taking $D$-th roots, we obtain
$$
 \frac{f_K(0)}{\max_{p\in K}f_K(p)}
 \le\frac{(V2^d w_0^d)^{1/D}}{c(V2^d)^{1/D}}
 =(1+e)w_0^{d/D}\le(1+\varepsilon)w_0^{d/D},
$$
which is (1).
□

For an explicit rational counterexample choose $m=d=4$ (thus $n=9$), $\alpha=1/4$ and $\varepsilon=e=1/20$. All coefficients in the gauges and coupling are rational, and the square of the bound (1) is
$$
 \left(\frac{21}{20}\right)^2\frac25=\frac{441}{1000}<\frac49.
$$
The ratio is therefore strictly below $2/3$, even at the unique symmetry point. This refutes the original Remark 2.

## The sharp infima over varying dimensions
**Theorem 2.** For each prescribed symmetry $\alpha\in(0,1]$, the infimum of $f_K(p)/\max_{q\in K}f_K(q)$ over all dimensions $n\ge2$, bodies $K$ of symmetry $\alpha$, symmetry points $p$ and nonzero section directions is $2\alpha/(1+\alpha)$. The same infimum holds for bodies with a unique symmetry point. In particular at $\alpha=1$ the ratio is always 1, and the unrestricted infimum over all bodies and symmetry points is zero.

*Proof.*
The known Belloni–Freund lower bound ([Belloni–Freund (2008)](https://doi.org/10.1007/s10107-006-0074-4); Theorem 3, Eq. (11), p. 66) applies at any point in a compact convex body with interior, for every fixed nonzero section normal. At a symmetry point it gives $2\alpha/(1+\alpha)$. When $\alpha=1$ this bound and the trivial upper bound 1 give equality.

For a fixed $0<\alpha<1$, choose an integer $m\ge\max(2,1/\alpha)$, let $d=k-1\to\infty$ and take $\varepsilon=1/(d+1)$. The upper bound (1) tends to $w_0$ because $d/(m+d)\to1$. Every constructed body has a unique symmetry point, so these examples prove the matching upper infimum both with and without uniqueness. The construction also works for $\alpha=1$, or one can use an ordinary centrally symmetric cube. Thus the families of bodies in both infima are nonempty for every specified $\alpha$.

For clarity, the coordinate description gives exactly the original Euclidean notion in every direction. For a nonzero linear functional choose one vector mapped to 1 and a basis for its kernel to obtain a chart in which the functional is the height. Any two such charts differ by a fixed invertible map of the horizontal space followed by a translation depending on height. The absolute determinant of that horizontal map multiplies every slice volume by the same positive constant, which cancels in the ratio of roots. An orthonormal basis of the kernel gives the source's physical hyperplane volume. These charts also preserve compactness, convexity, interior, reflections and uniqueness. Therefore the ratios and their infima are independent of the chart.

Every body has positive symmetry: an interior ball and a concentric enclosing ball give an allowed positive reflection factor at the ball center. Compactness gives attainment of the maximal factor, and comparison of the widths of $K$ and of its reflected scaled copy gives $\operatorname{sym}(K)\le1$. Letting $\alpha\downarrow0$ in the constructed family now gives infimum zero by nonnegativity. This last assertion does not use the prior lower bound.
□

## Related Work
Belloni and Freund's lower bound is the starting point; our result supplies the matching constructions over increasing dimensions. For the separate ellipsoidal-rounding conjecture, Brandenberg, González Merino and Grundbacher ([Brandenberg–González Merino–Grundbacher (2026)](https://arxiv.org/abs/2607.27041v1); Lemma 4.1) prove nonconcentric containment using the Löwner ellipsoid. Xiong and Freund ([Xiong–Freund (2026)](https://arxiv.org/abs/2608.30876v2); Eq. (44) and Lemma 5.4) prove a concentric rounding bound and use a reflected-simplex hull of prescribed symmetry for the lower bound. This motivated the first factor of the earlier version of our construction. The present slab anchor is a replacement, not an identification with that hull. The second factor and its gauge coupling are used here for section volumes, not for ellipsoidal rounding.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/9ac55ad708fe39afcaa979d302d00eb470a54b9e/results/geometry/belloni-freund-symmetry-point-sectional-ratio/lean) verifies the actual rational polytope and its unique symmetry point, the complete prescribed-family upper bound for all stated parameters, the section maximum, the strict nine-dimensional counterexample, chart invariance in arbitrary nonzero directions, and universal zero infimum without additional theorem premises. To verify the exact prescribed-$\alpha$ infima and the $\alpha=1$ assertion it takes the established Belloni–Freund Theorem 3 ([Belloni–Freund (2008)](https://doi.org/10.1007/s10107-006-0074-4); p. 66) as one explicit theorem argument, only for the lower bound. The chart and slice scaling use Mathlib's earlier [linear change-of-variables](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean#L317-L324) and [measure scaling](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean#L377-L383) lemmas. They are established ingredients, not earlier formalizations of the question. No earlier formalization of the full question or of the exact source lower bound was located in our searches.

## AI Usage
OpenAI Dot developed the construction and sharpness argument, revised the anchor and formalized the corrected proof.

## AI Reviewers
Separate AI reviewers checked the mathematics and revised proof, scope and prior lower bound; the formal reviewer freshly replayed all sixteen modules. No human expert review is claimed.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/geometry/belloni-freund-symmetry-point-sectional-ratio/note.pdf) incorrectly asserted full projections for the uncapped coupling when $\varepsilon>1$; both are contracted by $1/\varepsilon$. Taking $e=\min(\varepsilon,1)$ repairs the proof without changing the theorem or parameter range. The slab anchor replaces the reflected simplex, giving a new rational nine-dimensional witness.

## References

- Alexandre Belloni and Robert M. Freund. *On the Symmetry Function of a Convex Set*. Mathematical Programming, 111(1–2):57–93, 2008. [DOI](https://doi.org/10.1007/s10107-006-0074-4)
- René Brandenberg, Bernardo González Merino, and Florian Grundbacher. *Tight Stability Estimates Near the Simplex and Improved Bounds for the Diameter of the Banach–Mazur Compactum in Fixed Dimensions*, 2026. [arXiv:2607.27041v1](https://arxiv.org/abs/2607.27041v1)
- Zikai Xiong and Robert M. Freund. *Symmetry-dependence in Rounding of a Convex Body*, 2026. [arXiv:2608.30876v2](https://arxiv.org/abs/2608.30876v2)
