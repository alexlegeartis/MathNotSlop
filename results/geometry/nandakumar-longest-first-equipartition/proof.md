# Longest-first cuts can lose (2015)

Note 889. First published 23 December 2026; revised 2 January 2027.

Alexey Kravatskiy  
Research led by OpenAI Dot.

**Abstract.** We prove that a convex quadrilateral admits a partition into three equal-area convex pieces with larger total perimeter than any partition obtained by first taking a longest cut of the prescribed area. This refutes the longest-first rule proposed by Nandakumar (2015). The construction uses exact rational coordinates and a vertex-endpoint reduction for longest fixed-area chords. It does not settle Conjecture 1.

Nandakumar [4] asks how to partition a convex region into convex pieces of equal area so as to maximize the sum of their perimeters; individual perimeters need not be equal. Conjecture 2 proposes cutting off one piece of the prescribed area by the longest possible straight cut and repeating on the remainder, conditional on Conjecture 1. We refute the proposed algorithm itself, even against a comparison partition whose cuts meet at a boundary vertex. We neither decide Conjecture 1 nor refute the logical implication from Conjecture 1 to the greedy conclusion.

A proper cut of a convex polygon $P$ separates it into two compact convex bodies of positive area with disjoint interiors whose union is $P$. They share a chord, and the sum of their perimeters is the perimeter of $P$ plus twice the Euclidean chord length. We justify this geometric interpretation below.

**Theorem 1.**
For every convex polygon of positive area and every prescribed area strictly between zero and its area, a longest chord cutting off that area exists, and every such longest chord has a vertex endpoint.

For the quadrilateral with successive vertices

$$
A=(-2,3),\quad B=(0,0),\quad C=(2,0),\quad D=(0,5),
$$

a three-piece convex equipartition has larger total perimeter than any other equipartition obtained by a longest first cut of area $10/3$ followed by any bisecting cut of the remainder.

**Proof.**
*Area and chord parameters.*
Let $v_0,\ldots,v_{n-1}$ be the genuine extreme vertices in counterclockwise order, with indices taken modulo $n$. Thus all ordered cyclic triples have strictly positive orientation and all side vectors are nonzero. We use planar Lebesgue area and ordinary Euclidean length. Each proper chord has endpoints on distinct sides; write them as

$$
x=a+su,\qquad y=b+tv,\qquad (s,t)\in[0,1]^2,
$$

where $a=v_i$, $b=v_j$, $u=v_{i+1}-v_i$, $v=v_{j+1}-v_j$, and choose $i<j$ (reversing endpoints if necessary).

The two caps have boundary lists consisting of the two arcs closed by the chord. The first is $x,v_{i+1},\ldots,v_j,y$, the second is $y,v_{j+1},\ldots,v_{n-1},v_0,\ldots,v_i,x$, with the second list interpreted cyclically. The classical signed shoelace identity [3, section Shoelaces and Signed Areas] gives the doubled area as the sum of successive determinants around either list. In the first sum only the endpoint terms and closing chord vary. Expanding yields

$$
\begin{gathered}
  K+ps+qt+zst,\\
  p=\det(b-a,u),\qquad q=\det(b-a,v),\qquad z=\det(v,u),
 \end{gathered}
\tag{1}
$$

where $K$ is the doubled area at $s=t=0$. The opposite closing determinants cancel when the two area sums are added, leaving the doubled area of $P$. These formulas include collinear or repeated endpoint nodes, since splitting a straight edge does not change the determinant sum. The two arc lists have the stated areas even in the degenerate cases, as explained below.

For a prescribed positive area less than the whole area, each of the finitely many pairs $i<j$ has a compact feasible set: require (1) equal to the doubled target or to its complement in the doubled total area. The union is nonempty. Fix the first endpoint at $v_0$ and move the second along edges $1,\ldots,n-1$. The successive cap-area functions are continuous, with compatible endpoint values, starting at zero and ending at the full area. The intermediate value theorem guarantees a feasible pair, without any strict monotonicity assumption. The continuous squared length attains its maximum on this finite collection of compact sets.

We show that no feasible pair with $0<s,t<1$ can maximize even on its own pair of sides.

If $z=0$, the sides are parallel and the area constraint is affine. When $p=0$, vary $s$ by $\pm\varepsilon$ with $t$ fixed. When $q=0$, vary $t$ instead. Otherwise vary $(s,t)$ by $\pm\varepsilon(q,-p)$. In the last case the identity $qu=pv$ for parallel side vectors gives displacement $\pm 2\varepsilon qu$ in $x-y$, which is nonzero. In the single-parameter cases the displacement is likewise nonzero. The mean of the two squared lengths is the old squared length plus the squared displacement, so one nearby feasible chord is strictly longer.

If $z\ne0$, set $S=s+q/z$ and $T=t+p/z$. The area constraint is a constant plus $zST$. Since $b-a=-(q/z)u+(p/z)v$, the difference $x-y$ is $Su-Tv$. For $T=0$, vary $S$ alone in both directions. Otherwise choose $r>1$ sufficiently close to one and use $(Sr,T/r)$ and $(S/r,Tr)$, translating back to $(s,t)$. Both remain in the open side intervals and preserve $ST$. The mean of their squared lengths minus the original squared length is

$$
\tfrac12(r-r^{-1})^2(S^2\|u\|^2+T^2\|v\|^2)>0.
$$

Thus one feasible chord is longer, including when $S=0$. Every longest chord must therefore have a vertex endpoint, and every feasible chord is dominated by a vertex-pinned candidate for its own side pair.

*Exact comparison.*
The doubled area of $ABCD$ is $20$. For each of its six pairs of side indices $i<j$, substitute $s=0$, $s=1$, $t=0$, or $t=1$ into (1), equating the result to $20/3$ or $40/3$. Keep the solutions with remaining parameter in $[0,1]$. The equations are affine and no constant equation hits either target. The table lists the chords by vertex.

$$
\begin{array}{c|c|c|c|c}
\text{start}&\text{area }10/3:\text{ end}&\ell^2&
              \text{area }20/3:\text{ end}&\ell^2\\ \hline
A&(40/21,5/21)&10088/441 &(20/21,55/21)&3908/441\\
B&(2/3,10/3)&104/9 &(-2/3,13/3)&173/9\\
C&(-20/21,85/21)&11069/441 &(-40/21,65/21)&10949/441\\
D&(-2/3,1)&148/9 &(2/3,0)&229/9
\end{array}
$$

For example, triangle $CDA$ has area $7$, so the two endpoints from $C$ are $10/21$ and $20/21$ of the way from $D$ to $A$. All other entries follow by the same affine interpolation in the cap sum.

The unique longest first chord, apart from reversal, is $DE$ with $E=(2/3,0)$. It removes triangle $ECD$ and leaves $ABED$, of doubled area $40/3$. Repeating the six-pair computation for cap doubled area $20/3$ gives

$$
\begin{array}{c|c|c}
\text{start}&\text{end}&\ell^2\\ \hline
A&(20/51,35/17)&17188/2601\\
B&(-2/3,13/3)&173/9\\
E&(-20/17,65/17)&46861/2601\\
D&(-2/3,1)&148/9 .
\end{array}
$$

Consequently $BF$, with $F=(-2/3,13/3)$, is a longest bisecting chord. After a longest first cut, every bisecting second cut gives total length bounded by

$$
\frac{\sqrt{229}+\sqrt{173}}3<\frac{142}{15}<\frac{19}2,
\tag{2}
$$

using the exact comparisons $\sqrt{229/9}<76/15$ and $\sqrt{173/9}<66/15$.

Instead cut first along $CX$, with $X=(-20/21,85/21)$, removing triangle $CDX$. Cut the remainder $ABCX$ along $CY$, with $Y=(-40/21,65/21)$; the point $Y$ lies on $XA$ at parameter $10/11$ from $X$ to $A$. This removes triangle $CXY$ and leaves $ABCY$. The doubled areas of these three pieces are all $20/3$ by the shoelace formula. The two squared lengths are $11069/441$ and $10949/441$, each greater than $(49/10)^2$. Thus the competing total length exceeds $49/5$, strictly greater than (2). Both cuts are proper and meet at the boundary vertex $C$.

*Geometric interpretation.*
A genuine convex hull polygon has its extreme vertices in strict cyclic order [2, sections 14.1–14.3]. Conversely, strict orientation of every cyclic triple implies that each successive pair has a supporting line. At a boundary point of the convex hull, take a nonzero supporting linear functional. Any convex combination representing that point can have positive coefficients only at vertices maximizing the functional. There are at most two such vertices by strict orientation; if there are two, they must be adjacent, because the two intervening cyclic arcs otherwise contain vertices on strictly opposite sides of their line. Hence the boundary is exactly the union of the polygon sides.

If two compact convex bodies of positive area have disjoint interiors and union $P$, weak separation of their interiors gives a separating line. Each body is the corresponding closed half-plane clip: points of $P$ strictly on its side belong to it, and points of $P$ on the line are limits of points on that side by joining them to an interior point. Joining an interior point of each body shows that the line meets the interior of $P$. The section is a nondegenerate segment with frontier endpoints. Neither endpoint can be interior, because a segment in the line could then be extended within $P$. The endpoints lie on distinct sides, since the parent has interior points on both sides of the line.

Conversely, for two endpoints parametrized by distinct sides, the two boundary arcs have opposite weak signs under the signed side functional of the chord. This follows by affine interpolation of the oriented-triple determinants at the adjacent vertices. Suppose each arc has a strict witness on its own side. At either endpoint there is a supporting side line of $P$ with a strict inequality at the other endpoint; otherwise both endpoints would belong to a common supporting side. Hence a point of $P$ on the chord line has the form $(1-\lambda)x+\lambda y$ with $0\le\lambda\le1$. Both arc hulls contain that segment and lie in opposite closed half-planes. Their convex join is the parent hull. Any segment joining points of the two hulls meets the chord line in the common segment, so splitting the joining segment there shows that the union of the two hulls is $P$. They are exactly the two clips.

To see that the shoelace identity applies to the two lists in (1), note that all cyclic triples in either list have nonnegative orientation. Each inserted endpoint is a convex interpolation between two successive vertices, and the oriented-triple determinant is affine in each of its three points. In the determinant expansion each original triple is cyclically ordered or has repeated vertices, giving a nonnegative determinant. The remaining vertices retain their cyclic order. Removing repeated and redundant collinear nodes leaves counterclockwise convex boundary lists closed by the chord, as in polygon clipping [1, chapter 5, section 5, pp. 4–6]. A collinear list gives area and determinant sum both zero. If the endpoints coincide, one arc contracts and the other retains the original area; repeated nodes do not affect either sum. Thus the formulas for both caps remain valid in all parameter cases. Positive cap areas give strict witnesses on both sides of the chord. In particular every feasible parameter pair gives a proper cut, and every proper cut occurs among these pairs.

Finally, positive-area compact convex sets have nonempty interior. The boundaries of the two clipped pieces have union equal to $\partial P$ together with the common chord and intersection equal to that chord. An interior point of the chord cannot lie on $\partial P$: a supporting functional vanishing there would have to vanish at both chord endpoints, so its supporting line would be the chord line, contrary to strict witnesses on both sides. The chord meets the outer boundary only at its endpoints. All boundaries have finite one-dimensional Hausdorff measure as finite unions of segments. The endpoints have measure zero and the measure of a Euclidean segment is its length. Applying measure inclusion-exclusion gives the sum of the two perimeters as the parent perimeter plus twice the chord length. The sum of areas is likewise the parent area since the shared segment is planar Lebesgue-null. The perimeter identity telescopes under two successive cuts, independently of whether the second cut meets the first at an endpoint. The strict comparison of cut lengths therefore proves the asserted strict perimeter improvement. $\square$

## Related work
Uyar [5] supplied a [Lean proof merged on 9 December 2026](https://github.com/lefttosolve2/open-math-agents/pull/183836) of the separate Conjecture 1a on improving interior three-fans. It does not address the greedy rule. We do not import it, claim priority, or determine the global optimum.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/194fb838b1efcaadba9ee9de9617829cb12fa30a/results/geometry/nandakumar-longest-first-equipartition/lean) verifies both assertions of the theorem for actual convex hulls, planar Lebesgue areas and Euclidean Hausdorff perimeters, including the geometric cut correspondence, exact tables and strict improvement over every longest first cut followed by any bisecting cut. Its sole external mathematical input, **ShoelaceInput**, is the classical ordered-boundary shoelace area formula for the parent and both arc hulls (including degenerate lists), as explained in the proof. Clipping and perimeter additivity are proved internally rather than assumed. All 23 accepted modules independently replayed successfully; the 36 audited statements have only the standard Lean axioms. The original rational verifier is retained separately and is not an input to the Lean proof.

## AI Usage
OpenAI Dot developed the vertex-endpoint reduction and rational quadrilateral witness. The formalization replaced the local calculus argument by the two-point average, treated the degenerate branches explicitly and verified the geometric and numerical steps.

## AI Reviewers
An independent OpenAI reviewer reconstructed the matched proof, checked the question and prior Lean scope, audited the inputs and replayed all accepted modules independently. This is AI review, not human peer review.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/geometry/nandakumar-longest-first-equipartition/note.pdf) used a calculus argument for the vertex-endpoint reduction; this revision retains the witness and proves the reduction by two-point averaging with explicit geometric correspondence.

## References

[1] Bill Casselman. [Geometry and PostScript, Part I. Drawing in the Plane](https://www.sunsite.ubc.ca/DigitalMathArchive/Graphics/text/www/pdf/ch5.pdf). Author's online manuscript, 1998.

[2] Jeff Erickson. [Convex hulls](https://jeffe.cs.illinois.edu/teaching/compgeom/2022/notes/14-convexhull.pdf). Computational geometry lecture notes, Lecture 14, University of Illinois Urbana-Champaign, 2022.

[3] Jeff Erickson. [Winding Numbers](https://jeffe.cs.illinois.edu/teaching/comptop/2023/notes/02-winding-number.html). Computational topology lecture notes, University of Illinois Urbana-Champaign, 2023.

[4] R. Nandakumar. [Convex equipartitions with extreme perimeter](https://www.openproblemgarden.org/op/convex_equipartitions_with_extreme_perimeter). Open Problem Garden, posted 22 October, 2015.

[5] Ali Uyar. [Nandakumar's Conjecture 1a on Three-Piece Convex Equipartitions, Proved in Lean 4](https://aliuyar.dev/math/nandakumar-convex-equipartition-n3-lean4/). Technical note, December, 2026.
