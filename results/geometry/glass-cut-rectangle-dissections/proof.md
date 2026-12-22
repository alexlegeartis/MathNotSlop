# The four-piece dissection

A rectilinear glass-cut divides a current rectangle along a horizontal or vertical segment running across it. Each piece therefore remains a rectangle. Czyzowicz, Kranakis, and Urrutia (Czyzowicz, Kranakis, and Urrutia 2007, sec. 3) asked:

> “We do not know whether or not our algorithm gives the optimal number of pieces.” *Czyzowicz–Kranakis–Urrutia (2007), Section 3 (Czyzowicz, Kranakis, and Urrutia 2007)*

Their earlier conference paper formulated the minimum-piece problem and gave the Euclidean construction (Czyzowicz, Kranakis, and Urrutia 1999, sec. 2). For $m=4,n=3$ the remainders are $4,3,1,0$. The first step contributes two pieces, and the final $3,1$ case contributes three, for a total of five.



**Theorem 1**. *The minimum number of rectilinear glass-cut pieces for turning a $16\times9$ rectangle into a $12\times12$ square is four.*





*Proof.* Cut the source vertically halfway. Cut one $8\times9$ half into $8\times3$ and $8\times6$; then split the latter into two $4\times6$ rectangles. In the square, stack $8\times9$ and $8\times3$ in the width-eight column, and the two $4\times6$ rectangles in the width-four column. These three cuts produce four pieces, all reassembled by translation.

For the converse, scale the target to a unit square. It is enough to rule out three pieces, since any smaller dissection can be refined by cutting a piece and placing its two halves together. A tiling of a square by rectangles is axis-parallel even if arbitrary rotations are allowed: take the graph joining pieces sharing a side segment of positive length. The graph is connected, as a generic path in the square crosses seams away from vertices. Adjacent rectangles have the same two side directions, and a rectangle incident to the boundary fixes those directions. The same reasoning applies to a rectangular target.

Each source piece has width at most $1$, since both its sides must fit in the unit square. The first cut of the $4/3\times3/4$ source must therefore be vertical. There are two possibilities for the second cut: three full-height strips, or one $a\times3/4$ rectangle and two rectangles of common width $b=4/3-a$, with heights summing to $3/4$.

Among three rectangles tiling the square, one contains two square corners, and hence has a side of length $1$. In the three-strip case this must be the width of one source strip. Its target placement leaves a $1\times1/4$ strip. The remaining pieces must both place their length-$3/4$ sides along its length-one direction. Their two projected intervals, of length $3/4$, overlap in an interval of positive length. Consequently at such a horizontal coordinate their two widths must sum to $1/4$. But the sum of those widths is $4/3-1=1/3$, a contradiction. In the second source pattern, the width-one piece forces $a=1$ or $b=1$. If $a=1$, the same residual strip must be filled by pieces with fixed sides $b=1/3>1/4$. Their lengths along the strip sum to just $2/3<1$. If $b=1$, two pieces span the square in the same direction, since spans in perpendicular directions would cross. Their complement must itself be a spanning rectangle if the last piece fills it. The last piece is $1/3\times3/4$, with no side of length $1$. ◻



# A lower bound from coordinate levels



**Theorem 2**. *Suppose two tilings by the same $k$ rectangular pieces have targets $[0,W]\times[0,H]$ and the unit square. Then $W,H$ are rational and their reduced numerators and denominators are at most $4^k$.*





*Proof.* Fix the four ordered lists of distinct side coordinates in the two tilings, two for each target, recording which coordinate levels bound each piece. Keep the two lower levels in both targets at $0$ and the upper levels in the square at $1$; treat the remaining levels, including $W,H$, as variables. Fix the way the two side lengths of each source piece match those of its target copy, interchanging directions for pieces turned by a quarter turn. The $2k$ matching equations form a system $Ax=b$ with integral coefficients. In the augmented matrix $(A\mid b)$, every row has at most four nonzero entries, each $1$ or $-1$: a row equates two coordinate differences, and at most one term is the fixed constant $1$.

Any sufficiently small change within the affine solution space preserves the strict order of the four lists; equal coordinates remain equal because they were represented by one variable. The same rectangles still tile: each elementary open grid cell has the same assigned piece on its own side, and the union of the closures of the grid cells is the target. Thus area matching implies $WH=1$ on a neighborhood of the original solution within $Ax=b$. For any vector $v\in\ker A$, differentiation of $(W+tv_W)(H+tv_H)=1$ for small $t$ gives $v_Wv_H=0$ and $Hv_W+Wv_H=0$. Since both extents are positive, $v_W=v_H=0$. They are therefore fixed over the whole solution space.

Write $r=\operatorname{rank} A$. Every column basis must contain the column for $W$, for otherwise that column is a linear combination of the basis columns and there is a kernel vector with $v_W=1$. Choose $r$ independent rows in the basis submatrix. Set the other variables to zero and solve in the selected columns; this gives a solution of all rows since $b$ belongs to the column space. Cramer’s rule expresses $W$ as a ratio of two integer determinants. In either matrix each row has Euclidean norm at most $2$, including after replacing the $W$ column by $b$; the bound follows from the augmented row count. Hadamard’s inequality gives absolute determinants at most $2^r\le 4^k$. Reduce the fraction. Apply the same argument to $H$. ◻



It follows that $k\ge \log_4\max(m,n)$ for the reduced normalized side $m/n$. In particular the minimum can grow without bound even for rectangles arbitrarily close to a square. The argument does not apply to nonrectangular pieces.

# Related Work

Kenyon’s logarithmic lower bound concerns square tiles in a rectangle (Kenyon 1996); the bound here permits differing rectangular shapes and uses their simultaneous two tilings. Eppstein’s different minimization starts with one orthogonal polygon and asks for few rectangular pieces after arbitrary orthogonal cutting and translation (Eppstein 2025); it does not prescribe a second target containing the same rectangular pieces.

# AI Usage

OpenAI Dot developed the four-piece construction and the coordinate-level determinant bound. A separate OpenAI agent derived the matching three-piece obstruction.

# AI Reviewers

An independent OpenAI reviewer checked the Euclidean remainder count, the actual cuts and placement, and the linear-system and determinant bounds against the primary problem.





Czyzowicz, Jurek, Evangelos Kranakis, and Jorge Urrutia. 1999. “Dissections, Cuts and Triangulations.” In *Proceedings of the 11th Canadian Conference on Computational Geometry*, 154–57. <https://www.cccg.ca/proceedings/1999/c33.pdf>.





———. 2007. “Rectilinear Glass-Cut Dissections of Rectangles to Squares.” *Applied Mathematical Sciences* 1 (52): 2593–2600. <https://people.scs.carleton.ca/~kranakis/Papers/ams-cku-07.pdf>.





Eppstein, David. 2025. “Orthogonal Dissection into Few Rectangles.” *Discrete & Computational Geometry* 73: 129–48. <https://doi.org/10.1007/s00454-023-00614-w>.





Kenyon, Richard. 1996. “Tiling a Rectangle with the Fewest Squares.” *Journal of Combinatorial Theory, Series A* 76 (2): 272–91. <https://doi.org/10.1006/jcta.1996.0104>.




