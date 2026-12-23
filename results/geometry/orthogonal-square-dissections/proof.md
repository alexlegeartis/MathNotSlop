#### The question.

In [Section 11](https://arxiv.org/pdf/2206.10675v2#page=16) of the October 2023 revision of *Orthogonal Dissection into Few Rectangles*, Eppstein asks when an orthogonal Dehn invariant decomposes into rank-one symmetric positive-area tensors and how few terms suffice (Eppstein 2025). The question appears in the context of reassembling an orthogonal polygon into squares using axis-parallel cuts and translations. A positive rational multiple of a square tensor need not itself be the tensor of one square. We give the exact answer in both senses. We count final squares, not the intermediate pieces used to assemble them.

#### Notation.

Fix a finite rational basis $b=(b_1,\ldots,b_m)$ for the vector space spanned by the real input coordinates. Write $a$ for the rational column of a length in this basis, so that its real value is $ba$. A rectangle with height $h$ and width $w$ contributes $h\otimes w$, whose matrix is the outer product of their rational coordinate columns. The orthogonal Dehn invariant $D$ is the sum over any subdivision into rectangles. Eppstein proved that equality of these invariants is sufficient for an orthogonal dissection by translations (Eppstein 2025, Theorem 7.1). For a rational symmetric matrix $M$, write $q_M$ for the form $x\mapsto x^\top Mx$ on the quotient by its kernel. The Witt index $i(q)$ of a nonsingular form $q$ is the largest dimension of a rational subspace on which it is identically zero. Let $I_k$ denote the form $z\mapsto\sum_{j=1}^{k}z_j^2$.



**Theorem 1**. *A positive-area orthogonal polygon with invariant $D$ admits a dissection into squares if and only if $D$ is symmetric positive semidefinite. If it is, let $r=\operatorname{rank}D$. The minimum number of squares is $$\min\{k\in\{r,r+1,r+2,r+3\}: i(I_k\oplus(-q_D))=r\}.$$ For every $r\geq1$, some simple orthogonal polygon of rank $r$ needs $r+3$ squares. If summands are instead merely rank-one symmetric tensors of positive area, the minimum is $r$.*





*Proof.* The matrix of a square with rational side-length column $a$ is $aa^\top$. If the output lengths are not in the input’s rational span, extend the input basis to include them. Project back onto the input span by a rational-linear map that is the identity there, applying it in both tensor factors. This preserves $D$ and sends square tensors to outer squares or zero. Conversely, any decomposition $D=\sum_{j=1}^k a_j a_j^\top$ in the input basis yields squares of lengths $|ba_j|$ for its nonzero columns. These lengths are positive by rational independence. Place the squares side by side on a common baseline and apply Eppstein’s theorem to the resulting orthogonal polygon. Thus we need a rational Gram decomposition.

Such a decomposition requires $D$ to be symmetric positive semidefinite. A rational congruence diagonalizes any such $D$, giving $r$ positive rational diagonal coefficients and the radical. Already this gives $r$ rank-one symmetric summands of positive area, because the real evaluation $ba$ of a nonzero column is nonzero; rank requires at least $r$. Conversely a rank-one symmetric tensor of positive area is a positive multiple of $aa^\top$ and hence positive semidefinite. Its rational coefficient, however, need not be a rational square.

In any Gram decomposition each linear form vanishes on the radical, so on the nonsingular quotient a decomposition into $k$ squares of rational linear forms is precisely an isometric embedding of $q_D$ into $I_k$. The graph of this embedding is a totally isotropic $r$-subspace of $I_k\oplus(-q_D)$. Conversely any such subspace is a graph: its projection onto the $q_D$ factor is injective since $I_k$ is positive definite. The same argument bounds the Witt index by $r$. Rank bounds $k$ below by $r$.

For $k=r+3$, the mixed form has signature $(r+3,r)$. Meyer’s theorem states that any indefinite rational form of dimension at least five has a nonzero isotropic vector (Cassels 1978; Peters, n.d.). Such a vector splits off a rational hyperbolic plane: choose a vector with nonzero pairing with it, and subtract an appropriate rational multiple of the isotropic vector to make the chosen vector isotropic as well. Repeating, the remaining signature after $j$ planes is $(r+3-j,r-j)$, still indefinite of dimension at least five for $j<r$. The $r$ hyperbolic planes give an $r$-dimensional totally isotropic subspace. The standard local-global criteria for rational quadratic forms, with hyperbolic splitting, determine the index in the formula (Cassels 1978; Peters, n.d.). No efficiency bound is claimed.

For sharpness choose positive rationally independent lengths $1,b_2,\dots,b_r$. Place a $1\times7$ rectangle and squares of sides $b_2,\dots,b_r$ next to one another on a common baseline. The resulting simple orthogonal polygon has $D=\operatorname{diag}(7,1,\dots,1)$. An embedding into $I_{r+2}$ would produce $r-1$ rational orthonormal vectors and a rational vector of squared length $7$ orthogonal to them. By rational orthogonal reflections, the first $r-1$ vectors can be moved to coordinate vectors, one at a time in the orthogonal complements of the preceding ones. Indeed the reflection normal to the difference of two distinct unit vectors interchanges them. The last vector would therefore express $7$ as a sum of three rational squares. Clearing denominators gives $7m^2=x^2+y^2+z^2$. If $m$ is even, reduction modulo four forces $x,y,z$ even, so we may divide and repeat. For odd $m$, reduction modulo eight is impossible. This rules out $r+2$ squares, as well as all smaller counts. ◻



# Rectangles with quarter-turns

The 2022 conference version asked about the extension to quarter-turns (Eppstein 2022). Let $S=(D+D^\top)/2$. Eppstein then showed that the minimum number of final rectangles with quarter-turns is the least rank of an $X$ with $(X+X^\top)/2=S$ (Eppstein 2025, Theorem 10.8). This least rank is $\operatorname{rank}S-i(q_S)$.

Indeed, a projection onto the input rational span in both tensor factors does not increase rank and preserves the specified symmetric part. Split off the radical by rational congruence. Compressing a completion onto the nonsingular block cannot increase its rank, and padding by zeros gives the converse. Thus consider the nonsingular block of size $s=\operatorname{rank}S$. The right kernel of a completion is totally isotropic for $q_S$, since $z^\top S z=z^\top Xz$; this gives the lower bound. Conversely, put a basis of a maximal totally isotropic subspace first. In this basis $$S=\begin{pmatrix}0&B\\ B^\top&C\end{pmatrix},
 \qquad
 X=\begin{pmatrix}0&2B\\0&C\end{pmatrix}$$ has the required symmetric part and its first $i(q_S)$ columns vanish. This yields the exact rank. The passage from a completion to actual rectangles is part of Eppstein’s theorem; no efficient minimum-rank completion algorithm is claimed here.

#### Related work.

Eppstein proved the geometric realization and rotation rank reduction. The contribution here is their application with rational quadratic forms to determine the exact square count and to evaluate the rectangle completion rank. The pure-translation rectangle count and the approximation algorithm with rotations are not new. We do not address the separate three-dimensional question.

#### AI Usage.

OpenAI Dot located the original geometric question and developed the Gram and Witt-index reductions, the sharpness construction, and the proof.

#### AI Reviewers.

An independent OpenAI reviewer checked the original question and dissection conventions, the rational projection and radical reductions, the two Witt-index formulas, and the sharpness argument.





Cassels, J. W. S. 1978. *Rational Quadratic Forms*. Academic Press.





Eppstein, David. 2022. “Orthogonal Dissection into Few Rectangles.” In *Proceedings of the 34th Canadian Conference on Computational Geometry*, 143–50. <https://www.torontomu.ca/content/dam/canadian-conference-computational-geometry-2022/papers/CCCG2022_paper_33.pdf>.





———. 2025. “Orthogonal Dissection into Few Rectangles.” *Discrete & Computational Geometry* 73: 129–48. <https://doi.org/10.1007/s00454-023-00614-w>.





Peters, Chris. n.d. “Quadratic Forms.” Lecture notes, Section 3.3. <https://cpeters1.win.tue.nl/Books/QuadraticForms/QuadForms.pdf>.




