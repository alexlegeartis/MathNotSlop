::: slopquestion
For connected $r$-cyclic graphs on $n\ge6r+4$ vertices, is adjacency energy maximized uniquely by attaching $\lceil r/2\rceil$ and $\lfloor r/2\rfloor$ copies of a six-cycle to the two endpoints of a path on $n-6r$ vertices?
:::

For a graph $G$, $E(G)=\sum_i|\lambda_i(A_G)|=\|A_G\|_*$, the trace norm of its adjacency matrix. Let $F_{r,n}$ denote the conjectured graph and write $\ell=n-6r$, $p=\lceil r/2\rceil$, $q=\lfloor r/2\rfloor$.

::: theorem
**Theorem 1**. *For every $r\ge256$ and $n\ge6r+4$ there is a connected bipartite cactus $G_{r,n}$ of maximum degree three with exactly $r$ cycles and $$E(G_{r,n})-E(F_{r,n})\ge2\lfloor r/2\rfloor\gamma-2(\sqrt p+\sqrt q)>0,
\qquad\gamma=\frac{\sqrt{73}-8}{3}.$$ In particular $r=256,n=1540$ gives a counterexample.*
:::

# Two hub stars

The disjoint base of the proposed graph is $r$ copies of $C_6$ and a path $P_\ell$. Its energy is $8r+E(P_\ell)$, since the eigenvalues of $C_6$ are $2,1,1,-1,-1,-2$. The added bridge adjacency consists of two disjoint stars of sizes $p,q$, with isolated vertices. Each star of size $s$ has energy $2\sqrt s$. By the triangle inequality, $$E(F_{r,n})\le8r+E(P_\ell)+2\sqrt p+2\sqrt q.$$

# A positive fixed gain from a bridge

For a bipartite graph with off-diagonal adjacency block $M$, the energy is $2\|M\|_*$ by singular value decomposition. Write the bipartite block of a six-cycle as $B=I+P$, with $P$ a three-cycle permutation matrix, and let $J$ be the all-ones $3\times3$ matrix. Then $B^TB=I+J$, its positive square root is $S=I+J/3$, and the polar factor is $U=B-J/3$, an orthogonal matrix satisfying $U^T\mathbf1=\mathbf1$. Thus $B=US$ and $\operatorname{tr}S=4$. Two six-cycles connected by one bridge have bipartite block $$M=\begin{pmatrix}B&e_i e_j^T\\0&B\end{pmatrix}.$$ Multiplication by $Q^T$ for $Q=\operatorname{diag}(U,U)$ yields $A_0=\begin{pmatrix}S&xy^T\\0&S\end{pmatrix}$, where $x=U^Te_i$, $y=e_j$ are unit vectors in their respective blocks. Both have coordinate sum one, so $x^TSx=y^TSy=4/3$. Regard them as orthonormal vectors in the two disjoint blocks of $\mathbb R^6$. Then $x^T A_0y=1$, $y^T A_0x=0$ and $\operatorname{tr}A_0=8$. Rotate their plane by $R_\theta x=\cos\theta\,x-\sin\theta\,y$ and $R_\theta y=\sin\theta\,x+\cos\theta\,y$, fixing the orthogonal complement. Directly, $$\|M\|_*\ge\operatorname{tr}(R_\theta^TA_0)
=8-8/3+(8/3)\cos\theta+\sin\theta.$$ The inequality follows from singular value decomposition tested against the orthogonal matrix $QR_\theta$. Maximizing over $\theta$ gives $$\|M\|_*\ge8+\frac{\sqrt{73}-8}{3}=8+\gamma.$$ Thus a pair of connected six-cycles has energy at least $16+2\gamma$.

# The chain

Take the disjoint path and the $r$ six-cycles, and join these $r+1$ blocks successively by single bridges, starting at an endpoint of the path. In each intermediate cycle choose distinct incoming and outgoing vertices. This simple connected graph has $n$ vertices, $n-1+r$ edges and maximum degree three; all blocks are bipartite, and all added edges are bridges. Partition into consecutive pairs of cycles, the remaining singleton if $r$ is odd, and the path. Pinching an adjacency matrix to diagonal blocks cannot increase its trace norm: the pinched matrix is the expectation of the conjugates by independent block sign matrices. Convexity and orthogonal invariance prove the assertion. Consequently, $$E(G_{r,n})\ge8r+E(P_\ell)+2\lfloor r/2\rfloor\gamma.$$ Subtract the upper bound for $F_{r,n}$. Since $\sqrt{73}>427/50$, $\gamma>9/50$. Moreover for $r\ge256$, $$\frac{9(r-1)}{50\sqrt r}\ge\frac{2295}{800}>2\sqrt2.$$ The first inequality uses monotonicity of $\sqrt r-1/\sqrt r$ and the second follows by squaring. Thus $2\lfloor r/2\rfloor\gamma>(9/50)(r-1)>2\sqrt{2r}\ge2(\sqrt p+\sqrt q)$. The gain is $\gamma r-O(\sqrt r)$ uniformly in $n$. This explains why concentrating an increasing number of bridges at two hubs fails. No claim is made about the exact maximizer, or the separate fixed three- and four-cycle conjectures.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the hub trace-norm bound, two-cycle polar rotation and chain construction. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked original Conjecture 5.13, the bipartite polar identity, rotation trace, pinching and the exact strict-gap threshold.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
