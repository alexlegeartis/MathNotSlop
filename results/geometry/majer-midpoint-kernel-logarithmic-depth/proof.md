# The conjecture

For a full-dimensional convex polyhedron $P_0\subset\mathbb R^3$ let $P_{n+1}$ be the convex hull of the midpoints of the edges of $P_n$. The nested limit $K=\bigcap_{n\ge0}P_n$ is the Fejes Tóth kernel. Gardner and Kallay studied this construction, including the full-dimensional limit and an example whose boundary is not $C^2$ (Gardner and Kallay 1992, 417–18 and Theorem 8). In a comment to O’Rourke’s 2014 question, Majer conjectured that no such limit is $C^2$ (O’Rourke 2014, comment of October 21).



**Theorem 1**. *The boundary of $K$ is not $C^{1,\alpha}$ for any $\alpha>0$. More precisely, near a triangular facet centroid, with $x$ the displacement parallel to the facet and $d>0$ the inward depth, $$|x|\le C d\bigl(1+\log(1/d)\bigr).$$ There is such a facet in $P_0$ or $P_1$.*



# Triangular facets and dyadic depth

Every convex three-polytope has a triangular facet or a vertex of degree three: if every degree and every facet size were at least four, Euler’s formula would fail. At a vertex $v$ of degree three, choose an affine functional with value zero at $v$ and value two at its three neighbors. The three outgoing directions are independent and generate the tangent cone, so $v$ is the unique minimum. Every vertex other than $v$ has a decreasing incident edge, and a descending path to $v$ passes through one of its neighbors. Thus all vertices other than $v$ have value at least two. Only the midpoints of the three edges at $v$ have value one, and their hull is a triangular facet of $P_1$.

Restart at a stage having a triangular facet $F$. Take its centroid as the origin and use coordinates $(x,d)$, with $d$ inward normal depth from the plane of $F$. Let $R>0$ be the maximum distance of its vertices from the origin. The face at depth zero evolves by the planar midpoint operation; after $n$ stages it is $(-1/2)^nF$. In particular $K$ meets its supporting plane only at zero.

Let $\delta>0$ be the least depth of a starting vertex off $F$. Each generating midpoint off the plane has at least half the least positive depth of an old vertex. Consequently every off-plane vertex of $P_n$ has depth at least $\delta 2^{-n}$.

Choose $C_0\ge0$ so $|x|\le R+C_0d$ at all starting vertices. We claim, for all points of $P_n$, that $$|x|\le R2^{-n}+(C_0+nR/\delta)d.$$ At step $n+1$, this holds at depth-zero midpoints by the scaled triangular face. At every other generating midpoint, average the previous bound. The surplus $R2^{-(n+1)}$ in the constant term can be absorbed by $(R/\delta)d$ using $d\ge\delta2^{-(n+1)}$. Convexity of the norm then extends the claim to the whole hull.

For a point of $K$ at depth $0<d<\delta$, apply the claim with $n=\lceil\log_2(\delta/d)\rceil$. This gives the stated logarithmic bound. If the boundary were $C^{1,\alpha}$ at zero, it would be a graph over its horizontal tangent plane with $d=O(|x|^{1+\alpha})$. But that would give $d(1+\log(1/d))=o(|x|)$, a contradiction.

The bound does not rule out a continuously differentiable boundary with a slower modulus for its tangent planes. It therefore resolves Majer’s never-$C^2$ conjecture, not the full smoothness classification asked by O’Rourke.

# AI Usage

OpenAI Dot developed the dyadic depth induction, the resulting logarithmic bound, and the argument that a triangular facet is already present or created at the first step.

# AI Reviewers

An independent OpenAI review checked the source scope, the simple-vertex construction, the depth recurrence, and the regularity obstruction. No computational or formal verification is used.





Gardner, Richard J., and Michael Kallay. 1992. “Subdivision Algorithms and the Kernel of a Polyhedron.” *Discrete & Computational Geometry* 8: 417–27. <https://doi.org/10.1007/BF02293056>.





O’Rourke, Joseph. 2014. “The Limit of Edge-Midpoint Convex Polyhedra.” MathOverflow, question 184836. <https://mathoverflow.net/questions/184836/the-limit-of-edge-midpoint-convex-polyhedra>.




