## Proof

Let $\mu$ be a probability on the normal $2$-planes, $d\ge4$. For orthonormal bases of $E,F$ the bracket is the product of the two principal sines. By AM–GM,
\[
 [E^\perp,F^\perp]\le1-\tfrac12\operatorname{tr}(P_EP_F),
\]
with equality precisely for isoclinic pairs. Write $M=\int P_E\,d\mu$. The second intersection density is $\tfrac12\lambda^2\iint[E^\perp,F^\perp]\,d\mu(E)d\mu(F)$ by Spodarev (3.1). Therefore it is at most $\tfrac12\lambda^2(1-\operatorname{tr}(M^2)/2)\le\tfrac12\lambda^2(1-2/d)$. Equality requires and suffices that $M=(2/d)I$ and the continuous nonnegative pair deficit vanish throughout the closed support squared. These are precisely the stated two conditions.

For even $d$, take the uniform probability on $d/2$ orthogonal planes. For odd $d=5+2r$, construct five planes in the five-dimensional space $V$ of edge weights on $K_5$ with each vertex sum zero. The five constraints are independent because a relation has coefficients $a_i+a_j=0$ for all edges. The plane $E_i$ of weights zero on edges incident to $i$ consists of zero-sum weights on $K_4$: opposite edges agree, with values $(a,b,c)$ summing to zero. For different $i,j$, the common supporting coordinates form one triangle. Restriction to its three coordinates multiplies squared norm by $1/2$ on both planes, and their cross inner product equals the inner product of these restrictions. Thus both principal cosines are $1/2$. If $S=\sum P_{E_i}$, then $\operatorname{tr}S=10,\operatorname{tr}S^2=20$; equality in the trace inequality gives $S=2I$. In the orthogonal sum with $r$ ordinary $2$-planes assign mass $1/d$ to each $E_i$ and mass $2/d$ to each additional plane. This attains the upper bound. The five-plane arrangement itself is the known Et-Taoui configuration, not a new packing result.

The support condition follows from elementary convexity. A full-support measure's barycenter is in the relative interior of the convex hull of the projection matrices, since a proper supporting hyperplane would define a nonnegative function strictly positive on a neighborhood of some support point. Conversely begin with a full-support measure; mix a sufficiently small positive proportion of it with a finite probability whose barycenter corrects the resulting moment to $(2/d)I$, using relative interior. This realizes any compact isoclinic family satisfying that convex-hull criterion. On any maximizing support, discretize by small cells and replace each conditional distribution with a finite convex combination of projections from the cell closure preserving its moment. The resulting finite probabilities stay optimal and converge weakly.

The claim is the full codimension-two sharp answer; higher codimension remains outside the note.

