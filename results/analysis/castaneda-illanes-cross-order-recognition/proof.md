# The question

We use the Hausdorff topology on $F_n(X)$; coincident points carry no multiplicity. For a finite connected graph $X$, Castañeda and Illanes proved that $F_n(X)\cong F_n(Z)$ implies $X\cong Z$ among metric continua. They then asked whether a different order might produce a continuum $Z$ not homeomorphic to $X$ (Castañeda and Illanes 2006, Question 5.10, p. 1449). We prove it cannot. Kallel and Sjerve (Kallel and Sjerve 2009, sec. 7) discuss the related question of when the finite subset space of a closed manifold is a closed manifold. In the recognition question $Z$ need not be a manifold or even a polyhedron.



**Theorem 1**. *Let $X$ be a nondegenerate connected finite graph, $Z$ a metric continuum, and $n,m$ positive integers with $m>1$. If $F_n(X)\cong F_m(Z)$, then $n=m$ and $X\cong Z$.*



If $Z\cong X$, dimension gives $n=m$: the finite subset space of order $j$ of a nondegenerate graph has dimension $j$. For $Z\not\cong X$, the reduction immediately following Question 5.10 in (Castañeda and Illanes 2006) gives $m<n$, local connectedness of $Z$, and $\dim U>1$ for every nonempty open $U\subseteq Z$. We assume these three conclusions and derive a contradiction. All dimensions below are covering dimensions.

# A manifold on the graph side

Call a point of $X$ *ordinary* if it has valence two. The locus $R\subset F_n(X)$ consisting of $n$ distinct ordinary points is open, dense, and locally Euclidean of dimension $n$: take disjoint intervals about the points, and approximate any smaller support by splitting its points in incident edges. The ambient $F_n(X)$ is a finite polyhedron; one may triangulate using ordered edge coordinates and their collision faces (Tuffley 2004; Kallel and Sjerve 2009).

Fix a homeomorphism $F_m(Z)\to F_n(X)$ and identify these two spaces. For $m$ distinct points of $Z$, choose disjoint open neighborhoods $U_1,\dots,U_m$. Configurations meeting every $U_i$ and contained in their union form an open product $\prod U_i$ in $F_m(Z)$. In particular $Z$ is locally a metrizable absolute neighborhood retract (ANR): each factor retracts from this open subset of a polyhedron. As $Z$ embeds by singletons it is finite dimensional. By the local characterization of metric ANRs, $Z$ is an ANR and, being locally compact and finite dimensional, a Euclidean neighborhood retract.

Every nonempty open subset of $Z$ contains a nonempty connected open subset $W$ which is an integral homology manifold of dimension $d\ge2$ without boundary. Indeed choose the preceding product with its first factor in the prescribed open set. Within it, choose a point of $R$ and shrink to a product of connected open subsets lying in one Euclidean chart. The smaller product is an $n$-manifold. The factor theorem for homology manifolds (Raymond 1960, Theorem 6), in its ENR form (Cárdenas et al. 2012, sec. 3), applies to its factors. In particular its first factor $W$ is a homology manifold, with $d=\dim W>1$. No claim that $W$ itself has Euclidean charts is needed.

At configurations of $m$ distinct points in $W$, relative Künneth gives the local integral homology of $\mathbb R^{md}$. These configurations form a nonempty open set meeting $R$, so $md=n$. In particular $n\ge4$ and $d$ is independent of the patch $W$.

#### Singular configurations in a graph.

Any open subset of $F_n(X)$ meeting $F_n(X)\setminus R$ contains an $(n-1)$-dimensional set of points whose local integral homology differs from that of $\mathbb R^n$. If it contains a configuration of size less than $n$, choose a nearby configuration of $n-1$ distinct ordinary points. In disjoint intervals about them, at most one support point can split. This gives $n-1$ half-spaces joined along a common $(n-1)$-dimensional spine: the coordinates are the centers and the separation of the two points in the interval that splits. Along the spine the top local homology has rank $n-2>1$. Alternatively, at an $n$-point configuration containing a vertex of valence $r\ne2$, keep that vertex and move all other support points slightly into edge interiors. The new germ is an $r$-ray star times $\mathbb R^{n-1}$. On its central $(n-1)$-dimensional slice the top local rank is $r-1\ne1$, including zero at an endpoint.

#### The collision locus in a patch of $Z$.

Inside the open set $F_m(W)$, all $m$-point configurations have standard $n$-dimensional local homology. The rest form a closed subset of dimension $$\dim F_{m-1}(W) \le (m-1)d=n-d\le n-2 .$$ Indeed each stratum of $j$ distinct points has local product charts of dimension at most $jd$. The locally closed strata are locally compact and second countable, so are countable unions of compact subsets; the closed sum theorem for metric spaces gives the bound. The graph-side observation now implies that $F_m(W)\subset R$. In particular $F_m(W)$ is a *topological* $n$-manifold.

#### At most two points.

Suppose $m\ge3$. At a support of $m-1$ distinct points in $W$, take disjoint trapping neighborhoods. The nearby $m$-point configurations divide into $m-1$ relatively open sectors according to which neighborhood contains two points. All sectors accumulate at the original support. In a sufficiently small open $n$-ball about it, deletion of $F_{m-1}(W)$ therefore disconnects the ball. A relatively closed set of dimension at most $n-2$ cannot separate an open $n$-ball, by the classical separation theorem (Hurewicz and Wallman 1941). Hence $m=2$ and $n=2d$ is even.

# A singleton cannot have a preimage

Write $h(z)=\chi H_*(Z,Z\setminus\{z\};\mathbb Q)$ for the signed local Euler characteristic. All these homology groups are finite in total dimension: choose $w\ne z$ in one of the patches $W$. At the distinct pair $\{z,w\}$ the local relative Künneth formula shifts the groups at $z$ by the degree of the single local generator at $w$. The resulting groups are finite since $F_2(Z)$ is a finite polyhedron.

Denote the local Euler characteristic in the hyperspace by $e$. For $z\ne w$ the same product chart gives $e(\{z,w\})=h(z)h(w)$, whereas $$e(\{z\})=\frac{h(z)^2+h(z)}{2}.$$ Indeed $F_2(Z)=Z^2/\mathfrak S_2$. For a finite group action, rational cohomology downstairs is the invariant cohomology upstairs (Bredon 1972, Ch. III), both for this space and after removing the singleton orbit. The relative version follows by exactness of rational invariants and the long exact sequences. The transfer applies in Čech cohomology for these locally compact paracompact spaces; the spaces and their punctures are locally contractible, so comparison gives the singular version. In the local graded tensor square the involution is the graded flip. Its Euler supertrace is $h(z)$: distinct basis tensors are exchanged, and a diagonal tensor of a degree-$i$ basis element has even total degree and flip sign $(-1)^i$. The identity has Euler supertrace $h(z)^2$, so averaging proves the formula. When $z$ lies in a patch $W$, $h(z)=(-1)^d$ and $e(\{z\})=+1$ since $F_2(W)\subset R$ and $n$ is even. Thus $h(z)=+1$ on a dense set in $Z$.

Now choose a small open interval $I$ in an edge of $X$. Within $F_n(I)$ the local Euler characteristic at a configuration of $k$ points is $$e_k=\sum_{j=k}^n(-1)^j\binom{j-1}{k-1}.$$ To see this, take disjoint intervals centered at the $k$ points and trap a nonempty part of the configuration in each. The resulting neighborhood is an open cone: dilation is about the respective centers, with maximal normalized displacement as radius. Both the local Euler characteristic at its center and its compactly supported Euler characteristic equal $1-\chi(\text{link})$. Each positive allocation of $j$ points among the $k$ intervals gives one product of open simplices of total dimension $j$. Summing their compactly supported Euler characteristics gives the display. For even $n$, $e_1=0$. For $k\ge2$ the binomial coefficients strictly increase with $j$, so grouping consecutive terms starting at the upper end gives $e_k>0$. Thus $e\ge0$ on $F_n(I)$ and its zero set is exactly the arc of singletons.

Consider the preimage of one such singleton in $F_2(Z)$. If it is a distinct pair, one coordinate, say $z$, has $h(z)=0$. Holding $z$ fixed and varying the other coordinate in a small disjoint open set gives an embedding of that open set in the zero arc. This contradicts the fact that every nonempty open subset of $Z$ has dimension greater than one. If the preimage is $\{z\}$, the diagonal formula gives $h(z)=0$ or $-1$. The first possibility is impossible by the same slice argument, this time choosing a disjoint open set near $z$ whose pairs with $z$ all map into $F_n(I)$. Hence $h(z)=-1$. Choose $w\ne z$ arbitrarily close with $h(w)=+1$. The pair $\{z,w\}$ then has negative Euler characteristic in $F_n(I)$, the final contradiction.

#### AI Usage.

OpenAI Dot developed the proof by comparing graph collision strata with homology-manifold patches and computing the local Euler characteristic on a symmetric square. It checked the source question, the equal-order theorem and the hypotheses of the factor and transfer theorems.

#### AI Reviewers.

An independent OpenAI Dot review checked the source reduction, the homology-manifold factor theorem, the singular-set dimension and separation arguments, and the rational local Euler calculation at diagonal configurations. This was a mathematical review, not a Lean verification.





Bredon, Glen E. 1972. *Introduction to Compact Transformation Groups*. Vol. 46. Pure and Applied Mathematics. Academic Press.





Cárdenas, Manuel, Francisco F. Lasheras, Antonio Quintero, and Dušan Repovš. 2012. “On Manifolds with Nonhomogeneous Factors.” *Central European Journal of Mathematics* 10 (3): 857–62. <https://doi.org/10.2478/s11533-012-0026-6>.





Castañeda, Enrique, and Alejandro Illanes. 2006. “Finite Graphs Have Unique Symmetric Products.” *Topology and Its Applications* 153: 1434–50. <https://doi.org/10.1016/j.topol.2005.04.006>.





Hurewicz, Witold, and Henry Wallman. 1941. *Dimension Theory*. Princeton University Press.





Kallel, Sadok, and Denis Sjerve. 2009. “Remarks on Finite Subset Spaces.” *Homology, Homotopy and Applications* 11 (2). <https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a012.pdf>.





Raymond, Frank. 1960. “Separation and Union Theorems for Generalized Manifolds with Boundary.” *Michigan Mathematical Journal* 7: 7–21. <https://doi.org/10.1307/mmj/1028998337>.





Tuffley, Christopher. 2004. “Connectivity of Finite Subset Spaces of Cell Complexes.” *Pacific Journal of Mathematics* 217 (1): 175–79. <https://arxiv.org/abs/math/0304086>.




