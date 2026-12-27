::: slopquestion
For a possibly self-intersecting polytope, is the total volume of the regions enclosed by its facets at most the volume of its convexification?
:::

Let $P$ be a finite closed oriented polyhedral $(n-1)$-cycle in $\mathbb R^n$, $n\ge2$. The positive directional area distribution $S_P$ counts every supplied sheet in its own orientation, with multiplicity. Suppose the normals span $\mathbb R^n$, so the Minkowski convexification $K$ with $S_K=S_P$ exists by balance of the cycle. Let $M$ be the union of all bounded connected components of the complement of the supplied geometric support.

::: theorem
**Theorem 1**. *$|M|\le |K|$.*
:::

The case of coincident opposite sheets is included with their original multiplicities retained. If the cycle is first reduced by cancellation, use its remaining support and area measure. We do not assume the cycle is embedded. The signed winding-volume bound in [@bbmp Theorem 2$''$] does not suffice, since some bounded regions may have zero winding.

# Oriented allocation

Refine the finite collection of facets into a common hyperplane arrangement, subdividing their edges and intersections. Full-dimensional chambers of the arrangement can be grouped into the actual complementary components by crossing uncovered interfaces; a path in the open complement may be perturbed to cross planes transversely away from lower-dimensional faces. There are finitely many components, all but one bounded. The lower-dimensional strata are volume-null. The integer winding $w_i$ on each component is zero on the unbounded component. One construction cones the oriented cycle from a point to an integer $n$-chain whose boundary is the cycle; its multiplicity function is constant off the support. For an open facet patch between components $i,j$, use the reference normal from $i$ to $j$. If $m^+_{ij},m^-_{ij}$ are the numbers of supplied sheets in the two directions, the boundary relation gives $$m^+_{ij}-m^-_{ij}=w_i-w_j.$$ All counts are nonnegative integers. Interfaces whose sides lie in the same component will not be used by the construction. Let $Z$ be the collection of bounded zero-winding components. In the graph of components direct an edge $i\to j$ across a patch whenever $w_i>w_j$. Let $A$ be all predecessors of $Z$ by descending paths (including zero-length paths), and $B$ all successors. If $Z$ is empty use $A=B=\varnothing$. By strict descent, $$A\subset\{w\ge0\},\quad B\subset\{w\le0\},\quad
A\cap\{w=0\}=B\cap\{w=0\}=A\cap B=Z.$$ In particular neither contains the unbounded component. Regard $A,B$ as bounded polyhedral unions up to null sets. Allocate their boundaries with signs $+\partial A$ and $-\partial B$. For $w_i>w_j$, predecessor/successor closure gives $1_A(i)\ge1_A(j)$ and $1_B(i)\le1_B(j)$. Thus each boundary uses zero or one positive sheet, no negative ones. If both use a sheet, then $i\in A\setminus B$, $j\in B\setminus A$, so $w_i\ge1>w_j$ and $w_j\le-1$. The available difference is at least two; hence no overuse. Interchanging $i,j$ handles the negative jump. If $w_i=w_j$, available opposing counts are equal, and at least one of each is present on a genuine separating patch. For positive winding only $A$ can use a sheet, for negative winding only $B$; for zero winding the two membership indicators agree, so a nonzero boundary uses one sheet of each opposing orientation. Again no overuse. This checks directed counts individually, not only their difference. The remaining cycle has winding values $w'_i=w_i-1_A(i)+1_B(i)$, still zero on the unbounded component. Its remaining directed counts are nonnegative. For each integer $k\ge1$, take the bounded polyhedral unions of original components $\{w'\ge k\}$ outward-oriented and $\{w'\le-k\}$ inward-oriented. Across a patch these level boundaries together use exactly $|w'_i-w'_j|$ sheets in the majority orientation, which are available. There are only finitely many nonempty levels. Every original bounded component is covered: zero-winding ones are in $A\cap B$, and if not in $A\cup B$ the winding is nonzero and unchanged. Consequently the collection of allocated regions $Q_j$ with signs $\varepsilon_j\in\{\pm1\}$ satisfies $$|M|\le\sum_j|Q_j|,\qquad
\sum_j S_{\partial Q_j,\varepsilon_j}\le S_P.$$ These are measure inequalities, checked locally on each patch, including coincident sheets. Regions may overlap, which is harmless.

# Volume bound

Discard zero-volume regions and reflect each inward-oriented region centrally, preserving its volume and turning its assigned direction distribution into its outward area measure. Let $K_j$ be the convexification of the resulting bounded polyhedral union $Q_j$. Its normal distribution is balanced and spanning, since for any unit $v$ the divergence theorem applied to $(x\cdot v)v$ gives a positive volume integral, so not every normal is perpendicular to $v$. The anisotropic isoperimetric inequality gives $|Q_j|\le |K_j|$. For completeness, with $0\in K_j$, Brunn--Minkowski for $Q_j+tK_j$ and the polyhedral first variation give $$n|Q_j|^{(n-1)/n}|K_j|^{1/n}
\le\int h_{K_j}\,dS_{Q_j}=n|K_j|.$$ The first variation holds for finite polyhedral unions: away from their codimension-two skeleton, the increment is the facet area times $t h_{K_j}$, while the $O(t)$ neighborhoods of that skeleton contribute $O(t^2)$. This is precisely the standard convexification inequality of the source. Let $L$ be the Blaschke sum, $S_L=\sum_jS_{K_j}$. Kneser--Süss gives $|L|^{(n-1)/n}\ge\sum_j|K_j|^{(n-1)/n}$ and hence $|L|\ge\sum_j|K_j|$. Since $S_L\le S_K$, mixed-volume monotonicity (or [@bbmp Lemma 1]) yields $|L|\le|K|$. Indeed translate $K$ to contain zero and apply $$n|L|^{(n-1)/n}|K|^{1/n}\le\int h_K\,dS_L\le n|K|.$$ Combining gives $|M|\le\sum_j|Q_j|\le\sum_j|K_j|\le|L|\le|K|$, as required. If a bounded zero-winding component exists, the first inequality is strictly wasteful since it lies in both $A$ and $B$. We make no general equality classification or claim about the full convex hull in higher dimensions, and do not address the separate preceding rectifiable-curve conjecture.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the directed winding-cell closure and multiplicity-preserving boundary allocation. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked the exact original area convention, equal-winding and opposing-sheet cases, residual level cover, and mixed-volume bound.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
