# Three comparison questions

For nonempty compact metric spaces $X,Y$, let $$D(X,Y)=\tfrac12\inf_{f,g}\ \sup_{x\in X,\ y\in Y}
       |d_X(x,g(y))-d_Y(f(x),y)|,$$ where $f:X\to Y$, $g:Y\to X$ need not be continuous. The supremum is their *codistortion*. Bauer and Mémoli (Bauer and Mémoli 2023, sec. 4.1, Further insights and questions, items 2, 3, 7) ask:

> Does $D=d_{\mathrm{GH}}$ for compact ultrametric spaces? Is single linkage nonexpansive for $D$? Can the known bound $d_B\le4D$ for Vietoris–Rips persistence be improved to $d_B\le2D$?

We use the diameter parameter for the Rips filtration, complexes including their edges at the threshold, and coefficients in a fixed field. The first question has an affirmative answer; the other two have sharp negative answers.

# The periodic part of a pair of maps



**Theorem 1**. *If $X,Y$ are compact ultrametric spaces, then $D(X,Y)=d_{\mathrm{GH}}(X,Y)$.*





*Proof.* Suppose first that both spaces are finite. Fix $f,g$ of codistortion $\delta$. Then $$d_X(x,gf(x))\le\delta,\qquad d_Y(y,fg(y))\le\delta.$$ Define $S:X\sqcup Y\to X\sqcup Y$ by $S|_X=f$, $S|_Y=g$. On the stable image $C=\bigcap_{m\ge0}S^m(X\sqcup Y)$, which consists of its periodic points, $S$ is a permutation. Consequently $f:X_0\to Y_0$ and $g:Y_0\to X_0$ are bijections, where $X_0=C\cap X$, $Y_0=C\cap Y$. Every $gf$-orbit reaches $X_0$. Successive points are at distance at most $\delta$, so the ultrametric inequality puts the entire orbit within $\delta$ of its initial point. Thus $X_0$ is a $\delta$-net, as is $Y_0$.

Fix $x,x'\in X_0$. Set $A=d_X(x,x')$ and $B=d_Y(fx,fx')$. If $A>\delta$, then $d_X(x,gfx')=A$, so codistortion at $(x,fx')$ gives $|A-B|\le\delta$. If $B>\delta$, take $y=g^{-1}(x')$ in $Y_0$. Since $d_Y(y,fx')\le\delta$, one has $d_Y(fx,y)=B$, and codistortion at $(x,y)$ gives the same conclusion. If $A,B\le\delta$, the bound holds automatically. Thus the graph of $f$ on the periodic part has distortion at most $\delta$.

Choose nearest-point retractions $p:X\to X_0$ and $q:Y\to Y_0$, breaking ties with a fixed total order on each target. Both are nonexpansive. Indeed, if $\ell=d_X(x,x')$ is smaller than the distance of either point to $X_0$, the two distance lists to $X_0$ coincide, so $px=px'$. Otherwise both displacements are at most $\ell$, giving $d_X(px,px')\le\ell$. The same proof applies to $q$.

Pull back the core graph to a correspondence $$R=\{(x,y)\in X\times Y:\ f(px)=q(y)\}.$$ For two pairs of $R$ let $A,B$ denote their distances in $X,Y$ and $A_0,B_0$ the distances after the retractions. Then $A_0\le A$, $B_0\le B$ and $|A_0-B_0|\le\delta$. If $A>\delta$, the $\delta$-bound on both displacements gives $A_0=A$, whence $A-B\le\delta$. If $A\le\delta$ this also holds. Interchanging $A,B$ proves that $R$ has distortion at most $\delta$. The correspondence formula for $d_{\mathrm{GH}}$ gives $d_{\mathrm{GH}}\le D$; the reverse inequality holds in general. For compact spaces take finite nets. They converge in $d_{\mathrm{GH}}$, hence also in the metric $D\le d_{\mathrm{GH}}$ (Bauer and Mémoli 2023); the finite result gives equality in the limit. ◻



# Sharp failures of improved stability

Let $\mathrm{SL}(X)$ denote single linkage on a finite space: the distance between two points is the minimum over connecting chains of their largest edge length. Write $\mathrm{dgm}_k(X)$ for the persistence diagram of $\mathrm{VR}(X)$ in degree $k$.



**Theorem 2**. *The best universal constants $L$ and $C_k$ in $$D(\mathrm{SL}(X),\mathrm{SL}(Y))\le LD(X,Y),\qquad
 d_B(\mathrm{dgm}_k(X),\mathrm{dgm}_k(Y))\le C_kD(X,Y)$$ for finite metric spaces are $L=2$ and $C_k=4$ for every $k\ge0$.*





*Proof.* Bauer–Mémoli give $D\le d_{\mathrm{GH}}\le2D$ (Bauer and Mémoli 2023). Single linkage does not increase $d_{\mathrm{GH}}$ (Carlsson and Mémoli 2010): a correspondence between two spaces lets one lift a chain vertex by vertex, with the largest edge enlarged by at most the distortion. Applying this in both directions gives the asserted $d_{\mathrm{GH}}$ inequality and hence $L\le2$. The usual Rips stability bound $d_B\le2d_{\mathrm{GH}}$ (Chazal, Silva, and Oudot 2014) gives $C_k\le4$.

For $k=0$ take $X=\{0,4\}$ and $Y=\{0,1,3,4\}$ in the real line with the induced metrics. Inclusion and projection to a nearest endpoint have codistortion at most 1. A smaller value would give codistortion zero since distances are integers; this would force $fg(y)=y$ for all $y$, contrary to cardinality. Thus $D(X,Y)=1/2$. The single-linkage diameters are 4 and 2, respectively. By Theorem <a href="#ultra" data-reference-type="ref" data-reference="ultra">1</a> and the $d_{\mathrm{GH}}$ diameter bound, $D(\mathrm{SL}(X),\mathrm{SL}(Y))\ge1$. The upper bound shows equality. The finite degree-zero bars of $X$ and $Y$ start at zero and end at $4$ and at $1,1,2$, respectively. Matching the longest two and sending the others to the diagonal has cost 2. Sending the bar ending at 4 to the diagonal also costs 2, and it has no cheaper partner. Thus the bottleneck distance is 2.

For $k\ge1$, take $k+1$ disjoint copies of $\{0,10\}$ in $X$ and $\{0,1,9,10\}$ in $Y$. Distances within a copy come from the line and all cross-copy distances are 5. This defines metrics since the largest within-copy distance is 10. Blockwise inclusion and nearest-endpoint projection again give $D=1/2$, using integrality and cardinality for the reverse bound. Below scale 5 a Rips complex is a disjoint union of vertices and intervals and has no positive homology. From scale 5 onward it is the join of all within-copy complexes. In $X$ this is the join of $k+1$ two-point sets, a $k$-sphere, until scale 10, when it becomes a simplex. For $5\le r<8$, each $Y$-block consists of two disjoint edges, so its join has the homotopy type of the same sphere and the complex is constant on that interval. At scales $8\le r<9$ each block is a path, at $9\le r<10$ it consists of two triangles sharing an edge, and thereafter it is a simplex. Their joins are contractible. The sole degree-$k$ bars are therefore $[5,10)$ and $[5,8)$. Matching costs 2; deleting the longer one costs $5/2$. This gives the sharp ratio 4. ◻



# Related Work

Bauer and Mémoli (Bauer and Mémoli 2023) established the general factor-two comparison with $d_{\mathrm{GH}}$ and asked whether its loss can be eliminated for ultrametrics or reduced in persistence estimates. The older single-linkage and Rips stability results (Carlsson and Mémoli 2010; Chazal, Silva, and Oudot 2014) use $d_{\mathrm{GH}}$, not codistortion alone. Our result concerns the infimum of *codistortion*; the distinct modified distance obtained by discarding codistortion and keeping only the separate distortions is not used.

# AI Usage

OpenAI Dot developed the periodic-core correspondence and the sharp finite counterexamples, including the join construction in higher homological degrees.

# AI Reviewers

An independent OpenAI Dot review checked the two distortion comparisons on the finite periodic core, the ultrametric retraction and compact limit, and the sharp single-linkage and Rips constants, including the joined examples in every degree. No human or proof-assistant verification is claimed.





Bauer, Ulrich, and Facundo Mémoli. 2023. “Codistortion and Gromov–Hausdorff Distance.” In *Topological Data Analysis and Applications (Dagstuhl Seminar 23192)*, edited by Ulrich Bauer, Vijay Natarajan, and Bei Wang, 13:86–88. Dagstuhl Reports 5. Schloss Dagstuhl. <https://doi.org/10.4230/DagRep.13.5.71>.





Carlsson, Gunnar, and Facundo Mémoli. 2010. “Characterization, Stability and Convergence of Hierarchical Clustering Methods.” *Journal of Machine Learning Research* 11: 1425–70. <https://www.jmlr.org/papers/v11/carlsson10a.html>.





Chazal, Frédéric, Vin de Silva, and Steve Oudot. 2014. “Persistence Stability for Geometric Complexes.” *Geometriae Dedicata* 173: 193–214. <https://doi.org/10.1007/s10711-013-9937-z>.




