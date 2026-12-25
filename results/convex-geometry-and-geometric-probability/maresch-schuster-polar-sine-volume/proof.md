## The polar extremum

Maresch and Schuster (Maresch and Schuster 2012) pose two reverse volume extremum conjectures at the end of Section 4. We settle the first:

> Among even isotropic measures, $V(S_\mu^*)$ is maximized precisely by cross measures. *[Maresch--Schuster (2011), author manuscript, p. 14, Conjecture after Theorem 4.3 (polar clause).](https://dmg.tuwien.ac.at/schuster/sine.pdf#page=14)*

Let $\mu$ be a positive finite even measure on $S^{n-1}$, normalized by $\int uu^T\,d\mu(u)=I$. Its total mass is $n$. Define the body $S_\mu$ by support function $$h_\mu(x)=\int\sqrt{|x|^2-(x\cdot u)^2}\,d\mu(u).$$ Its polar is denoted by $S_\mu^*$. A cross measure is $\nu=\frac12\sum_{i=1}^{n}(\delta_{e_i}+\delta_{-e_i})$, where $(e_i)$ is any orthonormal basis.

::: theorem
**Theorem 1**. *For every $n\ge2$, $$V(S_\mu^*)\le V(S_\nu^*),$$ with equality if and only if $\mu$ is a cross measure.*
:::

The original paper treats $n\ge3$; our proof also covers $n=2$. In fact, for uniform $X\in S^{n-1}$, all positive integer moments of $n-h_\mu(X)$ are bounded above by those of $n-h_\nu(X)$, strictly at the second moment unless $\mu$ is a cross measure.

## An isotropic graph bound

Allow finite multigraphs with loops (each loop contributes twice to degree). Give each edge an orientation and a real matrix $A_e$ of Euclidean operator norm at most one; reversing orientation transposes the matrix. At vertices put unit-vector variables $u_v$ integrated with respect to $\mu$. Each edge $v w$ contributes the scalar $u_v^TA_eu_w$, also for loops.

::: lemma
**Lemma 1**. *On a connected graph with all degrees even, the absolute value of the integral of the product of its edge factors is at most $n$. In the anchored version, one vertex of degree two is not integrated; its two incidences carry arbitrary, independent vectors $x,y$ in place of its unit vector. Then the absolute value is at most $|x||y|$.*
:::

::: proof
*Proof.* Prove both versions by joint induction on the number of integrated vertices. One unanchored vertex has only loops, and the bound is its mass $n$. The only anchor-only case is a loop, interpreted as $x^TAy$, giving the other base case.

If the graph has two edge-disjoint spanning trees, discard the remaining factors in absolute value (bounded by one). In the anchored case, each tree uses exactly one of the two anchor incidences, so neither prescribed vector is discarded. Apply Cauchy--Schwarz to the products on the two trees. Integrating a squared tree product from its leaves toward the root uses $$\int (p^TAu)^2\,d\mu(u)=|A^Tp|^2\le |p|^2.$$ Thus its integral is at most $n$ in the unanchored version. Rooting at the anchor gives bounds $|x|^2$ and $|y|^2$ for the two tree products in the anchored version. Cauchy--Schwarz proves the conclusions.

Otherwise the Nash-Williams--Tutte theorem (Nash-Williams 1961; Tutte 1961) gives a partition into $r$ nonempty parts with at most $2r-3$ edges crossing parts. The contracted quotient is connected and every degree is positive and even. If $t$ parts have degree two then $$4r-2t\le 2(2r-3),$$ so at least three parts have degree two. Choose such a part $B$, excluding the anchor's part, if any. Its induced graph is connected: each internal component would itself have at least two cut edges (even degrees, connectivity), while $B$ has exactly two cut edges total.

Integrate the vertices of $B$ first, viewing the two external ends of its cut edges as the two incidences of a new anchor. The anchored induction bound applies because $B$ has strictly fewer integrated vertices than the original graph; in the anchored case there are at least two other parts, one not containing the old anchor. Its bilinear integral in the two external vectors has the form $p^TMq$ with $\|M\|\le1$. Replace $B$ by a single edge carrying $M$, possibly a loop. The remaining graph is connected and Eulerian, with fewer integrated vertices. An old anchor incidence remains prescribed; both cut ends cannot belong to that anchor since otherwise $B$ and the anchor would form a separate component (there are at least three parts). The appropriate induction bound proves the result. ◻
:::

## Gaussian pairings and the extremum

For $j\ge1$ put $A_j^\mu(X)=\int(X\cdot u)^{2j}\,d\mu(u)$. We claim that for any positive integers $j_1,\ldots,j_\ell$, $$\mathbb E\prod_{i=1}^\ell A_{j_i}^\mu(X)
\le \mathbb E\prod_{i=1}^\ell A_{j_i}^\nu(X).       \tag{1}$$ Indeed, let $Y=RX$ be a standard Gaussian vector, with $R$ independent of $X$. Wick's formula expands $\mathbb E\prod_i(Y\cdot u_i)^{2j_i}$ into a sum over all pairings of its labeled factors. Each term defines a multigraph on the $\ell$ vector variables, whose degrees are $2j_i$, and whose edge factors are $u_i\cdot u_k$. For a pairing graph with $c$ connected components, the lemma bounds its integral by $n^c$ in absolute value. For the cross measure, the integral is exactly $n^c$: each component must choose a common orthonormal axis, with $n$ choices, and the signs cancel because every vertex has even degree. Termwise comparison and division by the common positive radial moment $\mathbb E R^{2\sum_i j_i}$ give (1).

If $\mu$ is not a cross measure, there are supported unit vectors $u,v$ with $0<|u\cdot v|<1$: otherwise all supporting lines are mutually orthogonal, and isotropy and evenness force exactly $n$ axes of mass one, split equally between antipodes. By continuity and the definition of support, $$\iint(u\cdot v)^4\,d\mu(u)d\mu(v)
<
\iint(u\cdot v)^2\,d\mu(u)d\mu(v)=n .$$ This is the value of one Wick pairing for $\ell=2,j_1=j_2=2$, namely the graph with four parallel edges. Its cross value is $n$. Since all other pairing values are bounded above by their cross values, (1) is strict for this choice.

The binomial expansion on $[0,1]$ is $\sqrt{1-t}=1-\sum_{j\ge1}b_j t^j$ with every $b_j>0$ and $\sum_jb_j=1$. Hence $$G_\mu(X):=n-h_\mu(X)=\sum_{j\ge1}b_jA_j^\mu(X).$$ Isotropy gives $A_1^\mu(X)=1$ and $0\le A_j^\mu(X)\le1$. In particular $0\le G_\mu\le1$. Expanding any positive integer power of $G_\mu$ into nonnegative terms and using (1) yields the asserted moment comparison; the term $b_2^2\mathbb E(A_2^\mu)^2$ gives strictness in the second moment unless $\mu$ is cross. By the polar-coordinate volume formula, $$V(S_\mu^*)=\kappa_n\,\mathbb E(n-G_\mu)^{-n}.$$ The uniformly convergent series $$(n-G_\mu)^{-n}=n^{-n}\sum_{r=0}^\infty
\binom{n+r-1}{r}(G_\mu/n)^r$$ has positive coefficients. The moment comparison proves the theorem, including equality.

## Related work and scope

Maresch--Schuster proved asymptotically optimal reverse inequalities, and Guo--Leng (Guo and Leng 2015) extended such estimates to $L_p$-sine transforms. Li--Xi--Zhang (Li, Xi, and Zhang 2017) consider a broader Grassmannian transform with sharp cases when the subspace dimension divides the ambient dimension, not the hyperplane case $n-1$ in $n\ge3$. The full article access was limited in the priority check. Our argument uses the classical Nash-Williams--Tutte theorem and Wick's formula, rather than a new spanning-tree theorem. No exact earlier resolution of the polar conjecture was identified in targeted modern-literature and solved-problem searches; we make no absolute priority claim. The other clause, minimization of $V(S_\mu)$, does not follow from a polar-volume comparison and is not proved here.

## AI Usage {#ai-usage .unnumbered}

OpenAI Dot (Astra 6.2 Ultra) discovered the moment comparison and graph contraction proof, checked the exact primary statement and investigated priority. No proof-assistant formalization is claimed.

## AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot root reviewer independently verified the anchored degree-two reduction, two-tree integration, Wick comparison, and strict equality argument.

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-gl .csl-entry}
Guo, Lujun, and Gangsong Leng. 2015. "Volume Inequalities for the Lp-Sine Transform of Isotropic Measures." *Bulletin of the Korean Mathematical Society* 52: 837--49. <https://doi.org/10.4134/BKMS.2015.52.3.837>.
:::

::: {#ref-kravatskiy2026slop .csl-entry}
Kravatskiy, Alexey, and Ivan Oseledets. 2026. "SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale." <https://mathnotslop.github.io/overview/>.
:::

::: {#ref-lxz .csl-entry}
Li, Ai-Jun, Dongmeng Xi, and Gaoyong Zhang. 2017. "Volume Inequalities of Convex Bodies from Cosine Transforms on Grassmann Manifolds." *Advances in Mathematics* 304. <https://doi.org/10.1016/j.aim.2016.09.007>.
:::

::: {#ref-ms .csl-entry}
Maresch, Gabriel, and Franz E. Schuster. 2012. "The Sine Transform of Isotropic Measures." *International Mathematics Research Notices*, no. 4: 717--39. <https://doi.org/10.1093/imrn/rnr035>.
:::

::: {#ref-nw .csl-entry}
Nash-Williams, C. St. J. A. 1961. "Edge-Disjoint Spanning Trees of Finite Graphs." *Journal of the London Mathematical Society* 36: 445--50. <https://doi.org/10.1112/jlms/s1-36.1.445>.
:::

::: {#ref-tutte .csl-entry}
Tutte, W. T. 1961. "On the Problem of Decomposing a Graph into n Connected Factors." *Journal of the London Mathematical Society* 36: 221--30. <https://doi.org/10.1112/jlms/s1-36.1.221>.
:::
:::
