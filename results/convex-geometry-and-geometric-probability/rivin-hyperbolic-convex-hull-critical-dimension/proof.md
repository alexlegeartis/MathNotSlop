# The endpoint question

[Rivin, 2007/2009](https://arxiv.org/pdf/0801.0077v1#page=16) (Question 9.2, preprint p. 16) asks whether a set $S_1\subset\partial\mathbb H^3$ of Hausdorff dimension one can have a finite-volume hyperbolic convex hull. His introduction specifies the nondegenerate regime $0<V(C)<\infty$. Theorem 9.1 gives examples of every subcritical dimension $\beta<1$, using a fixed-ratio Cantor set and ideal tetrahedra, and Section 10 discusses higher-dimensional subcritical examples. We attain the critical endpoint with a nonstationary construction.

**Theorem 1**. For every integer $m\ge1$ there is a compact $S\subset\partial\mathbb H^{2m+1}$ with $\dim_H S=m$ whose hyperbolic convex hull has nonempty interior and finite volume.

# A thin full-dimensional set

Let $\ell_j=2^{-j}(j+1)^{-2}$, $j\ge0$. At stage $j+1$, keep the two intervals of length $\ell_{j+1}$ at the endpoints of every stage-$j$ interval of length $\ell_j$. Their intersections define a compact Cantor set $E\subset[0,1]$. For $\ell_{j+1}<r\le\ell_j$ its $r$-neighborhood satisfies 

$$
|E_r|\le 2^j(\ell_j+2r)\le3(j+1)^{-2}
 =O(\log^{-2}(1/r)).
$$

 To see that its Hausdorff dimension is one, put mass $2^{-j}$ on each stage-$j$ interval. If $\ell_j\le r<\ell_{j-1}$, an interval of length $r$ meets at most $r/\ell_j+2\le10$ stage-$j$ intervals: they have equal length and disjoint interiors. For every $s<1$, $2^{-j}\le C_s\ell_j^s$ and hence the mass is at most $10C_s r^s$. The mass-distribution principle gives dimension at least $s$, and then one. In particular $E$ has zero length.

Embed a rescaled copy of $E\times[0,1]^{m-1}$ into a small bilipschitz chart of the sphere $S^m$ (the zero-dimensional product factor is a point). The product measure yields Hausdorff dimension $m$ by the same ball estimates. Its spherical $r$-neighborhood has area $O(\log^{-2}(1/r))$ by the first-coordinate estimate and boundedness of the remaining coordinates. Add finitely many points so that the resulting compact set $F$ affinely spans the equatorial $\mathbb R^{m+1}$. These points preserve both estimates, since their neighborhoods have area $O(r^m)$.

# Finite volume in the Klein ball

Set $d=2m+1$ and split $\mathbb R^d=\mathbb R^{m+1}\oplus\mathbb R^m$. Take $F$ in the equatorial sphere and let $p_1,\ldots,p_m$ be the positive coordinate unit vectors in the second summand. Put 

$$
S=F\cup\{p_1,\ldots,p_m\},\qquad C=\operatorname{conv}(S)\cap B^d.
$$

 The open unit ball $B^d$ is the Klein model, whose geodesics are Euclidean chords. The affine span of $S$ is all of $\mathbb R^d$, so $C$ has positive volume. Its ideal boundary is exactly $S$: a nontrivial convex combination of distinct unit vectors has norm strictly smaller than one, and compactness ensures every point of the Euclidean convex hull is a finite convex combination. Its ideal dimension is consequently $m$.

For $0<\delta<1/32$, write 

$$
\Omega_\delta=\{\theta\in S^{d-1}:(1-\delta)\theta\in C\}.
$$

 For $x=(1-\delta)\theta\in C$ express $x=(1-\Lambda)w+\sum_i\lambda_i p_i$ with $w\in\operatorname{conv}F$, $\lambda_i\ge0$, and $\Lambda=\sum_i\lambda_i\le1$. Since $\theta\cdot x=1-\delta$, while $x$ is a convex combination of points of $S$, some $u\in S$ satisfies $\theta\cdot u\ge1-\delta$, hence $|\theta-u|\le\sqrt{2\delta}$. There are two cases.

If $u\in F$, then $\theta\cdot p_i\le1/2$ for every $i$. Thus $1-\delta\le1-\Lambda/2$ and $\Lambda\le2\delta$. Write $\theta=(\sqrt{1-|z|^2}\,\eta,z)$ with $\eta\in S^m$, $z\in\mathbb R^m$. The normal part satisfies $|z|\le\Lambda/(1-\delta)\le4\delta$, and $\eta$ is within $O(\sqrt\delta)$ of $F$. The spherical area element in these coordinates is $(1-|z|^2)^{(m-1)/2}d\sigma_m(\eta)\,dz$: the equatorial metric block has scale $1-|z|^2$, and the normal block determinant is $(1-|z|^2)^{-1}$. The area of this group is at most $C\delta^m\sigma_m(F_{C\sqrt\delta})$.

If $u=p_i$, then $\theta\cdot u'\le1/2$ for every $u'\in S\setminus\{p_i\}$, by orthogonality and the distance bound. Consequently $1-\lambda_i\le2\delta$ and $|x-p_i|\le2(1-\lambda_i)\le4\delta$. It follows that $|\theta-p_i|\le5\delta$. The area of each such cap is $O(\delta^{d-1})$. Combining the cases gives 

$$
\sigma_{d-1}(\Omega_\delta)
 =O\left(\frac{\delta^m}{\log^2(1/\delta)}+\delta^{2m}\right).
$$

 The Klein volume density is $(1-|x|^2)^{-(d+1)/2}$: the metric tensor has $d-1$ tangential eigenvalues $(1-|x|^2)^{-1}$ and one radial eigenvalue $(1-|x|^2)^{-2}$. Integrate in polar coordinates. Away from the boundary the density is bounded. Near the boundary set $r=1-\delta$ to obtain an integrable majorant 

$$
C\delta^{-m-1}\left(\delta^m\log^{-2}(1/\delta)+\delta^{2m}\right)
 =\frac{C}{\delta\log^2(1/\delta)}+C\delta^{m-1}.
$$

 The hyperbolic volume is finite, completing the proof.

# Relation to the original and recent results

In dimension three the nonstationary modification also works directly with Rivin's ideal tetrahedron volume estimate (Lemma 9.3). The stage-$j$ gaps have width $O(2^{-j}j^{-3})$; the volume bound $O(g\log(1/g))$ for a gap of width $g$ makes their summed volumes finite. The shell proof above is independent of special ideal-simplex volume formulas and handles all odd dimensions.

[MacMahon, 2026](https://arxiv.org/abs/2604.27291) (Corollary 3.6 and Remark 3.8) proves infinite hull volume in three dimensions for noncircular closed sets of positive one-dimensional Hausdorff measure, and discusses logarithmically sparse sets for which his sufficient condition for infinite volume fails. His Section 4 shows that the condition is not necessary for infinite volume. The present construction instead proves finite, positive volume itself, with zero critical Hausdorff measure in dimension three; it is consistent with those results. We do not assert an even-dimensional endpoint or a characterization of all finite-volume hulls.

# AI Usage

OpenAI Dot developed the construction and checked the original question and nearby literature.

# AI Reviewers

An independent OpenAI Dot review checked the Cantor mass and neighborhood estimates, the two Klein shell cases, full-dimensionality, integrability, and the recent MacMahon comparison. No external peer review or formal kernel verification is claimed.
