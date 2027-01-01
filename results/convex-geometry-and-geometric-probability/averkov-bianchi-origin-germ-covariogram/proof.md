# Generic convex bodies are determined by the local covariogram (2007)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 25 December 2026; revised 1 January 2027.

**Abstract.** We prove the higher-dimensional assertion asked by Gennadiy Averkov and Gabriele Bianchi (2007): in every dimension \(d\ge3\), a Baire-generic convex body is determined among all convex bodies, up to translation and point reflection, by its covariogram on any neighborhood of the origin. For a dense class of polytopes, the second directional coefficient recovers unoriented ridge weights; a trace identity then fixes their relative orientations. Compactness extends the uniqueness from this dense class to a residual family.

For a convex body \(K\subset\mathbb R^d\), meaning a compact convex set with nonempty interior, let
\[
g_K(x)=|K\cap(K+x)|.
\]
Averkov and Bianchi [1, Theorem 4(ii)] proved that most planar convex bodies are determined up to translation and point reflection by their covariogram on a neighborhood of the origin. Theorem 4(i) deals instead with a neighborhood of the boundary of the difference body in arbitrary dimensions. Immediately thereafter the authors ask whether their origin-neighborhood result extends to higher dimensions:

> It is an open question whether Theorem 4(ii) can be carried over to convex bodies of higher dimensions.

Averkov and Bianchi [1, p. 617, following Theorem 4(ii)]; also [the preprint, p. 5, after Theorem 6(II)](https://arxiv.org/pdf/math/0702892v1#page=5).

**Theorem.** For every \(d\ge3\), there is a dense residual subset of the Hausdorff space of convex bodies in \(\mathbb R^d\) such that, if \(K\) belongs to this subset and \(H\) is any convex body with \(g_H=g_K\) on a neighborhood of zero, then \(H=K+a\) or \(H=-K+a\) for some \(a\in\mathbb R^d\).

*Proof.* The idea is to recover unoriented interactions of pairs of facets from the second directional coefficient of the local covariogram. For a carefully chosen dense family of polytopes, these interactions determine the orientation of all facets together. A compactness argument then passes from this dense family to a residual family of arbitrary convex bodies.

## The directional coefficients

The right derivative of \(g_K(tu)\) at \(t=0\), for each unit \(u\), is \(-b_K(u)\), where \(b_K(u)\) is the \((d-1)\)-volume of the orthogonal projection of \(K\) onto \(u^\perp\). This follows by integrating the overlap lengths \((\ell(y)-t)_+\) on the parallel chords: for \(t>0\), the difference quotient of the loss of chord length lies in \([0,1]\) on the projection. Every point in the interior of the projection has a positive chord length, while the boundary has zero \((d-1)\)-volume. Dominated convergence gives the derivative; see [1, Eq. (2)]. Equal origin germs thus give equal volume and brightness in every direction. If \(S_K\) denotes the surface area measure, Cauchy's projection formula [8, Appendix A] is
\[
b_K(u)=\tfrac12\int_{S^{d-1}}|u\cdot v|\,dS_K(v).
\]
The cosine transform is injective on even finite measures, so \(S_K+S_{-K}\) is determined by the germ. Equivalently, identical brightnesses determine the same Blaschke body ([4, Eqs. (5), (7), (9), arXiv v1 pp. 7–8]).

For a polytope \(P=\{z:v_i\cdot z\le h_i,\ i\in I\}\), take the actual distinct outer unit facet normals \(v_i\), with facet areas \(A_i\). Write \(V(h)\) for the volume as a function of the offsets at fixed normals. In a neighborhood of this offset vector the facets remain actual, and \(V\) is \(C^2\), including at nonsimple polytopes. Its gradient is \(A\). Let \(M\) be its Hessian. Izmestiev's theorem gives, for distinct \(i,j\),
\[
M_{ij}=
\begin{cases}
|F_i\cap F_j|_{d-2}/\sqrt{1-(v_i\cdot v_j)^2}, & F_i,F_j\text{ share a ridge},\\
0,&\text{otherwise}.
\end{cases}
\]
Thus off-diagonal entries are nonnegative, and opposite parallel facets have zero mutual entry. Translation invariance gives
\[
\sum_j M_{ij}(v_j\cdot w)=0\qquad (i\in I,\ w\in\mathbb R^d).
\tag{1}
\]
These properties follow from Izmestiev [12, Theorem 2.4 and Appendix A.3], reversing the sign of his matrix.

The translated intersection \((P-tx/2)\cap(P+tx/2)\) has offsets \(h_i-t|v_i\cdot x|/2\) for \(t\ge0\). Taylor's theorem at the original offsets therefore gives
\[
g_P(tx)=|P|-\tfrac t2\sum_i A_i|v_i\cdot x|
+\tfrac{t^2}{8}\sum_{i,j} M_{ij}|v_i\cdot x||v_j\cdot x|+o(t^2).
\tag{2}
\]
The second term in \(t^2\) is a piecewise quadratic function of \(x\), not an ordinary Hessian of \(g_P\) at zero.

## Determining a dense class of polytopes

Call \(P\) good if its actual unit normals \(u_i\) are pairwise nonparallel, every distinct triple is linearly independent, and \(u_i\cdot u_j>0\) whenever facets \(i,j\) share a ridge.

Suppose \(P\) is good and \(H\) has the same local covariogram. The even area measure of \(H\) is concentrated on \(\{\pm u_i:i\in I\}\), because the even area measure of \(P\) is concentrated there. Positivity gives the same concentration for \(S_H\) itself. By the discrete Minkowski existence theorem and Minkowski uniqueness [15, §§8.1–8.2]; [5, Theorem 9.2.3], \(H\) is a polytope: the positive atoms of its area measure satisfy the centroid condition on the sphere and are not contained in a closed hemisphere, since the measure comes from a full-dimensional body. The polytope with these facet masses therefore exists and differs from \(H\) only by a translation. Index its actual facet normals by \(p\in J\) and write them \(s_p u_{\iota(p)}\), where \(s_p\in\{-1,1\}\) and \(\iota(p)\in I\). There may be one or both facets at an antipodal pair; no orientation has yet been inferred. Let \(P_{ij}\) and \(H_{pq}\) denote the two volume Hessian matrices. Group the competitor's Hessian by setting
\[
C_{ij}=\sum_{\substack{p,q\in J\\\iota(p)=i,\ \iota(q)=j}}H_{pq}.
\]
Opposite parallel facets have no shared ridge, so \(\sum_i C_{ii}=\sum_p H_{pp}\).

For each \(x\), equality of the local covariograms gives equality of the right-side Taylor expansions (2). Their constants, linear coefficients and quadratic coefficients are consequently equal: for a fixed \(x\), subtracting the expansions and multiplying the resulting remainder quotient by \(t\), then taking \(t\downarrow0\), first identifies the linear terms, and taking the limit without that factor identifies the quadratic terms. Thus the symmetric matrix \(D=C-P\) satisfies
\[
Q(x):=\sum_{i,j}D_{ij}|u_i\cdot x|\,|u_j\cdot x|=0
\qquad (x\in\mathbb R^d).
\tag{3}
\]

**Coefficient recovery.** If the normals satisfy the pairwise and triple conditions, (3) implies \(D_{ij}=0\) for \(i\ne j\) and \(\sum_iD_{ii}=0\).

To see this, set \(L_i(x)=u_i\cdot x\). The right derivative of \(|a+tb|\) at zero equals \(|b|\) for \(a=0\), \(b\) for \(a>0\), and \(-b\) for \(a<0\). Adding the right derivatives in opposite directions yields \(2|b|\) if \(a=0\), and zero otherwise.

Choose \(x\in\ker L_i\) outside the other normal hyperplanes. By symmetry of \(D\), adding the right directional derivatives of \(Q\) in \(w\) and \(-w\) gives
\[
4|L_i(w)|\sum_jD_{ij}|L_j(x)|=0.
\]
Choose \(w\) with \(L_i(w)\ne0\). All restrictions \(L_j|_{\ker L_i}\), \(j\ne i\), are nonzero by pairwise nonparallelism. Their zero sets are proper subspaces, and their finite union has empty interior in \(\ker L_i\). Continuity therefore extends
\(\sum_jD_{ij}|L_j(x)|=0\) to all \(x\in\ker L_i\).

For \(j\ne i\), choose \(x\in\ker L_i\cap\ker L_j\) avoiding all other kernels. This is possible because each other \(L_k\) is nonzero on this intersection by triple independence. Choose \(w\in\ker L_i\) with \(L_j(w)\ne0\). The sum of the two opposite right derivatives of the last vanishing function is
\(2D_{ij}|L_j(w)|\), since the \(i\)-term vanishes along the entire line and no other term has a jump. Hence \(D_{ij}=0\). The remaining diagonal quadratic identity gives \(\sum_iD_{ii}|u_i\cdot x|^2=0\). Evaluate it on the standard orthonormal basis and sum: since \(\|u_i\|=1\), this gives \(\sum_iD_{ii}=0\). This proves the coefficient recovery.

**Orientation recovery.** Write \(c_{ij}=u_i\cdot u_j\). For any ridge of \(H\) connecting \(p\ne q\), its weight \(H_{pq}>0\) and \(\iota(p)\ne\iota(q)\), because parallel facets do not share ridges. All entries grouped into \(C_{\iota(p),\iota(q)}\) are nonnegative. It follows that \(P_{\iota(p),\iota(q)}>0\) and consequently \(c_{\iota(p),\iota(q)}>0\) by goodness.

Taking \(w=u_i\) in (1) for the first polytope and summing gives \(\sum_{i,j}P_{ij}c_{ij}=0\). The off-diagonal and trace identities for \(C-P\) (using \(c_{ii}=1\)) imply
\[
0=\sum_{i,j}C_{ij}c_{ij}
 =\sum_{p,q}H_{pq}c_{\iota(p),\iota(q)}.
\]
Taking \(w=s_pu_{\iota(p)}\) in (1) for the second polytope and summing gives the same identity with \(s_ps_q\) inserted. Subtracting,
\[
0=\sum_{p,q}(1-s_ps_q)c_{\iota(p),\iota(q)}H_{pq}.
\tag{4}
\]
Diagonal terms vanish. All remaining terms are nonnegative, and any ridge term with opposite signs would be strictly positive. Thus the signs at each ridge's endpoints are equal. The facet-adjacency graph is connected: after translating an interior point to the origin, it is the vertex-edge graph of the polar polytope ([12, proof of Theorem 2.4]; Balinski [2, p. 432]). Hence every actual facet has the same sign.

The equality of even area measures now determines the actual area measure. If the common sign is \(+1\), the reflected normals \(-u_i\) are absent in both polytopes; equality of their antipodal-pair masses gives equality of the individual masses at \(u_i\). Outside the selected normal set both measures are zero. If the common sign is \(-1\), the same reasoning gives \(S_H=S_{-P}\). Since these measures have finite supports, equality of all singleton masses implies equality on every Borel set. Minkowski uniqueness [15, §8.1]; [5, Theorem 2.5.11] finishes the proof for good polytopes.

## Density and residuality

Smooth strictly convex bodies are dense in the Hausdorff space by Firey’s approximation theorem [7]; see the formulation with positive curvature, [5, Theorem 8.1.10] ([author manuscript p. 309](https://www.renyi.hu/~carlos/Book-Brunn-Minkowski.pdf#page=323)). Fix such a body \(L\) contained in the ball of radius \(R>0\) about the origin. Arbitrarily fine finite nets of the unit sphere can be chosen to satisfy the pair and triple conditions: perturb a finer finite net successively, at each step avoiding the spans of at most two previously chosen unit vectors. These are finitely many proper subspaces of \(\mathbb R^d\) since \(d\ge3\). Their union has empty interior, and its intersection with the sphere has empty relative interior, as follows by normalizing nearby nonzero vectors. Choosing the perturbations small preserves the net property. The largest-index vector of any new pair or triple is outside the span of the earlier ones.

For such an \(\eta\)-net \(U\), with \(0<\eta\le1/2\), circumscribe \(L\) by
\[
P_U=\bigcap_{u\in U}\{x:u\cdot x\le h_L(u)\}.
\]
It contains \(L\). For \(x\in P_U\setminus\{0\}\), choose \(u\in U\) within \(\eta\) of \(x/\|x\|\). Then
\(\|x\|\le h_L(u)+\eta\|x\|\le R+\eta\|x\|\),
so \(\|x\|\le2R\). Thus the intersection is a full-dimensional compact convex polytope. Every selected direction is an actual facet: at its supporting contact point on \(L\), the other selected inequalities are strict, since \(L\) has a unique unit supporting normal at each boundary point.

For any unit \(w\), choose \(u\in U\) with \(\|w-u\|<\eta\). The support function is \(R\)-Lipschitz on the sphere, since it is the maximum of \(w\cdot y\) over \(y\in L\). Hence for every \(x\in P_U\),
\[
 w\cdot x\le h_L(u)+2R\eta\le h_L(w)+3R\eta.
\]
This implies \(d_H(P_U,L)\le3R\eta\). Indeed, if \(x\notin L\), let \(y\in L\) be a nearest point of \(L\) to \(x\), and put \(w=(x-y)/\|x-y\|\). The Hilbert projection theorem for the closed convex set \(L\) gives \((x-y)\cdot(z-y)\le0\) for all \(z\in L\), so \(h_L(w)=w\cdot y\) and the displayed inequality bounds \(\|x-y\|\).

It remains to show that sufficiently fine nets also give acute ridge neighbors. The set of points \(x\) for which there are unit vectors \(u,v\) with
\[
u\cdot x=h_L(u),\qquad v\cdot x=h_L(v),\qquad u\cdot v\le0
\]
is closed: it is the projection onto \(x\) of a closed set with compact sphere factors. It is disjoint from \(L\), since on \(L\) two supporting unit normals at one point must be the same. Compactness of \(L\) therefore gives a fixed \(\delta>0\) such that this closed set avoids the closed \(\delta\)-neighborhood of \(L\). Choose the net sufficiently fine that \(3R\eta\le\delta\). At every shared ridge of \(P_U\) the two selected normals touch the same point \(x\in P_U\), so they have positive inner product. Thus \(P_U\) is good. Since \(L\) approximates an arbitrary convex body and \(P_U\) approximates \(L\), good polytopes form a dense family.

For the residual conclusion let \(\bar K=K-\operatorname{centroid}(K)\) and, for positive integers \(k,m\), introduce the exceptional set \(E_{k,m}\) of bodies \(K\) for which there exists a centered convex body \(H\) with \(g_H=g_K\) on the ball of radius \(1/k\) and
\[
d_H(H,\bar K)\ge 1/m,\qquad d_H(H,-\bar K)\ge 1/m.
\tag{5}
\]
We prove that \(E_{k,m}\) is closed. Let \(K_j\to K\) in the Hausdorff metric with witnesses \(H_j\). The common origin data give equal volume and brightness for \(K_j,H_j\). For all sufficiently large \(j\) the volumes lie in some interval \([v,V]\) with \(v>0\), and all brightnesses are bounded by some \(B>0\), because the \(K_j\) are uniformly bounded.

Write \(a_1,\ldots,a_d>0\) for the principal semi-axes of a John ellipsoid of \(H_j\) with center \(c\). John’s inclusions \(E\subset H_j\subset c+d(E-c)\) [5, Theorem 6.1.1] ([author manuscript p. 201](https://www.renyi.hu/~carlos/Book-Brunn-Minkowski.pdf#page=215)) give
\[
\frac{v}{d^d\kappa_d}\le\prod_i a_i\le \frac V{\kappa_d},
\qquad
\kappa_{d-1}\prod_{i\ne r}a_i\le B\quad(1\le r\le d),
\]
where \(\kappa_i\) is unit-ball volume. The projection bounds use the hyperplanes perpendicular to the corresponding principal axes. In particular every \(a_r\) is at least \(l=\kappa_{d-1}v/(Bd^d\kappa_d)>0\) and at most \(U=V/(\kappa_d l^{d-1})\). Every point of \(H_j\) is within \(d\sum_i a_i\) of \(c\), including its centroid, which is zero. Consequently \(H_j\) is contained in the origin-centered ball of radius \(2d^2 U\).

By the Blaschke selection theorem and volume continuity [5, Theorem 1.7.4 and Lemma 1.7.5], the uniformly bounded \(H_j\) of positive lower volume have a subsequence converging in the full-dimensional body space to some \(H\). The centroid is continuous and so \(H\) is centered. Convex body indicators converge almost everywhere off the boundary of the limiting body and in \(L^1\), since all bodies are uniformly bounded and the boundary has zero volume. In particular the elementary estimate
\(\sup_x|g_A(x)-g_B(x)|\le2\|\mathbf1_A-\mathbf1_B\|_1\)
gives continuity of the covariogram. Centroid translation and point reflection are continuous for the Hausdorff metric. Thus the germ equality on the fixed ball and both inequalities (5) pass to the limit. This proves closedness.

Good polytopes avoid every \(E_{k,m}\), so these exceptional sets are nowhere dense. Any failure of the desired rigidity belongs to one of them: center the competitor, choose \(k\) large enough for the fixed equality neighborhood and \(m\) large enough for the two strictly positive Hausdorff distances from the centered body and its reflection. Their countable union is therefore meager. The full-dimensional body space is locally compact, since a sufficiently small neighborhood of a body has bounded radius and volume bounded below, and the closed family with these two constraints is compact by Blaschke selection. It is a Baire space, and the complement of the union is residual and dense. This concludes the proof. \(\square\)

## Related work and precise scope

Goodey, Schneider and Weil [9, Theorem 2] determine a generic convex body from the combination of widths and brightnesses; the latter are obtained from the germ, while widths are obtained from the support of the *whole* covariogram. Schneider [14] considers determination from small sets of projections and more general intrinsic volumes, not the origin-neighborhood identity. Averkov and Bianchi [1, p. 617] explicitly distinguish these results from their open question. The planar origin result is their Theorem 4(ii). See Bianchi [3] for a survey of covariogram determination.

Haddad, Jiménez and Resende Guedes [10, Theorem 3] compute a Hessian at the origin for the smooth radial-mean approximation to the covariogram; that is a different function from (2). The full-covariogram uniqueness results of Chen [6, Theorem 1.1 and Corollary 1.2] and Liu, Lu, Sun and Yang [13, Theorem 1.1] concern different data. Bunel Horriere [11] studies a sharp diameter obstruction for ambiguity, and uniqueness for certain bodies given the full covariogram, also using equality of the widths. The argument for good polytopes here uses the first two directional coefficients and volume. We do not assert that these coefficients suffice for arbitrary generic bodies without further analysis.


## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/ff5d2efe62031c74e8a7d62e8b2bcc16185c6aba/results/convex-geometry-and-geometric-probability/averkov-bianchi-origin-germ-covariogram/lean) verifies the theorem for actual full-dimensional compact convex sets in Euclidean space, all dimensions \(d\ge3\), with the Hausdorff metric, actual Lebesgue covariograms and genuine equality on a neighborhood of the origin. It proves the second-directional-coefficient identity from volume Taylor expansion, both directional jumps and the diagonal trace, the grouping of actual competitor facets and orientation argument, the construction of the dense class and the quantitative bound and closedness of the exceptional sets.

Six groups of established geometric and measure-theoretic inputs are explicit. The first is the finite surface area measure, its facet-atom description and finite-support converse, uniqueness and reflection, the directional brightness derivative and determination of the even area measure from brightness [1, Eq. (2)]; [4, Eqs. (5), (7), (9), (12)–(13)]; [15, §§4.2, 8.1–8.2]. The second is Izmestiev's Hessian formula for changing the offsets of an irredundant polytope, including symmetry, signs, its translation kernel and the ordinary second-order Taylor remainder [12, Theorem 2.4 and Appendix A.3]. The third is connectivity of the ridge-adjacency graph by polarity and Balinski's theorem [2]. The fourth is the classical dense approximation by smooth convex bodies [7]; [5, Theorem 8.1.10].

The fifth group consists of centroid existence, membership, translation and reflection rules and continuity, positive volume and its continuity, covariogram continuity, the compactness of uniformly bounded positive-volume body families, the brightness derivative and the projection bound for a containing ball. The continuity statements follow from Hausdorff convergence and dominated convergence of indicators off null boundaries, as used in the proof, and from translation and reflection continuity. Blaschke selection and volume continuity apply to the uniformly bounded bodies with positive lower volume [5, Theorem 1.7.4 and Lemma 1.7.5]; [4, proof of Lemma 3.9]. The sixth is John's ellipsoid theorem and its immediate volume, principal-axis projection and radius consequences [5, Theorem 6.1.1]. The formal proof does not assume determination of any local germ, density of the good polytopes, the exceptional-set closure or a prior uniform diameter bound.

The related [earlier Lean development for the full-covariogram problem](https://github.com/isaack31/covariogram-lean/blob/e57993d57993437c01144f3c7e6396ea7965f7d2/matheron/paperlib/SurfaceAudit.lean#L57) accompanying Bunel Horriere's manuscript uses the equality of the covariograms on the whole space and additional conditions. It does not formalize this origin-neighborhood question and is not imported or replayed here. The underlying [convex-body representation](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Convex/Body.lean) and [second Baire theorem](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/Baire/LocallyCompactRegular.lean) come from Mathlib; the two verbatim sources retain their original attribution and license.

## AI Usage

OpenAI Dot developed the original geometric argument, the revised proof and the Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

A separate OpenAI Dot review checked the matched mathematical proof, established geometric inputs and independently replayed eighteen Lean modules. This is AI review, not human peer review.

## Revision history

This revision makes coefficient recovery explicit by two derivative jumps, groups actual competitor facets, and quantifies the acute-normal approximation and compactness argument. It adds verification and clarifies earlier results. The theorem is unchanged. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/convex-geometry-and-geometric-probability/averkov-bianchi-origin-germ-covariogram/note.pdf).


## References

1. Gennadiy Averkov and Gabriele Bianchi. Retrieving convex bodies from restricted covariogram functions. *Advances in Applied Probability*, 39:613–629, 2007. [DOI](https://doi.org/10.1239/aap/1189518630) · [arXiv:math/0702892v1](https://arxiv.org/abs/math/0702892v1).

2. Michel L. Balinski. On the graph structure of convex polyhedra in n-space. *Pacific Journal of Mathematics*, 11(2):431–434, 1961. [DOI](https://doi.org/10.2140/pjm.1961.11.431).

3. Gabriele Bianchi. The covariogram problem. In A. Koldobsky and A. Volberg (eds.), *Harmonic Analysis and Convexity*, De Gruyter, 2023, pp. 37–82. [DOI](https://doi.org/10.1515/9783110775389-002).

4. Gabriele Bianchi, Richard J. Gardner and Markus Kiderlen. Phase retrieval for characteristic functions of convex bodies and reconstruction from covariograms. *Journal of the American Mathematical Society*, 24:293–343, 2011. [DOI](https://doi.org/10.1090/S0894-0347-2010-00683-2) · [arXiv:1003.4486v1](https://arxiv.org/abs/1003.4486v1).

5. Károly J. Böröczky, Alessio Figalli and João P. G. Ramos. *Isoperimetric Inequalities, Brunn–Minkowski Theory and Minkowski-Type Monge–Ampère Equations on the Sphere*. Zurich Lectures in Advanced Mathematics 33, EMS Press, 2026. [DOI](https://doi.org/10.4171/ZLAM/33).

6. Sihan Chen. [Solutions to Bianchi’s covariogram problem and Kobayashi’s Fourier zero-set problem for C²₊ convex bodies](https://hexagonmath.org/pdf/2611.00679v2). Preprint, 2026.

7. William J. Firey. Approximating convex bodies by algebraic ones. *Archiv der Mathematik*, 25:424–425, 1974. [DOI](https://doi.org/10.1007/BF01238699).

8. Richard J. Gardner. *Geometric Tomography*. Second edition, Encyclopedia of Mathematics and its Applications 58, Cambridge University Press, 2006. [DOI](https://doi.org/10.1017/CBO9781107341029).

9. Paul Goodey, Rolf Schneider and Wolfgang Weil. On the determination of convex bodies by projection functions. *Bulletin of the London Mathematical Society*, 29:82–88, 1997. [DOI](https://doi.org/10.1112/S0024609396001968).

10. J. Haddad, C. H. Jiménez and M. Resende Guedes. A smooth covariogram and the transition between projection bodies. Preprint, 2026. [arXiv:2610.11700v1](https://arxiv.org/abs/2610.11700v1).

11. Emile Bunel Horriere. [A sharp diameter bound for covariogram ambiguity](https://github.com/isaack31/covariogram-lean/blob/e57993d57993437c01144f3c7e6396ea7965f7d2/matheron/covariogram-width.tex). Preprint, 2026.

12. Ivan Izmestiev. The Colin de Verdière number and graphs of polytopes. *Israel Journal of Mathematics*, 178:427–444, 2010. [DOI](https://doi.org/10.1007/s11856-010-0070-5) · [arXiv:0704.0349v3](https://arxiv.org/abs/0704.0349v3).

13. Yude Liu, Xinbao Lu, Qiang Sun and Kaiwen Yang. A solution to the covariogram problem in R³. Preprint, 2026. [arXiv:2612.06120v1](https://arxiv.org/abs/2612.06120v1).

14. Rolf Schneider. On the determination of convex bodies by projection and girth functions. *Results in Mathematics*, 33:155–160, 1998. [DOI](https://doi.org/10.1007/BF03322079).

15. Rolf Schneider. *Convex Bodies: The Brunn–Minkowski Theory*. Second expanded edition, Cambridge University Press, 2014. [DOI](https://doi.org/10.1017/CBO9781139003858).
