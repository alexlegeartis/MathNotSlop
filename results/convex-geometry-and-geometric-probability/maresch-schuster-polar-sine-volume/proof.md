# The polar sine-transform volume conjecture of Maresch and Schuster (2011)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 25 December 2026; revised 1 January 2027.

We establish the sharp polar volume maximum conjectured by Maresch and Schuster (2011): among even isotropic measures on the sphere, the polar of the sine-transform body has largest volume precisely for cross measures. We prove a stronger moment comparison through Gaussian pairings and an isotropic Eulerian-graph bound, derived from the two-spanning-tree theorem. The companion minimum conjecture for the nonpolar body is not addressed.

Maresch and Schuster [6, p. 14, after Theorem 4.3] obtained asymptotically sharp reverse volume estimates and conjectured the exact extremizers. We settle the polar clause.

> **Source question.** Among even isotropic measures, $V(S_\mu^*)$ is maximized precisely by cross measures.
>
> [Maresch and Schuster (2011), author manuscript p. 14, Conjecture after Theorem 4.3 (polar clause)](https://dmg.tuwien.ac.at/schuster/sine.pdf#page=14); also [arXiv v1 p. 14](https://arxiv.org/pdf/1207.7266v1#page=14).

Write $V$ for Lebesgue volume. Let $\mu$ be a finite positive even Borel measure on $S^{n-1}$, with isotropic normalization

$$
\int\langle x,u\rangle^2\,d\mu(u)=|x|^2
 \qquad(x\in\mathbb R^n).
$$

Summing over an orthonormal basis gives $\mu(S^{n-1})=n$. The sine-transform body $S_\mu$ has support function

$$
h_\mu(x)=\int\sqrt{|x|^2-\langle x,u\rangle^2}\,d\mu(u).
$$

Its polar is $S_\mu^*=\{x:h_\mu(x)\le1\}$ by the defining relation between support functions and polar bodies [6, Eq. (2.1)]. Given an orthonormal basis $e_1,\ldots,e_n$, define the even isotropic cross measure

$$
\nu=\tfrac12\sum_{i=1}^n(\delta_{e_i}+\delta_{-e_i}).
$$

**Theorem 1**. For every $n\ge2$,

$$
V(S_\mu^*)\le V(S_\nu^*),
$$

with equality if and only if $\mu$ is a cross measure, with respect to some orthonormal basis. Moreover, for uniform $X\in S^{n-1}$ and every positive integer $m$,

$$
\mathbb E(n-h_\mu(X))^m\le\mathbb E(n-h_\nu(X))^m,
$$

strictly for $m=2$ unless $\mu$ is a cross measure.

The source assumes $n\ge3$. When $n=2$ a rotation by ninety degrees converts the sine transform to the cosine transform, so the polar volume assertion in that dimension is already the classical sharp cosine-transform inequality [5, Theorem 1, $p=1$, p. 163]. The moment statement is stronger.

To prove the theorem, we expand the inverse power of the sine-transform support function on the sphere using positive coefficients in the deficit from $n$. Comparing the moments of this deficit reduces to mixed moments of even powers of scalar products. Gaussian pairings express them through multigraphs of even degrees, for which the essential estimate is the following.

## An isotropic graph estimate

**Lemma 1**. *Let $w_s\ge0$ be weights on a finite family of unit vectors $u_s\in\mathbb R^n$ satisfying $\sum_s w_s\langle x,u_s\rangle^2=|x|^2$ for all $x$. Let $G$ be a nonempty connected finite multigraph with all degrees even, counting a loop twice. Choose an orientation and an operator $A_e$ of norm at most one for each edge. At each vertex $v$ choose a vector $u_v$ from the family and sum the edge product $\prod_{e=vw}u_v^TA_eu_w$ over the choices with their product weights. Its absolute value is at most $n$.*

*In the anchored version leave one vertex $r$ unsummed and prescribe a unit-ball vector separately at each of its incidences (including both incidences of a loop). The absolute value of the weighted sum over the other vertices is at most one. For an anchor of degree two with freely prescribed vectors $p,q$, the bound is $|p||q|$ by bilinearity and scaling.*

*Proof.* Every edge factor has absolute value at most one. Suppose first that the graph has two edge-disjoint spanning trees. Let $f,g$ be the products of edge factors on the two trees. Discarding the other factors in absolute value, we use $2|fg|\le f^2+g^2$. Sum a squared tree product by removing leaves until only the anchored root remains. For a leaf with fixed neighboring vector $v$ of norm at most one, the isotropic identity gives

$$
\sum_s w_s(v^TA_eu_s)^2=|A_e^Tv|^2\le1.
$$

The opposite edge orientation uses $A_e$ in place of its transpose. Thus each squared tree product has weighted sum at most one. The argument includes the one-vertex graph, with two empty trees and only prescribed loop factors; arbitrary independent prescribed root incidences cause no difficulty.

If the two trees do not exist, the Nash-Williams–Tutte theorem [7; 8] gives a partition into $r_0$ nonempty parts with at most $2r_0-3$ crossing edges. Contract the parts to vertices, discarding loops for the degree calculation. The resulting graph is connected, and each degree is a positive even integer because it is the size of a cut in the original Eulerian graph. If $t$ parts have degree two, the degree sum is at least $4r_0-2t$ and at most $4r_0-6$. Hence $t\ge3$.

Prove the anchored estimate by induction on the number of unanchored vertices, the two-tree case including the base case. Choose a degree-two part $B$ not containing the anchor; at least one other part also avoids the anchor. The graph induced by $B$ is connected: otherwise each of its components would have at least two cut edges (by parity and connectivity), whereas $B$ has exactly two cut edges.

Sum over $B$ first. Regard the external ends of its two crossing edges as two independent prescribed vectors $p,q$, even if the ends belong to the same external vertex. Replace the external ends by a single new anchored vertex, with $p,q$ at its two incidences. This is a connected multigraph of even degrees, with fewer unanchored vertices than the original. The induction hypothesis says that the sum over $B$, considered as a bilinear form $p^TMq$, has absolute value at most one whenever both vectors have norm at most one. Thus $\|M\|\le1$.

Delete $B$ and its two crossing edges and insert one edge carrying $M$, joining the external ends, possibly a loop. The orientation agrees with the order of the bilinear form. Connectedness is preserved since paths passing through $B$ can use the inserted edge instead. The parity of the degrees is unchanged, and each remaining incidence of the original anchor retains its prescribed vector, including either or both endpoints of the inserted edge if they touch that anchor. The resulting graph has fewer unanchored vertices and its weighted sum is exactly the original sum by the definition of $M$. The induction hypothesis completes the anchored estimate.

For the unanchored estimate choose one vertex as root and apply the anchored estimate with its own unit vector at every incidence. Sum over its choice; the total weight is $n$ by isotropy. ◻

For a disconnected graph the sums factor over components, so a graph with $c$ components has absolute weighted sum at most $n^c$. For the vectors of an orthonormal basis with weight one at each axis and $A_e=I$, the value is exactly $n^c$: a nonzero product requires every connected component to choose the same axis.

The auxiliary graph estimate extends to general finite isotropic measures by polynomial cubature. For a fixed graph each vertex variable appears in a polynomial of degree at most twice the number of edges. A supported Tchakaloff quadrature of that degree (and at least two for isotropy) preserves the iterated integral exactly, including all loops. We use the finite-family lemma directly below.

## From graph sums to arbitrary measures

*Proof of Theorem 1.* For positive integers $j$, put

$$
A_j^\mu(x)=\int\langle x,u\rangle^{2j}\,d\mu(u).
$$

Fix a list of positive integers $j_1,\ldots,j_r$. Tchakaloff's theorem [1, Theorem 2 and Remark 3] gives a finite family of supported unit vectors with nonnegative weights which integrates exactly every polynomial of total degree at most $2+2\sum_i j_i$. Its hypotheses hold by compact support. In particular the weights sum to $n$, reproduce isotropy, and reproduce each $A_{j_i}^\mu(x)$ exactly for every $x$. We use exact cubature separately for each list of powers, not an approximation of the support.

Let $Y=RX$ be a standard Euclidean Gaussian vector, with positive radial part $R$ independent of the uniform direction $X$; the rotationally symmetric Gaussian density in polar coordinates shows this independence. Isserlis' moment formula [3] expands the expectation of the product of $2j_i$ labeled copies of $Y\cdot u_i$ for each $i$ as a sum over all pairings. Each covariance is $u_i\cdot u_k$, so a pairing is a graph on the $r$ vector variables, whose degrees are $2j_i$, including loops and parallel edges. Apply Lemma 1 term by term after summing over the supported finite weighted choices. For the cross measure the signs of its antipodal axis choices cancel since each degree is even, and each component has sum $n$ by the orthonormal-basis calculation above. Dividing by the common finite positive radial moment $\mathbb E R^{2\sum_i j_i}$ yields

$$
\mathbb E\prod_{i=1}^r A_{j_i}^\mu(X)
 \le \mathbb E\prod_{i=1}^r A_{j_i}^\nu(X).
 \tag{1}
$$

The same calculation applies to every orthonormal basis, and gives identical mixed moments for all cross measures.

*Strictness.* If $\mu$ is not a cross measure, there are supported unit vectors $u,v$ with $0<|u\cdot v|<1$. Otherwise distinct supporting lines would be orthogonal, and isotropy would force them to span the space, hence exactly $n$ orthogonal axes occur. Evaluating isotropy along each axis gives mass one on its line, and evenness splits that mass equally between its antipodes. This would give a cross measure.

By continuity and the positivity of the measure on neighborhoods of its supported points, the nonnegative integrand $(u\cdot v)^2-(u\cdot v)^4$ is strictly positive on a product of positive-mass neighborhoods. Hence

$$
\iint(u\cdot v)^4\,d\mu(u)d\mu(v)
 < \iint(u\cdot v)^2\,d\mu(u)d\mu(v)=n.
 \tag{2}
$$

The fourth-power integral is preserved by the finite cubature (apply exactness in each variable); it is precisely the value of the pairing graph with four parallel edges when $r=2$, $j_1=j_2=2$. Its cross value is $n$, while all other pairings satisfy the non-strict graph comparison. Thus (1) is strict for this choice.

*Moment and volume comparison.* The binomial expansion on $0\le t\le1$ is

$$
1-\sqrt{1-t}=\sum_{j\ge1}b_jt^j,\qquad
 b_j>0,\qquad\sum_{j\ge1}b_j=1.
$$

The usual binomial theorem gives the identity for $t<1$, and monotone convergence as $t\uparrow1$ gives the endpoint and coefficient sum. Isotropy implies $A_1^\mu(x)=1$ on the sphere and $0\le A_j^\mu(x)\le1$ since $|\langle x,u\rangle|\le1$. Integrating the scalar identity gives

$$
G_\mu(x):=n-h_\mu(x)=\sum_{j\ge1}b_jA_j^\mu(x).
$$

The convergence is uniform on the sphere, giving a continuous function $0\le G_\mu\le1$. The same holds for $\nu$. Expand the $m$-th power of any finite truncation: all its mixed products have nonnegative coefficients, so (1) compares the truncated moments. Pass to the limit by dominated convergence (all truncations lie in $[0,1]$). For $m=2$, retain the summand $b_2^2\mathbb E(A_2^\mu)^2$; its fixed positive deficit compared with the cross value persists in every truncation including index 2 and hence in the limit. This proves the moment inequality and required strictness.

Since $h_\mu=n-G_\mu\ge n-1>0$ on the sphere, positive homogeneity shows that the polar has continuous bounded radius $1/h_\mu(x)$ in direction $x$. The polar-coordinate volume formula [6, Eq. (2.1) and discussion before (2.2)] gives

$$
V(S_\mu^*)=\kappa_n\mathbb E(n-G_\mu(X))^{-n},
$$

where $\kappa_n$ is the Euclidean unit-ball volume. The negative integer binomial series

$$
(n-G_\mu)^{-n}=\sum_{k=0}^\infty
 n^{-n-k}\binom{n+k-1}{k}G_\mu^k
$$

has strictly positive coefficients and converges uniformly since $G_\mu\le1<n$. Integrate the series and compare each moment, using the fixed second-moment strict inequality for the term $k=2$. Every cross measure gives the same maximal polar volume, and every even isotropic measure that is not cross gives a strictly smaller volume. ◻

## Related work

Maresch and Schuster [6] proved asymptotically sharp reverse inequalities, as did Guo and Leng [2, Theorems 3.1–3.2 and p. 845] for $L_p$-sine transforms. Li, Xi and Zhang [4, Theorem 1.2 and following paragraph, author manuscript pp. 3–4] treated cosine transforms on Grassmann manifolds. Their sharp reverse inequalities, with the corresponding cross equality case for $p\ne2$, apply when the subspace dimension divides the ambient dimension; the sine-transform case of hyperplanes in $n\ge3$ is outside that result. The planar volume case reduces to the classical Ball–Barthe inequality with equality as in Lutwak, Yang and Zhang [5, Theorem 1]. The nonpolar volume minimum in the source is not proved here.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/85d918ef42191c5a6f5fdd6d6c5919c48619ba21/results/convex-geometry-and-geometric-probability/maresch-schuster-polar-sine-volume/lean) verifies the anchored finite weighted graph bound with distinct parallel edges and loops, contraction of two-edge cuts, termwise comparison of pairing graphs, exact cubature passage to mixed moments for arbitrary finite isotropic measures, literal characterization of the half-Dirac cross measures, all deficit moments, strict second-moment equality criterion and the volume of the actual polar sublevel set for $n\ge2$.

Five established inputs remain explicit: the multigraph Nash-Williams–Tutte criterion [7; 8]; polynomial cubature [1, Theorem 2 and Remark 3]; the ordinary spherical polar-coordinate and Gaussian-pairing formulas [6; 3]; and the two scalar binomial series (see [NIST DLMF, Eq. 4.6.7](https://dlmf.nist.gov/4.6.E7), with the square-root endpoint obtained by monotone convergence). The arbitrary-measure matrix graph auxiliary follows in prose from full polynomial cubature; the actual general-measure mixed moments and polar theorem are verified with the stated inputs.

Prior Lean developments include the [Gaussian Wick–Isserlis formula in Tau Ceti](https://github.com/TauCetiProject/TauCeti/blob/cd41bffcb343151b3e58c89392e206b11fe78c1c/TauCeti/Probability/Distributions/Gaussian/Wick.lean#L52) and Juan Pablo Traverso Gianini's [Nash-Williams–Tutte theorem in LeanPool](https://github.com/LeanPool/lean-pool/blob/51313807534a39e058e6267ea2468b0e1b226f95/LeanPool/NashWilliamsTutte/Theorems.lean#L42), the latter for simple graphs. Our application allows multigraphs; the earlier formalizations do not give the spherical moment comparison or polar extremizer characterization, and are not imported or replayed. Twenty-six modules were independently replayed and the nine reported axiom checks use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the graph and moment comparison, the revised proof and its Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, established inputs and formal coverage, independently replaying the twenty-six modules. This is not human peer review.

## Revision history

The revision strengthens the anchored graph bound, makes exact cubature and strictness explicit, and adds verification. The results of the [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/convex-geometry-and-geometric-probability/maresch-schuster-polar-sine-volume/note.pdf) are unchanged.

## References

[1] Christian Bayer and Josef Teichmann. The proof of Tchakaloff's theorem. *Proceedings of the American Mathematical Society*, 134(10):3035–3040, 2006. [doi:10.1090/S0002-9939-06-08249-9](https://doi.org/10.1090/S0002-9939-06-08249-9) · [arXiv:math/0502473v2](https://arxiv.org/abs/math/0502473v2).

[2] Lujun Guo and Gangsong Leng. Volume inequalities for the $L_p$-sine transform of isotropic measures. *Bulletin of the Korean Mathematical Society*, 52(3):837–849, 2015. [doi:10.4134/BKMS.2015.52.3.837](https://doi.org/10.4134/BKMS.2015.52.3.837).

[3] Leon Isserlis. On a formula for the product-moment coefficient of any order of a normal frequency distribution in any number of variables. *Biometrika*, 12(1–2):134–139, 1918. [doi:10.1093/biomet/12.1-2.134](https://doi.org/10.1093/biomet/12.1-2.134).

[4] Ai-Jun Li, Dongmeng Xi, and Gaoyong Zhang. Volume inequalities of convex bodies from cosine transforms on Grassmann manifolds. *Advances in Mathematics*, 304:494–538, 2017. [doi:10.1016/j.aim.2016.09.007](https://doi.org/10.1016/j.aim.2016.09.007).

[5] Erwin Lutwak, Deane Yang, and Gaoyong Zhang. Volume inequalities for subspaces of $L_p$. *Journal of Differential Geometry*, 68:159–184, 2004. [doi:10.4310/jdg/1102536713](https://doi.org/10.4310/jdg/1102536713).

[6] Gabriel Maresch and Franz E. Schuster. The sine transform of isotropic measures. *International Mathematics Research Notices*, 2012(4):717–739, 2012. [doi:10.1093/imrn/rnr035](https://doi.org/10.1093/imrn/rnr035) · [arXiv:1207.7266v1](https://arxiv.org/abs/1207.7266v1).

[7] C. St. J. A. Nash-Williams. Edge-disjoint spanning trees of finite graphs. *Journal of the London Mathematical Society*, 36:445–450, 1961. [doi:10.1112/jlms/s1-36.1.445](https://doi.org/10.1112/jlms/s1-36.1.445).

[8] W. T. Tutte. On the problem of decomposing a graph into $n$ connected factors. *Journal of the London Mathematical Society*, 36:221–230, 1961. [doi:10.1112/jlms/s1-36.1.221](https://doi.org/10.1112/jlms/s1-36.1.221).
