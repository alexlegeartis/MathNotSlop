# Inequivalent containment-hyperspace quotients of a homogeneous continuum

**Original question.** Martínez Cortez, 2019 thesis, [Pregunta 2.5.3, p. 35](https://ri.uaemex.mx/bitstream/handle/20.500.11799/105483/2019-12-18%20Jose%20Antonio%20Martinez%20Cortez.pdf?sequence=1#page=40) asks whether \(C_A^n(X)\) and \(C_B^n(X)\) are homeomorphic whenever \(X\) is homogeneous and \(A,B\in C(X)\) (or are arbitrary nonempty closed sets). The case \(n=1\) is explicitly posed in [Question 6.15 of the manuscript in the thesis](https://ri.uaemex.mx/bitstream/handle/20.500.11799/105483/2019-12-18%20Jose%20Antonio%20Martinez%20Cortez.pdf?sequence=1#page=102) and [Anaya–Castañeda-Alvarado–Martínez-Cortez 2021, Question 6.14, p. 223](https://dml.cz/bitstream/handle/10338.dmlcz/149012/CommentatMathUnivCarolRetro_62-2021-2_6.pdf#page=24). Here \(C_n(X)\) is the Hausdorff hyperspace of nonempty closed subsets with at most \(n\) connected components, \(C(X)=C_1(X)\), and
\[
 C_K^n(X)=C_n(X)/\{D\in C_n(X):K\subseteq D\}.
\]

**Theorem.** Let \(X\) be the dyadic solenoid, \(p\in X\), and \(K\subseteq X\) a nonempty closed set containing at least two points. Then \(C_{\{p\}}^1(X)\) and \(C_K^1(X)\) are not homeomorphic. In particular \(K\) can be a proper nondegenerate arc.

## The cone model
Use the compact group
\[
 X=\{(z_j)_{j\ge0}:z_j\in S^1,\ z_j=z_{j+1}^2\}.
\]
Translations give homogeneity. The one-parameter subgroup \(\phi_t=(e^{2\pi it/2^j})_{j\ge0}\) is injective and dense: all coordinate projections are onto, and cylinders at the largest specified coordinate form a basis. Its closure is connected.

Write \(p_j\) for projection to the \(j\)-th coordinate. For any proper open arc \(I\subsetneq S^1\), choose a continuous real argument \(\theta\) such that \(e^{2\pi i\theta(u)}=u\). The homeomorphism
\[
 z\longmapsto(p_j(z),z\phi_{-2^j\theta(p_j(z))})
\]
identifies \(p_j^{-1}(I)\) with \(I\times p_j^{-1}(1)\). The second factor is Cantor: compatible roots of unity of orders \(2^k\) separate points, and every finite prefix has distinct extensions.

Every proper subcontinuum \(D\) misses an open cylinder, so some \(p_j(D)\) is contained in a proper open arc \(I\). Since the fiber in the chart is totally disconnected, \(D\) lies in one plaque, and is a closed interval of a real flow orbit, possibly a point. Conversely any finite flow interval is proper, as its sufficiently high coordinate is a proper arc. Thus there is a unique representation
\[
 D(m,r)=\{m\phi_t:-r\le t\le r\},
 \qquad m\in X,\ r\ge0.
\]
Uniqueness follows from injectivity on one orbit and uniqueness of midpoint and radius for a real interval.

The map \((m,r)\mapsto D(m,r)\) is Hausdorff-continuous. As \(r\to\infty\), the sets converge uniformly in \(m\) to \(X\): for \(2r\ge2^J\), the \(J\)-th projection covers the circle, so every point of \(X\) can be matched with an interval point in coordinates \(0,\ldots,J\). The tail of a weighted product metric tends to zero. Set \(h=r/(1+r)\). Compactness gives a homeomorphism from the cone \((X\times[0,1])/(X\times\{1\})\) to \(C(X)\), with apex \(a=X\) and base the singleton family \(S=\{\{x\}:x\in X\}\). This classical cone-hyperspace property is due to [Rogers (1971)](https://doi.org/10.1090/S0002-9939-1971-0273578-0) and [Rogers (1972)](https://doi.org/10.4153/CJM-1972-022-8). The explicit model also records inclusion along every radial line.

## The collapsed apex is intrinsically distinguished

Put \(F_K=\{D\in C(X):K\subseteq D\}\), \(Y_K=C(X)/F_K\), and denote the quotient map by \(q_K\), with \(a_K=q_K(F_K)\). Since \(F_K\) is closed and contains \(a\), restriction of \(q_K\) gives a homeomorphism \(C(X)\setminus F_K\to Y_K\setminus\{a_K\}\).

Define \(R(y,t)\) by replacing cone height \(h\) by \((1-t)h+t\), with apex fixed. This continuous radial expansion enlarges each represented continuum, so it leaves \(F_K\) invariant. For any open neighborhood \(O\) of \(a_K\), let \(U=q_K^{-1}(O)\) and
\[
 V=\{y:R(y,t)\in U\text{ for every }t\in[0,1]\}.
\]
The set \(V\) is open by compactness of the parameter interval, contains \(F_K\), and lies in \(U\). Furthermore, every radial segment from a point of \(V\) to \(a\) remains in \(V\). Hence \(q_K(V)\) is open and path connected. These neighborhoods show local connectedness at \(a_K\).

Every nonapex point has a chart in a product of a Cantor patch with a Euclidean rectangle, or with a half-rectangle at height \(0\). Every connected subset of such a chart lies in a single plaque. No plaque contains a neighborhood because the Cantor factor has no isolated points. Thus \(a_K\) is the unique locally connected point of \(Y_K\).

## The local-homology locus

For \(y\ne a_K\), let
\[
 L_K(y)=H_2(Y_K,Y_K\setminus\{y\};\mathbb Z),
\]
using singular relative homology. By excision, this group is computed in any sufficiently small open product chart \(W\) containing \(y\) and disjoint from \(a_K\).

Every singular simplex in \(W\) lies in one plaque because the domain is connected. In the relative chain complex for \((W,W\setminus\{y\})\), all simplices in the other plaques vanish. Therefore the group is that of the punctured Euclidean plaque pair containing \(y\). At positive height the plaque is an open rectangle and its punctured version has the homotopy type of \(S^1\), giving \(L_K(y)\cong\mathbb Z\). At height zero the plaque is a half-rectangle, and deleting the boundary point leaves a contractible space, by straight-line deformation to an interior point. Hence \(L_K(y)=0\).

The intrinsic locus
\[
 B_K=\{y\ne a_K:L_K(y)=0\}
\]
is precisely \(q_K(S\setminus F_K)\).

If \(K=\{p\}\), only one singleton belongs to \(F_K\); as \(X\) has no isolated points, \(a_K\in\overline{B_K}\). If \(K\) has at least two points, no singleton belongs to \(F_K\), so \(B_K=q_K(S)\) is compact, closed and disjoint from \(a_K\). Any homeomorphism would preserve the unique locally connected point and the zero-local-homology locus. In particular it would preserve whether that point lies in the closure of the locus, which differs between these cases. This proves the theorem.

## Related work and scope

The 2019 thesis asks the universal question for \(n\ge1\); the \(n=1\) form is asked again in its joint manuscript and the [2021 article](https://doi.org/10.14712/1213-7243.2021.018). Proposition 6.13 of the article handles singleton versus singleton by homogeneity. [Corona-Vázquez, Quiñones-Estrella and Sánchez Martínez (2019)](https://arxiv.org/abs/1908.06200v2) introduced the singleton quotient \(HS(p,X)\), including comparisons for finite graphs and locally connected continua. We distinguish two containment sets on the same homogeneous solenoid. [Corona-Vázquez et al. (2024)](https://doi.org/10.1016/j.topol.2024.108972) study intersection rather than containment hyperspaces (the two coincide at singleton sets); their accessible introduction and abstract discuss comparison for finite graphs, and the full body was not accessible. Our theorem refutes the universal statement at \(n=1\), and does not address the separate question for \(S^1\) and \(n\ge2\) (2021 Question 3.15).

**AI Usage.** OpenAI Dot developed the construction and intrinsic local-homology proof, checked the historical sources, and prepared the note under the author's research direction.

**AI Reviewers.** A separate OpenAI Dot researcher independently reviewed the mathematical proof, both original sources, and the scoped priority search. No formal verification or human referee report is claimed.
