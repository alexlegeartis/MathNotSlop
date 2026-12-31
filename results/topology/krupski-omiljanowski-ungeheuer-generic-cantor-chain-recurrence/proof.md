# Generic Cantor Chain-Recurrent Sets on Cones over Zero-Dimensional Compacta (2013)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First published 30 December 2026; revised 31 December 2026

## Abstract
We prove that a generic continuous self-map of the cone over any nonempty compact zero-dimensional metrizable space has a chain-recurrent set homeomorphic to the Cantor set. This answers both cases of Question 10.3 of Paweł Krupski, Krzysztof Omiljanowski and Konrad Ungeheuer (2013). The additional step is generic perfectness on compact metric spaces admitting arbitrarily small retractions onto perfect compact absolute neighborhood retracts. Strict trapping cycles on the retract persist for all sufficiently close maps of the ambient space. The known zero-dimensionality theorem then gives the Cantor conclusion for perfect finite-polyhedron retracts.

## The question
Let $X$ be a nonempty compact metric space and $C(X,X)$ the space of all continuous self-maps with the uniform metric $d_\infty$. Write $\operatorname{CR}_X(f)$, or $\operatorname{CR}(f)$ when the space is clear, for the set of points $x$ for which, for every $\epsilon>0$, there is a finite chain $x=x_0,x_1,\ldots,x_m=x$ of positive length $m$ with $d(f(x_j),x_{j+1})<\epsilon$ for $0\le j<m$. A property is generic when it holds on a residual subset of $C(X,X)$, that is, a set containing a dense $G_\delta$.

Paweł Krupski, Krzysztof Omiljanowski and Konrad Ungeheuer ([Krupski–Omiljanowski–Ungeheuer (2016; 2013 preprint)](https://arxiv.org/abs/1312.7324v1)), Question 10.3 on [p. 22 of the 2013 preprint](https://arxiv.org/pdf/1312.7324v1#page=22), ask:

> “Let $X$ be the cone over the harmonic sequence (over the Cantor set $\mathcal C$). Is $\operatorname{CR}(f)\simeq\mathcal C$ for a generic $f$?”

Their Theorem 5.1 already covers generic zero-dimensionality for these cones. Their Theorem 6.6 proves generic perfectness on perfect compact ANRs or $n$-dimensional $LC^{n-1}$ spaces; Corollary 6.7 adds the Cantor conclusion given generic zero-dimensionality. An absolute neighborhood retract (ANR) here means a metric space which, whenever embedded as a closed subset of a metric space, is a retract of an open neighborhood. Both fans have points away from the apex at which local connectedness fails. We transfer the perfectness argument using small retractions instead of imposing an ANR condition on the ambient space.

## Perfectness under small retractions
**Theorem 1.** Suppose that for every $\delta>0$ the space $X$ has a nonempty perfect compact ANR subspace $Y$ and a continuous retraction $r:X\to Y$ satisfying $d(r(x),x)<\delta$ for all $x\in X$. Then $\operatorname{CR}(f)$ is perfect for a generic $f\in C(X,X)$. If these subspaces can be chosen to be perfect finite polyhedra, then $\operatorname{CR}(f)$ is generically homeomorphic to the Cantor set.

*Proof.*
We first recall the basic chain-recurrence facts, then construct strict cycles of disjoint traps on the retract. Pulling back these traps produces pairs of distinct chain-recurrent points near the finite net of the original chain-recurrent set. This persists in a whole open set of ambient maps.

### Basic properties.
The set $\operatorname{CR}(f)$ is nonempty and compact and depends upper semicontinuously on $f$ (see ([Krupski–Omiljanowski–Ungeheuer (2016; 2013 preprint)](https://arxiv.org/abs/1312.7324v1); Fact 2.2, p. 3), which credits Block and Franke ([Block–Franke (1985)](https://doi.org/10.1017/S0143385700002972))). For nonemptiness, take a convergent subsequence of an orbit with limit $x$ and join two sufficiently late terms at indices $i<j$. Replace the first and last terms of this orbit segment by $x$. The first error is small by continuity and the last by convergence. If $j=i+1$, the single error is bounded by the sum of those two errors. This gives chains at $x$ of arbitrarily small error.
For closedness and upper semicontinuity, given any prescribed error $\epsilon>0$, take a chain for $h$ at a nearby point $y$ with error less than $\epsilon/4$ and replace both endpoints by $x$. If $d(x,y)$, $d(f(x),f(y))$ and $d_\infty(h,f)$ are each less than $\epsilon/4$, all errors for $f$ are less than $\epsilon$, including length one. Thus a point not in $\operatorname{CR}(f)$ has a neighborhood disjoint from $\operatorname{CR}(h)$ for all sufficiently close $h$. In particular $\operatorname{CR}(f)$ is closed. Covering the compact complement of an open neighborhood of $\operatorname{CR}(f)$ by finitely many such neighborhoods proves upper semicontinuity.

For a continuous retraction $r:X\to Y$ onto a compact subspace and $g:Y\to Y$, we have
$$
 \operatorname{CR}_X(g\circ r)=\operatorname{CR}_Y(g).
 \tag{1}
$$
A point outside the closed set $Y$ cannot be reached by the last step of arbitrarily small chains for $g\circ r$. For points in $Y$, applying the uniformly continuous retraction to the chains gives the forward inclusion; the reverse follows by inclusion. This is ([Krupski–Omiljanowski–Ungeheuer (2016; 2013 preprint)](https://arxiv.org/abs/1312.7324v1); Lemma 2.4). Also $\operatorname{CR}(H^m)\subset\operatorname{CR}(H)$ for every $m\ge1$: insert $m-1$ exact orbit steps before the last approximate step of each chain for $H^m$.

### Local trapping cycles.
Let $Y$ be a perfect compact ANR, $g\in C(Y,Y)$, and $p_1,\ldots,p_k\in\operatorname{CR}_Y(g)$. Given $\tau,\lambda>0$, we construct $g_1$ within $\tau$ of $g$ and, for each $p_i$, two cycles of closed balls such that all balls are pairwise disjoint, $g_1$ maps each ball to the center of the next ball in its cycle, and the starting balls lie in $B_Y(p_i,\lambda)$.

By the close-extension theorem ([Krupski–Omiljanowski–Ungeheuer (2016; 2013 preprint)](https://arxiv.org/abs/1312.7324v1); Lemma 6.4, p. 13), there is $\eta>0$ such that a continuous assignment on any closed subset of $Y$, within $\eta$ of $g$ there, extends to a map within $\tau$ of $g$. Choose $b>0$ so that points at distance less than $b$ have images under $g$ at distance less than $\eta/4$. Take
$$
 0<\sigma\le\min(\lambda/4,\eta/4,b/2).
$$
For each $i$, take a cyclic $\sigma$-chain $x_{i,0},\ldots,x_{i,m_i-1}$, with $x_{i,0}=p_i$; its last step returns to $p_i$. For each indexed position choose two centers $z_{i,j,s}$, $s=0,1$, within $\sigma$ of $x_{i,j}$, making all centers distinct. Every nonempty open ball in a perfect metric space is infinite, so these finitely many choices are possible even when chain points repeat. Write $a=(i,j,s)$ and $a^+=(i,j+1\bmod m_i,s)$.

Choose a common positive radius $\rho\le\min(\lambda/4,b/2)$ less than a third of every distance between distinct centers. Let $K_a$ be the closed ball of radius $\rho$ about $z_a$. These balls are disjoint, and the starting balls are contained in $B_Y(p_i,\lambda)$. Define a map $g_0$ on their closed union by $g_0|_{K_a}=z_{a^+}$. It is continuous since this is a finite union of disjoint closed pieces. For $y\in K_a$ we estimate the error by moving successively from $g(y)$ to $g(z_a)$, to $g(x_{i,j})$, to $x_{i,j+1\bmod m_i}$, and to $z_{a^+}$:
$$
 d(g(y),z_{a^+})<\eta/4+\eta/4+\sigma+\sigma\le\eta.
$$
The close-extension theorem gives $g_1$ with $d_\infty(g_1,g)<\tau$ and $g_1(K_a)=\{z_{a^+}\}$. This is the local trapping-cycle method of ([Krupski–Omiljanowski–Ungeheuer (2016; 2013 preprint)](https://arxiv.org/abs/1312.7324v1); Proposition 6.5) in a form suited to the transfer below.

### Transfer to arbitrary nearby ambient maps.
Fix $\epsilon>0$. We show that the maps for which each point of $\operatorname{CR}$ has another point of $\operatorname{CR}$ within distance $\epsilon$ contain a dense open subset of $C(X,X)$.
Given $f\in C(X,X)$ and $\omega>0$, choose $0<\delta\le\min(\omega/8,\epsilon/12)$ so small that distances less than $\delta$ give image distances less than $\omega/4$ under $f$. Choose a retraction $r:X\to Y$ with displacement less than $\delta$ onto a perfect compact ANR and set
$$
 g=(r\circ f)|_Y,\qquad F=g\circ r.
$$
The triangle inequality gives $d_\infty(F,f)<\omega/2$, and (1) gives $\operatorname{CR}_X(F)=\operatorname{CR}_Y(g)$. Choose a finite $\epsilon/4$-net $p_i$ of $\operatorname{CR}_Y(g)$. By upper semicontinuity, for some $\eta>0$,
$$
 d_\infty(H,F)<\eta\quad\Longrightarrow\quad
 \operatorname{CR}(H)\subset\bigcup_i B_X(p_i,\epsilon/3).
 \tag{2}
$$
Apply the local construction with $\tau=\min(\eta/3,\omega/6)$ and $\lambda=\epsilon/6$. Set $G=g_1\circ r$ and $L_a=r^{-1}(K_a)$. These sets are nonempty, pairwise disjoint and compact, and $G(L_a)=\{z_{a^+}\}$.

By uniform continuity of $r$, there is $\nu>0$ such that for every $H\in C(X,X)$ with $d_\infty(H,G)<\nu$ and every $y\in L_a$ we have $d(r(H(y)),z_{a^+})<\rho$, since $r(G(y))=z_{a^+}$. Hence
$$
 H(L_a)\subset r^{-1}(B_Y(z_{a^+},\rho))
 \subset\operatorname{int}_X L_{a^+}.
 \tag{3}
$$
These strict trapping inclusions hold for arbitrary nearby ambient maps, not just maps with range in $Y$. The uniform ball $\mathcal N=B(G,\min(\nu,\tau))$ lies in $B(f,\omega)$ and all its maps satisfy (2).

Fix $H\in\mathcal N$. For each $i,s$, by (3) the iterate $H^{m_i}$ maps the nonempty compact set $L_{i,0,s}$ into itself. Its restriction there has a chain-recurrent point $q_{i,s}$. By inclusion and the iterate property, $q_{i,s}\in\operatorname{CR}_X(H)$. For each $i$ these two points are distinct. Their distances from $p_i$ are less than $\lambda+\delta$, by the starting-ball bound and the displacement of $r$. Now for any $x\in\operatorname{CR}(H)$ choose $i$ by (2). At least one of $q_{i,0},q_{i,1}$ differs from $x$, and its distance from $x$ is less than
$$
 \epsilon/3+\lambda+\delta\le 7\epsilon/12<\epsilon.
$$
Thus every uniform neighborhood contains an open neighborhood consisting entirely of maps with the desired property. Their union is open and dense. Intersect these open dense subsets for $\epsilon=2^{-n}$, $n\ge0$. The mapping space is complete and hence Baire, so the resulting set is a dense $G_\delta$. Its maps have nonempty compact chain-recurrent sets without isolated points.

### Zero-dimensionality.
Finite polyhedra are ANRs ([Guilbault (2016)](https://doi.org/10.1007/978-3-319-43674-6_3); Theorem 3.12.1 and Example 3.12.2, pp. 118–119). Perfect finite-polyhedron retracts therefore meet the hypotheses of the first part. Theorem 3.3 of ([Krupski–Omiljanowski–Ungeheuer (2016; 2013 preprint)](https://arxiv.org/abs/1312.7324v1)) gives generic zero-dimensionality of the chain-recurrent set on each retract, and their Theorem 2.5 transfers that property to the ambient space. For compact metrizable spaces the covering-dimension-zero condition is equivalent to having a clopen basis ([Robinson (2010)](https://doi.org/10.1017/CBO9780511933912.003); Chapter 1).
Intersecting the two residual sets, $\operatorname{CR}(f)$ is a nonempty perfect zero-dimensional compact metrizable space, hence is homeomorphic to the binary Cantor space by the classical Cantor characterization ([Kechris (1995)](https://doi.org/10.1007/978-1-4612-4190-4_7); Theorem 7.4, p. 36).
□

## The cone construction
**Theorem 2.** Let $A$ be any nonempty compact zero-dimensional metrizable space. For a generic continuous self-map of the cone over $A$, the chain-recurrent set is homeomorphic to the Cantor set. In particular this holds for the harmonic fan and the Cantor fan.

*Proof.*
Write $q:A\times[0,1]\to X$ for the cone quotient identifying exactly $A\times\{0\}$ (reversing the height convention if necessary). The quotient is metrizable: realize it as the compact image of
$$
 (a,t)\longmapsto (t,t\,d_A(a,\cdot))\in\mathbb R\times C(A,\mathbb R).
$$
The first coordinate and injectivity of distance functions show that exactly the bottom is identified. Compactness and the Hausdorff property identify the quotient with this image. We may use any compatible metric on $X$.

For any $\gamma>0$, cover $A$ by finitely many clopen subsets of balls of radius $\gamma/2$. The nonempty cells of this cover, obtained by recording membership in the finitely many sets, give a finite clopen partition of mesh less than $\gamma$. Choose one representative per cell. Sending each point to its representative gives a continuous idempotent $p:A\to A$ of finite range with $d_A(p(a),a)<\gamma$. The formula
$$
 r(q(a,t))=q(p(a),t)
$$
defines a continuous retraction. It respects the collapsed bottom, descends through the quotient, and is idempotent because $p$ is. Its displacement is arbitrarily small as $\gamma\to0$, by uniform continuity of $q$. Its image is a finite fan with branch set $p(A)$, hence a perfect finite polyhedron. More explicitly, it has an apex vertex $e_0$, a vertex $e_i$ per branch and edges $[e_0,e_i]$, with barycentric coordinates $(1-t)e_0+te_i$. This parametrization has precisely the cone's fibers and induces a homeomorphism by compactness. Every point lies on a copy of the interval and is nonisolated, even in the one-branch case.

The preceding theorem applies. The harmonic sequence $\{0\}\cup\{1/n:n\ge1\}$ is compact and has a clopen basis obtained by choosing interval endpoints outside the sequence. Binary Cantor space $\{0,1\}^{\mathbb N}$ is compact metrizable with the finite-prefix cylinder clopen basis. This gives both cases of Question 10.3.
□

## Related work
Illanes and Krupski ([Illanes–Krupski (2015)](https://doi.org/10.1007/s11784-015-0214-7)) study local fixed and periodic point properties, including the local periodic point property of the harmonic fan. Kościelniak, Mazur, Oprocha and Kubica ([Kościelniak–Mazur–Oprocha–Kubica (2020)](https://doi.org/10.1007/s12220-019-00280-6); Theorem 23) use arbitrarily close arc retractions for generic bi-shadowing on chainable continua. Kato ([Kato (2023)](https://arxiv.org/abs/2009.01482v1); Theorem 6.2 in the preprint) applies the known zero-dimensionality class to reconstruction of dynamical systems. Karasová and Vejnar ([Karasová–Vejnar (2026)](https://doi.org/10.3934/dcds.2026081)) study exact chaos and small perturbations on Peano continua, with local connectivity. None of these distinct statements supplies the ambient perfectness transfer (3). We do not assert generic density of periodic points or a solution of the separate Question 10.2.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/91deaa6029e9cbabd64503edf9102115a75aa02f/results/topology/krupski-omiljanowski-ungeheuer-generic-cantor-chain-recurrence/lean) verifies the general perfectness and Cantor conclusions, the dense $G_\delta$ assertions, the actual compact metric cone models and both cases of Question 10.3. It proves the chain-recurrence facts, the local cycles, the ambient strict trapping transfer and the geometric retraction constructions. The five explicit previously established theorem inputs are the close-extension lemma of Krupski–Omiljanowski–Ungeheuer ([Krupski–Omiljanowski–Ungeheuer (2016; 2013 preprint)](https://arxiv.org/abs/1312.7324v1); Lemma 6.4), the ANR property of finite polyhedra ([Guilbault (2016)](https://doi.org/10.1007/978-3-319-43674-6_3); Theorem 3.12.1, Example 3.12.2), the two zero-dimensionality results ([Krupski–Omiljanowski–Ungeheuer (2016; 2013 preprint)](https://arxiv.org/abs/1312.7324v1); Theorems 3.3 and 2.5), and the Cantor characterization ([Kechris (1995)](https://doi.org/10.1007/978-1-4612-4190-4_7); Theorem 7.4). The first suffices for the perfectness theorem. These prior results are supplied as explicit theorem arguments, not proved by the note's Lean code. Dimension zero is expressed by the equivalent clopen-basis condition. No novel transfer assertion is assumed.

The closedness of the chain-recurrent set also has a [separate Lean proof in Google DeepMind's formal-papers collection](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Dynamics/Topological/ChainRecurrence.lean#L392); we prove this basic fact anew. No earlier formalization of Question 10.3 itself was located.

## AI Usage
OpenAI Dot developed the proof, searched the related literature, prepared the note and formalized the revised argument in Lean.

## AI Reviewers
Separate OpenAI Dot researchers checked the mathematical argument, its source and related literature. An independent reviewer checked the exact scope and explicit external inputs and freshly replayed all thirteen Lean modules. No human expert review is claimed.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/topology/krupski-omiljanowski-ungeheuer-generic-cantor-chain-recurrence/note.pdf) used Banach-space interpolation to perturb maps of the ANR retract. The revision uses the source's close-extension lemma instead and makes the cone models explicit, in agreement with the verified Lean proof. The mathematical conclusions are unchanged.

## References

- Louis Block and John E. Franke. *The chain recurrent set, attractors, and explosions*. Ergodic Theory and Dynamical Systems, 5(3):321–327, 1985. [DOI](https://doi.org/10.1017/S0143385700002972)
- Craig R. Guilbault. *Ends, Shapes, and Boundaries in Manifold Topology and Geometric Group Theory*. In M. W. Davis, J. Fowler, J.-F. Lafont and I. J. Leary (eds.), Topology and Geometric Group Theory, Springer Proceedings in Mathematics & Statistics 184, pp. 45–125, Springer, 2016. [DOI](https://doi.org/10.1007/978-3-319-43674-6_3)
- Alejandro Illanes and Paweł Krupski. *On local fixed or periodic point properties*. Journal of Fixed Point Theory and Applications, 17:495–505, 2015. [DOI](https://doi.org/10.1007/s11784-015-0214-7) · [arXiv:1401.0041v1](https://arxiv.org/abs/1401.0041v1)
- Klára Karasová and Benjamin Vejnar. *Chaos on Peano continua*. Discrete and Continuous Dynamical Systems, 55:132–149, 2026. [DOI](https://doi.org/10.3934/dcds.2026081) · [arXiv:2509.01340v1](https://arxiv.org/abs/2509.01340v1)
- Hisao Kato. *Takens-type reconstruction theorems of one-sided dynamical systems on compact metric spaces*. Nonlinearity, 36:1571–1592, 2023. [DOI](https://doi.org/10.1088/1361-6544/acb396) · [arXiv:2009.01482v1](https://arxiv.org/abs/2009.01482v1)
- Alexander S. Kechris. *Classical Descriptive Set Theory*. Graduate Texts in Mathematics 156, Springer, 1995. [DOI](https://doi.org/10.1007/978-1-4612-4190-4)
- Piotr Kościelniak, Marcin Mazur, Piotr Oprocha and Łukasz Kubica. *Shadowing is generic on various one-dimensional continua with a special geometric structure*. Journal of Geometric Analysis, 30:1836–1864, 2020. [DOI](https://doi.org/10.1007/s12220-019-00280-6)
- Paweł Krupski, Krzysztof Omiljanowski and Konrad Ungeheuer. *Chain recurrent sets of generic mappings on compact spaces*. Topology and its Applications, 202:251–268, 2016. [DOI](https://doi.org/10.1016/j.topol.2016.01.015) · [arXiv:1312.7324v1](https://arxiv.org/abs/1312.7324v1) (2013 formulation)
- James C. Robinson. *Dimensions, Embeddings, and Attractors*. Cambridge Tracts in Mathematics 186, Cambridge University Press, 2010. [DOI](https://doi.org/10.1017/CBO9780511933912)
